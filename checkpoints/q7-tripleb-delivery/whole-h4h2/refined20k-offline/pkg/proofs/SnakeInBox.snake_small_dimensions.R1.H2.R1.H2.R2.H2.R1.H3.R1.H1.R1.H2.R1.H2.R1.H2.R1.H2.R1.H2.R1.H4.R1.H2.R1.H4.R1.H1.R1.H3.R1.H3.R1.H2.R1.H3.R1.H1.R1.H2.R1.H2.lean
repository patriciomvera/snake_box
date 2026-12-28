import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b855) (leaf 0xced96242))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba35469855)) (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xda19416825)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ba1742d84d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x110197) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61d439863) (leaf 0x10e615266))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbfd782ee)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xba16c2581b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2744c895) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433847) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1be2fc4f897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2022043e879) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb6d66234)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1021842f851) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e2744d81b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee35c5b897)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e234467891)) (.fork (leaf 0xe21b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a472869)) (.fork (leaf 0x19e2444788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0xd259d338))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1622a452889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ca1d432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3b472865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x102151) (leaf 0xb2d5e2ba)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x17e2ec5789f)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b22644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2c45682d) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1962ac45883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c698c7)) (.fork (leaf 0x10c16f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba16c2684b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f470881)) (.fork (leaf 0x14227c4e899) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee39c638a7)) (.fork (leaf 0x18628c41803) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbbd702de)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a632c61883)) (.fork (leaf 0xce19431823) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17a2744d895) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1be35c6789f)) (.fork (leaf 0xee1cc33857) (leaf 0x1368bc))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1da3ac568ab)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e635469853)) (.fork (leaf 0x1da1b43584d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xba16c0e81b)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcad8e240)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1722d454839)) (.fork (leaf 0xc21642b819) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16625c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe21bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0xa212423809) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xb0d5a2b2)) (leaf 0x1e22c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1822fc5789f)) (.fork (leaf 0xc217c2d857) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722644b889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239434865)) (.fork (leaf 0x1622b45282d) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a432829) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844e891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x15623c45883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e80c)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c63897)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xda19426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee3a473867)) (.fork (leaf 0x14622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb8d6a236)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x19631461883)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21dc33857) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1ea3945a8a5)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63b4758ab)) (.fork (leaf 0x15e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x120810)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf21642a849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023c4768d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x720dc1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be2844f88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb4d62234)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xf21d432835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2d44e895)) (leaf 0x1da2b44682d)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x15222414809)) (.fork (leaf 0x1662ac51883) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13a2344580d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11f80e)) (leaf 0x1ee2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021c437831) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc5582b) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10b13f) (leaf 0x87)) (.fork (leaf 0x14227c4e821) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbdd742e6)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619431843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc33837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1b2354698c5)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x121892)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642b855) (leaf 0x122814))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a22c448889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10c147) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe619c31823) (leaf 0x129822))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021e43b839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e22c457891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xba1542681d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13225c4a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2ac4682d) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d21a433865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e899) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19623445883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc0d7a2f2)) (leaf 0x1722dc59897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1762cc5583b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x124818))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d236464889)) (.fork (leaf 0xde19c31847) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8ed)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x20220430841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb7d68236)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1021842e851) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762744d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc39857) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x17e2ec4f89b)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4888f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc7d8830e)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b21642b819) (leaf 0x123816))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2644a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xde1ac2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22a452889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4b81f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3785f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0x11a804)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xbe16c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1da2b45288d) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc35863) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x13a2444688b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc4581300)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc21742d84d) (leaf 0x12589a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e27c4b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021c437869) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x85)) (.fork (leaf 0x1822844f89d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c53867)) (.fork (leaf 0x15224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbcd722e2)) (leaf 0x17a2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1aa324628c3)) (.fork (leaf 0xd619431843) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1722dc5a8b3)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1e635c69893)) (.fork (leaf 0xe21b42682d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcbd9031e)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642b849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16626c49883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0xd212423809) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce35c638c3)) (.fork (leaf 0x101163) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x102a03) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb1d5c2b6)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422644a889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x2023e440879)) (.fork (leaf 0x1da2c45688d) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b435863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15626c45883) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc2d7e23c)) (leaf 0x17e2dc598a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3646b857)) (.fork (leaf 0x10616f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c658c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c63867)) (.fork (leaf 0x14624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb9d6c236)) (leaf 0x3642e85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19631c61883)) (.fork (leaf 0xe619c32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39857) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ee39c5b8a7)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x102145) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac658ab)) (.fork (leaf 0x19e2bc4788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xc9d8c240)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 2 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17e2ec5983b)) (.fork (leaf 0xbe1742d81b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023c4748b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b232462889)) (.fork (leaf 0xde1a433863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x2022043f879) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x10aa13) (leaf 0x12781e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235464859)) (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x17e2dc4f897)) (leaf 0x1622bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c234467891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc658523e)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d84d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e634c59873)) (.fork (leaf 0x16e27c4b817) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee35c63857)) (.fork (leaf 0xee1d439863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda13425845) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x5b036)) (.fork (leaf 0x1c22844f899) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1922a444809) (leaf 0x128649276))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11d88a)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ca35462845)) (.fork (leaf 0xe61ac33863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a81d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023846c8d1)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b235469855)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x14227c1081f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16224446889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcdd94242)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822e45a899)) (.fork (leaf 0xb215c2a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x106a0b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c6a8d3)) (leaf 0x1822c457831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xfa1742a84d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x115197) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45582d) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e899) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15623445883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc05792f0)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xbe16c2581b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1aa2744c895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0x12b826))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x20220438861) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1021842e859) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762744d893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b23544c859)) (.fork (leaf 0xea1942a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x14227c4e89b)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc758730c)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b21e42c857) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106605262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19231c62889)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1be2844f897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1da394628a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb355f2bc)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0xea1cc32855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b43584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x18620c21803)) (.fork (leaf 0x14e29451883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc3d802fe)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d855) (leaf 0x12581a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c43786d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a233c6584f)) (.fork (leaf 0xde19c23827) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5)) (.fork (leaf 0x14227c4e891) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee39c63867)) (.fork (leaf 0x13224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbc5712e0)) (leaf 0x1722d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe61ac32863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63ac5d8ab)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21b43282d) (leaf 0x130830))) (.fork (.fork (leaf 0xce12423843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12223c46889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcb58f240)) (leaf 0x1822e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b21842c857) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d239452865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc217c2d84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b22644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c45682d) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844e891) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c72869)) (.fork (leaf 0x19623c45883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e88c)) (leaf 0x1722dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13e2644b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c63857)) (.fork (leaf 0x10116f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x18622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb956b236)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a631461883)) (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f23dc798d7)) (.fork (leaf 0x13e26c4581b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x120890)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f62f45d83b)) (.fork (leaf 0xf21642a819) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2744a893) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f87d) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3cc72875)) (.fork (leaf 0x13e2744d893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d42a835) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3544e895)) (leaf 0x3b05e0b015a2a85208c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11f88e)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be33c658c7)) (.fork (leaf 0x1ce19c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5702e)) (.fork (leaf 0x1822844f899) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19226444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x11d80a)) (leaf 0x17a2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1ca354648c5)) (.fork (leaf 0xe619431823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcd593242)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [101, 99, 111] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642b849) (leaf 0x122894))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c4a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2dc53827) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe61ac31843) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc48831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422644b889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b45288d) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1422744c821) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239c728c9)) (.fork (leaf 0x13623c45883) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc157b2f4)) (leaf 0x17e2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x124898))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3646b857)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d633c658c3)) (.fork (leaf 0xde19c31827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x12622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb8569236)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x18e31461883)) (.fork (leaf 0x1021842c851) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1da394568a5)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca15426845) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xc8589310)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5983b)) (.fork (leaf 0xc21642a849) (leaf 0x123896))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023c4768e9)) (.fork (leaf 0x16a2644a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35462895)) (.fork (leaf 0xfe1bc3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b232463889)) (.fork (leaf 0x1ca1d432845) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e2844f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da39452865)) (.fork (leaf 0x1021fc3783f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb4561234)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1be17c2d84f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1be33c4f88f)) (leaf 0x15a2944682d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x15a2744688b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4d82302)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2a84d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021c437851) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10613f) (leaf 0x7)) (.fork (leaf 0x1c22844f89d) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce31c53867)) (.fork (leaf 0x19224444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbd5732e4)) (leaf 0x17a2d459835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca324628c3)) (.fork (leaf 0xd619431823) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfe1dc33857) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121812)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21642b849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce35c678c7)) (.fork (leaf 0xea19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021f42e83d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xb255d2b8)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xfe17c2d857) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722644a889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b44682d) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e821) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a4738a9)) (.fork (leaf 0x19626c45883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc357f23c)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e27c4c897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c4b857)) (.fork (leaf 0x10a16f) (leaf 0x133836))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62b45588b) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be344678cb)) (.fork (leaf 0x1ce19c31827) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc70881)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c53867)) (.fork (leaf 0x18624c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba56d236)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a631c61883)) (.fork (leaf 0xce19431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfe1dc39837) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac2682d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee15c1b817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xca58d240)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2981b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4688b1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce1a433863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x2022043f861) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1021842f85d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1d432835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1be35c4f897)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e2444788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc6d8623e)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xba16c2681d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a433865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6a054)) (.fork (leaf 0x1822844f891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11e23445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbf57723a)) (leaf 0x1722d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x19e324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1be35c678c7)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba354698c5)) (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xce595242)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xffc138445f8e3e10620d9c1b31575116e52e8a5f079d114e23685488837251c20d442187660ed4134441f8492247c20dc94b04e5106637f86da81df1d9c55d40ed81da03bc138441790f6271c4cd43fb91ce23ac13643b187620ebc1344249957e246c124891e87d30e7c1cd826886f70c9c18b437586ea0dec13843e79e8a3d52183c3071b4d0f961838da487b70c1c6d143cd860e36821e5c3071b3d0b261648cbc878f0b2465d43c5859232e21e1c2c9196d0f061648cb485a30b4465743bf85a232b21dec2d119550eee1688ca887730b4465342eb85d632421d1c2eb191d0e1e1758c8c870b0bac645438185d632221bfc00b19010db61848c2e86d30c246164363861230aa1b0c30918510d7e0b78c0c85df0bbc5fe435d85de2fea17ac2f517dd0c2e17a8bec859f2f7c18582cf17a10d6e1858bcc86072adc181408f956e023a025cab70095012655b8048867729e419ac88f13710cb6478845108490c5e21b8426862b0eac13443138df21daa188c6bf0d822b2a187cdb9112236ea183cd9b000236720d7c1af157501561a8805506b10bb66028c0700f318a403c8abe85d732141588c8685a3328c6528706859b324c5818c94859732fc0ad8cc0859332c415e8cb282e331cc6388afb1891035606a8c5c8017002c6368c5d058e002c171830918da05c460f8c2f1882002c184816f18da05c46378c5518ae312461e8c2d061e3072163cc3315f230d20b8cc5d182a2bb460b400b862205c41848c3105c6308c1838c1305de300c16582c9059a0b4417582c700163d4c7a88b928017002c5d042c7858e2eba175c2eb17710b461688bc6859b0b345eb42c985922f9a165c2ed17e905c618482e302de0bbc17a8c45188e30d46178c1f1842305c6078bfd17de0c4c16782cb179e2f445e58bbf02e22ef2189cbdf0d3a2f6a188c30905c605bc62c8c5b18920c346208c2f18420c3e6068c0515ca301a186cc4918662bcc61a430b86162eec1518bbc86170b2c5df4309984a0acc61342e382de0c1c608416f86120c2c17182cf05962f845f18bdb179e2f445e58bbf02de2ef2185c2f517e10c261778bfe860f0c1c17a82ed17e50c1e1778c0085eb2fa40018bea85df2fdc1558bf885db0b241718be485930b341648bd4859b0b441668bc485a30bac1688bb685d70bac1768f511e9e2e42176c00b173d0bae1638bac85c70b241678bd285930b341648bc2859b0b441668bb485a30b441718f4f1e9a2e3a171c00b17390b461638baa859f0b241658bc085930b341648bb2859b0b341678f4d1e962e32167c00b17350b361638ba885970b245d882cb059a3d247a38b88859b002c5cb42cb858e2e92164c2c905963d2c7a48b8a8597002c5cc42c9974e0b1e55b8ba280172acc5ca400980122d4400542c580122d3c00542c380122d3400542c180122d2c00542bf80122d0c005400780122c940054005800a2b6c00342bd800a2b6400342b3800a2b5c0034003800a2b54003400180022b4c00142b180022b4400142ab80022b3c00142a380022b34001427395722ad45634271956e2acc562426d956a2ae4561426995662adc56042679432002a132c97f0015096e4be800a84b3229400342579146001a129c8a1000d093644f80068493227400342479136001a122c899000d090e44b800684832254003423f9126001a11dc871000508e64378002846f21b4001423590d6000a119c861001508c638d8006845f1c64003422d8e2e001a114c715000d0886389800684371c4400342178e1e001a10ac70d000d08463858006841f1c24003420d8db2000a105c6d5000508263698002840b194c00342038c92001a100c647000d07de307800283b7183400141d98c16000a0ebc6090005072e30280068393180c00341b58c02001a0d3c5fb000d06962fc8006834317dc003419f8bea001a0cdc5f3000d064e2e8800283031734001417f8b96000a0bec5c9000505e62e2800282e7170c00141718b82000a0b7c5bf000505b600385bd0009057600385bb0009051600385b90009050e00385b70009050600385b5000904fe00385b3000904f600185b1000104ee00185af000104e600185ad000104de00185ab000104d600185a9000104ce00185a7000104a600485a300150486004859f00150416004859d0015040e004859b001504062cb800881ff165400440fd8b26002207dc589001103e629c800881ef14dc00440f58a660022068c4610011033e22f8008819b0c5c00240bd862a0012055c313000902a61888004814b0c3c00240a3861a0012050c3070009027e1688000813b0b24000409b858e000204cc2c50001025e1608008812b0af40044093828a0012046c1430009022e09f8004810f03f40004083814a001203fc0a3000901f6050800480f7027c0024071813a0012034c09b0009019e04c800480cb025c0024063812a0012030c0930009017e034800080bb019c000405b80ca000202cc0630009015e030800480ab017c002405380ba0012021c059000900f602b800480530154002402780a60012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14ee160853a836306c455d459985621b6a1c3c2c515510d8e0048aac85eb0aac30942c780121662058c387016231ec63886b918e502c636b836318ba0b1c1b18c5d0dae02c417a8c4f186e0d8433882ed06ba0c2c34a835b17922b7c5e542c79892313416382f4816330cc0588c348e1707741538286838b0fd4230840107fa07140e38ac88e1329ec3d185dc817f030c05f82688e0b20d431386868dd32aec09281bb03711b8e679877919e91b7e1c9846107b11b7623b826886272aec3b8831281df2aec07785f90eea09ca34ac69517b90d8e1b18c648cf719ec78c46d98cf63c5a36bc36318cd0bb61768c088ce319c460c46d583861e2455d46d3806a01641a946d1864e0cac4fd46cf8eca2aea366c0c703ce195a133ca0304ce234208cc119012608921bece0b06fa383232bc2ab073e195a365cd450fe2351a364ce5d129a397a363cd450fee351a052c351014a0d4a362c78703aa09cc00282708d87360442d8d7e8d83354c6a28d4716411afe4ac8aca8d7b1094578842e8d7710842a446a7941a2802351cabf08c21a8655f8393086e0f5a34fc0c5050d06de0db8aba8d3b29545278aca8d370e4c215469988562cc421246978b6e27ea346c949128a2b2a225c44b085d19be0ac828d0505174e31d848e88af14540a784de86ff1ca4397826c86d30a4c13e435f83f607e4134430d88aa115c184c63b0d490bae55d87030b450b8e0ac827c85a31cfc3a0826c859b0a8c2e942c98e761ccc136416f8df61fac3ef40d588020ff4564400b859a1a5c16482d105de3284175836906be002c0b782e3061232046388c8318660c3406a8c3518e619bc60340d5981a308406a8c3518e61a3460b40d5985e30746168c4318aa0354634435f86be30f41bf817118a10da61bf817106d23154635800b19051a5e1658cca859b337466d8697059a333234bc2ef193a0efc1e383a385963322177c3a30d2e0d8c63582ef06d2315a34bcc7f06c6319462e8c7d18e62bf4638436385de314c628830d05eb0b3c61c42ef859e0d7c61f42cf86c61a5c34c82ef05ea1a54167469985da302a34bc67118351a565ec85f117b51a4e6c680071b1d1a466e380051b911a3e6ea832b1bad1a0674589771d1919fe77684fd1ddd19ee78a8a5b1e2519de79a82c51e6d0db679e80091e7d0da61af8c4306da19c41718c1e86bf0da433b82ed06bd19de3388c1c824f049c0dd81b68ceb35141318d468ce3305431e8c168cd7381470c8e1b1c1638346ff8b391bed128e381884b0945195e039806a8cab2afc1ca82db07ad194e13982b304e1194652c87931489193e17c833105a5193643d89228c971be43b4464580020c8c322464991c22b2a323c8cb11a61794320827311b22b2a320c8d70c81191616e82d28c8718843e14597888210dc2cb86868c832374139463f941a27fa314c43f0c09186612b82471335185e32e85d70ba51846477861d0c25183e2e5860d8cb6197413642058c5e1a9c10287e08c17119c305888b0c11182e2db88ca8c13119c13646059156109a301c243047e17fa300cabb0ece17e40e582728bff2afc2fd8b85124117f64ce8b7d133d17ee48c8abe8bf32aec2d182110ecd17de1c6838304e117d655d88570dfa168a2f9c4fd00a9179e72e8e5f0ade258455f45dd947e2e145224315874e0c522e8ca79147d173e0ac84ef030d173655d820f04361d922e5c6a904021726359827283c3077c0f082688b8f295c52345c589c613ac56445c3887e110434445c195ce08922dfc14f0b7b04540dd818a8b77093c08a82268b73078403545b7914e22a413640b3816602dc13445b58912121c13445b394ae16ba2d8cabf123e2df449042018d52080435245af92362afa2d6c25104e116ae36486cb159516a64e489c51386271c13986c30d8a2b2a2d3cecd13963b3a2d2c95d12c609ca2d1c76315751686156814b04fd149e2ba85268b3f1874341459d8a8a26fa2cdc563079d165e3118abe8b2b33e468745939a8a09546a3458f8d6a1adc2a2449d8df612722c2c7010b0914e633986710a72162e5ab86ae8b13248c55f458790ae18d43d3850489cb29b427241b3957606e458481b28b0b29ec4de45818dca1b6a2bdceff05823c022bccb1d04f9134e15284d28adf39742028e5e8ad7290c5bd8a468acf38bc72242bf9d2e0afc74c455d9e3e15722afc3a9084914862908f288abb14847934559938a270c565448d8e3e1bfc246454594e629a4565453f8a7e1aaa2a0c27f163609ea29fcb550d5914e633886730d5514de54d8a7310aa2ab229ac72d153e2802299c9770bde13ca296c65b0c2514ae37582728a4f078c2a4452592a62b2a290cf2305863c9228fc7031371145e42b850489db17bc27645118f561ea4136450594f61c0c3ed44cd91ea133227bca99155913ce3528b630d4d13b6428865f0d49139653b8aca89c31e9c3d2826c89bb2cfc21344d383ea09ea266c8f304d906e60dc8aba899707a413e44c98ec62dbc3b244c584da222c4dc44c38d062d8c34044a7872610b220fc41f157d128e3d1849d94f61f6a24bc2c30b151256156828489271e8c247432186420c6c1344491957604c428781ae891f29f43ed448d85621e6c37186da89171c041364469851e07a4140446795761bfc3b1446585621b8c39486da88c7077414244618806) (ReplayFast.packedGroup 6 0xbfe169864f05fe232a455c47108de09a20f0c26903c2228a452c10f075704b436d406f875602d403748a3821e052436d48a18e6e27ea44fc6230d621a1a44ec6ed04e509364cf824d133120ce419889b8e5a20ba44cc62f0fda1f963f28b6d0fc116ae05d85aa912f271c4e48272912b06fc449c0350e41222657383d490e7155c52d8a4090e31cb45068a048dbb11d436e486f85b60b4a436c2fd05a521ae08b818a90d32afc2ab8073079d219e018884285bf0b7c1694865837606fc230412b82561b6a431c485090609a2430c4f90236060e0c18b0d0309217e0dd81bf04e1214e03b83ce90930314228843090870b9c27c8350908311ec41fc5530a9116ae152829302960a1a037c08900de16aa416c035037e0622353c72d0d4d20a614c810f0309208652b8a40902b199c17a4339866e0ce4134476d91121c5a3b1c23913711d867348e6b0ade39447198e3c8eb73abc76143cd9d4a3a0c1e647579cc239ca3aace391c991d4e7088e268d8b379c6fd46939bce3802347c6930d1d1b0e6a58d5e8d23352c6b2467f8a5a34d233dcd1f1a6919de68f8d3a87830f0468742cb859633aa329ccd119d50f2e1658ce487773344672435d861e1b0c709430f861e1a446fe430f861e0d741dd83cb1b610c3e1878de886bb194c1ae87631aed194e2c687611ac116362c1875b1a99160e29687571a6d14b629687551a4114b61e087531a210f061dc83c119f50ee616583b919cd0b2e1c082cb19a50e0e1c688db11ca0e0c329445d8efe073436242bb91ea186c155879d0c6e14b215cc2bb0571014615d8050809f117402740918b0602421c8c58d07210b3e167876c86170b3c630830b0cfe31e21c0c2cf070219dc631457b8af619ea3b2c7650cf51da62bd876890231d943b4480f9d963b72405cec91db920167658eda8fef3b2476d47f59d563aea3f8ceab1d711f7e73d83e48fb3396c73747d79cb239ba3e4ce5b1cd91f1e72c8e6c8f7738bc72347b99c6239123dbce071c391ed67048e1c8f67381c70f47b19c12387a3d7c3c51be50c1e6b583068f5b35b418347959a86355a3c5cd411aad1e266a18d588ef3345c69547779a3234b2005c00b1a0d1dce0058d048edb31841c042cf8eda0b3c61d476d986e313a1b6cf2d06d90f1e795836c877f3cb479843a39e563cc2058c0b119dd0d6e0588cec801702c40058cf085df0d6c66a40b18eda0e8c1e383bf01620bbc64f476d86b633623b5c35b19ad0db6797836c8a433c84290467b9e2219ea3b4cf0f0cf51b6678686d88ecf3c2c36c457b9dd615ea3b2cee90af51a5677386948d033b9434a46719dc219c21f2ce8907c90f6e74383da857f3a1415f86811d210afe15f8e9c8d8737e4348c30f1bc90f166db83c4878736d41e143bd9b660ef2347cdaf07750c3e1e5868f0d2236b41878dbc8d231a446e5468f8d1e3762183cd7d060d0e166bd838486c335e41b046939aea0d721e5c76307961a4c6b986c31b051a4e3498d908ec735743b0cd490eb734cc3abcd1d0eab34343a9ccf70783338c1dcc2cb199d0e0663b830a859719fc16583c10772325c63a838085970b2c661467f98be19de61b8c4a85db2f2c17643e797920bb21b6c3e706da19dc79d436d86da3d0a1f3c3e70cfe19dc79c467f86da3d022bdc57b1dfa19fc77a457b8af63c1a34ac6951df619fc77946958af63c12338c6711df219fc77846718af63c0a1f2c3e50d023a521f2c2bf1d410f6e1ed86811d250f6e15f8e9e879b0f343408e8e879b0afc74d43c5878a0f341878dc4879b1a446e943c58d1e37821e1c3c3078a0c3c6e143c58d2237421e1c68f1bbd0ef61de83c3061e37021e1c6911b9d0ef63478ddc87770eec1de830f1b7d0ef63488dcc87771a3c6ed4307860e0eec3618d8a87771a4c6cc438587ca0e143618d88870b1a4c6cb436187b60d843618d8686c31a4c6ca435d879a0d743618d8486bb1a4c6c9435b86b60f140588c9b07790d6e1658cc686170c2c1e183bb070a3262185c2cb19890bb61b0867105da0d74185835b0d291d46373879b0b31192674084411cfd191e3f487ed0fde1fac323888504e6179446786410c91185e1bf85b704da17ac30b41078562058409581068e9f0a3408d82248d7f397472f85e70d7d193655f89550c99192e55d87710c951d361d684510d3101ae155806f00d51d2e21b869a8c9f00043274749856211c408881068c230aac30845c18556196c30845bb849e04542e085ba8b730a8c30b4581856216022d5c2ab0b7116a64e189c50b5616a227bc2b102be04b40834009801213da2cfc6630b3d1d1e4bb855e8e8b0aac2964537801214da3a1c2fd05fe26fa15ac85b0569118e147846288330ac420c445f8562117a397c3f5165e0fda395c07b00c20fca393c3f915d60fca2c8c68516b61a2a275c27d16220a02162c43d058a13ac2c84721830e2bfc0c446598c4a0acc405895f0cb11c7642e800912ea2ab2053c2b3014d1c6e3b38aba800f001c43247198ed62aea1e7c3cf157d1c5e000887285830b04510471585862a42389c2c50b211c4615986588e1f247455f408f8c7a023a169c00105a51c3648f8abe8c0f000c30346db8562041a1e8c3d1157d0f4e1e98abe87af0f5c55f43d587aa2afa36bc2bd0e39184e155806a80570a8c0154319800a0c620a3c2bd028d))) (q (ReplayFast.packedGroup 6 0x1b4e149818683a70d545938352839f073c0e98ac8814b0294369827095ff2ac475a4afd964e0f4a57dc62304e50eae0b083aa95f31e8c53e8a4895e7187443c826c95e321343ed4aed94ae2ba2575c79914ba2922574c99b16ce2682572c7a314f6292256fc963112e2b76001840f04e12b6e01b818495b3223438b4ad7939614ea56ac10f0532087a569ca7914912b461e983d700e60b6c1344acf9bee385c6f186c4911329ec51f41d599e633d40e681d504e119561ca82db111219522e4c6b10b912b360c2808b030d2b1e3548b5d0d592b161ca82fd10dd2b0e33086869583046c55ec03102ae061255cc3e9125924ae2ab83ce92430af413945af957e29742d74589957e162438746499dee3b1c4078a2112410f9e77b86491d46386c7168e1512550bbe1f38ce1157633344bf82ef19d233f23efcef712411d9677b87648ed719243ef43cd9d4619241e646719dee19c215fc649057d1a3e1f3876a8b1b24ec34743bd92760ef2176c3e705da16346b243c392760f0a3d7c93b0f5d0d6e1f3835a956f0f9c17742cb85da0f9c16540b187ce02c2187c3e712760bb4187467f87ce0bb433f458387ce0bb42c1435d85da0f9c49d835d1c4d0f2e17683e707952ad617683e70b1a357a1e0c3e705da0f021dcc3e705da0ee21c0c3e705da0e020b8c3e705da05c2296c3e705da14b469d477980161de23bbc00b0eed204677b88108af73bdc2bd47699dee1da234acef70d291a0677b86808feb3a8c3fa47f19d461fc21edc64907b50f963248e7d07c92ace7518ea695633a8c7544aaf825e1b6a556c8351535014e0c2805303152aae0af816304d12aa655f82e7086e0e4c1e74aa18cba1cec16644c389f2061401b8039098517662eb85d909d22a82553ca0714162b2a406c1430bc6172a404c80d101209ca552c44d08492a8e1398897110a26ea550c15903092a6e4288737105d2a5647688ef04d92a4653d8a8f94ae290a204c409015209c2546c03705322182545ce0b07063832543c5ef119510466a282611a8d10262048411159129d654f84ea94e70c8c194826894d71e8c53e8a3e8d3710ec34d4a69851e13aa532c15306d1297e53d87030fc5294e54f88a0949b31cc35c8c70946b30cc3308c3493232afc71a856f132128c644b89bc945b225c4cf4a13942609b2512c16514470a941414a218b4e3b5a50fc87b04e50de615380ad05010dde1bb83791591287609881b6894f10ec2534a1b8a421d9c2ae8a108fbb1f745ba87da859f21343d082ce94330b444fd4a1781760a3c2754a15864e10fc26ec4dd0851284e52b877390f22662005c3e70ee6002c4bf8cde80170d6c00543e79926047464a42ed87ce00e41764a119e660db2260c0ad055a1302507c1590a1b143426f4a098dc63332435c0bb125900be0ab802e83ef07dc0ec86a4891706ec43542058c5e08143ed85eb0915168605685a093db18f431d83f293cb29ec52449a9935226f24f1c301089a0fe2232c26d0e021192017c02f00552786355819f0d49277e53e8a4293bb1ad435b8aca90fb1ac431786ae8b5f2afc43e86270b5d16265ad858893b709cc2f285ca93b32aec2f782c90c9d275e358862f0d5500b6016803b0055275628784de8ee329ec37d877113791d1631a874493a729dc004494d889a25324e8c88f1381273e0b289cd855a150230cc5e50bd609cc13686e70c3126d635a883b0d1525a62f788ca85f70bec1694447888e25a455f49b38bca26ba4d8c031005526be31d84f28993132455d49ab911609b24d4c24513711af622686bc925738ac7218e551255269653d80f28ae715cc2a44939854a24e23b8c2310fc50e263b88272838f0e240e3487586520c8c0f8438d90ea1c5a1a7c38d069d265e31a82c8932b35143fd8d4693271b8c67083ba932338f4185ce511cc90b3e31a87da82e30b3c0b8830a93170ca4191895a930b37ac6ff49818c6a09b24bfccf3038633d24bece5d082a397a38ccabb0df226f4117871892f73ac4760497987460f1a0d0cabb05d61c0c0d049619a36348a3fec5550a9116966a287fd1a8d07ce72e85a51cbd07c60f881f304d1256e0f281e704d11f864678b7f11a11306149814b04fd12fe26084be842b29f431d85d3042a1f820d0c1a10e3124ae3ec87610fbe39dc3f883db1255254e31e83ee927f1fa449f494d92ee17bc46740f38fd622ca078c0f101e609c24a2c59904d9071e0e3853a928309cc20d8883128524fe3f78aca927b3954734493b9b520ba46d5493982ca09ea49bc0bb087e109c194832306bd24be13685ed0e3524b621d842692571fdc754892112533ad4492cec51dad248e44788d29243204434085210ece0e8c2ae83c6897f12fc56445a18526168248fc7ed04e524763f6871092370abc564491988562cd421349179a4634e248ac9710c7617bc3524911817610ec2154229933208a44d0490f84f62c3c140490b8462085c3f149098d6218c4355490789d2115a47dc50109bd23c639e836891bb1c1c4dc48d58d6218843434597887e1ac42cb48c7816a02e413442e990fa0ba455f48c3940e280a45bc4ef006e0d42459c6fb0fc516ae0fa85aa9163061c580818c85cb2afc17283ff07ad22be052885f030d21fe0b4816b06291cd639a873104d921de43b887f0e2d22b615282868c9f232c46782410c01) (q (ReplayFast.packedGroup 6 0x103c4ae89209813382c2fb8e0c980f0d846a78d62980b382c601c3ab1c193006303827297ff0e541344b3b83d22bd21f8c3ef16760fc25fec70313812fee153893b83ba0a0a03dc3cf00f60f5a37bc6f70efe1b3a097c12f0e910d8649d83608b1b24ec2c6438592760e123d6c93b0f590c1e49d8306861f24ec187435d92760d725fcca7b17612fde52589dc97eb1bb42e44921924209c2178c2f105a52fce1648a0497e3111455f4bef8dba139c26f4bed8196109a3e9c7d30faa1aaa407cebd078a3b1440787df0b4e3b5a48ac39d086e1812061c2a504f50106061804100551bc6378859904361dba2a7c0c50cc224522a5c54b0a9e06f2389c54f0e25017e42b87030c5e1f7202ec05d00be0fba033c3f900ce0fba2bfc5710afe291219cc31504d20ce443648ad851a22b23dcca5d11d2290a2d6cdeb1c0a19ac3d88e2d0f7239043e38e55044639a43fb8b4d0b5a1f7a5f5c11b051a256c039821e97d3197c41a882e97cf04f409c8abb0bde2eea364c6c91c9125866a986c10d9625825f2c5550ae20ea40f4854897c7158c10f4be194b6296410f4bdf957617bc42885f891cb382c4728e0c97bb164c6a7491590ae24522a8c5510e252f6649d8ebd0cee353c6b183611bd637fc70a8e2b1c7a394473282bf078a3b14407867b0d86163436287530eaa0f347598ec117b12f6e42b87030fcd2f6676c86810af614844bc855d0db219c457dc5a71da52b4e52b8ad2883f2afc57d841e975b17a45d04947957e251c5d64bd7912e221c4df471f826a04e438f86e50dfa25125eac79b0f3a09b25e9c7010b312f463c989e4979f133c5004bcd875a28fa5e5ca5b0aa629125a9cb9d16a6227a49dcd71053a35ba058c93b01622c5c67440b18162340258bccf319ea338458b8cde9793388c1d68e20925b0e744964bc7851a03140ac870a978b296c52b83d283b7076c106826c8cd3216c2a0884c85e70bcc16946678cce19a413641bd838206f4564424f8a222922053c61d05e90186138824f00ea01a403e8061014d2dc65018b7113f5015621b82e700a92f0e1af84790db52f061c9844d174915e6666865319fa33fc4bf8cdf077509fe2bc827e8e1b11043864ba5863a2e925dfc28d12b609f25deca890ae226e25ddcabb0592168a5dccabb0bde2e82456c1dd1159226e54f884d0cbe226a5dbca9f05a221345dac65f105d2ece7328e670d9239243aa40b3851e02cc13e4525929e14923e6c7cf0f992ec638189b8975300e416647cd8df61f345d44baf80ee087a5d6c87b0b1116e609b85b88baf16dc2eb4bab887a2b225d4c5c90d5d2e9e14780bb04f92e9621b842e97472a545934ba19576215c1754b9f817628525cec6230d621a2250fca57112e28b457686eb143d2e6e23f84810f0126be4b889ae95cf089457382269733021c3c049cf818a273a2dcc37f0b712e5e14685be972b351412f8d4697272afc1ea8ae707ad2e46230872e95eb09f457a82829643295c5c4479594c21c523c4c7950f1235146a38d3d164234ba5c7ca5913312e360f482869717004400b831505f211341f74b8994822de45234b7f822613da558cc5d146a05c23fac3a715491dae2ac8acb14c2266a1f2c76b0fe90ef61f287f486c30d841de435b86b6340249dc0b11a051fd655887f4878b2ac475b43c3878624ec1e28df496fb0f0c6f84b3d878637ba1edce7907b51e060638b3c8d7f15bc55f81f30f0a1e0435f4b3782822cda5a0c01516812dee09e85b705d21c5a5bbc28f12b60a02556c65f1559214e55f856310a520360a0880c91e31cdc4784b758cbe211435a86a896df23cc3b647978f2e187c40a48a582922292237ca5714810cc623782fd05bd0bee19882fa88cb04f42324325864a11fc5624b018bd22c021d5c8db0bee239449040b789020eaa017c0b7005d191623783a705fa19125b3c1eb02b6209413d46538d1e194a5b2c5590b5220ec3434b6394f2291a5b0c0c508552d6e240826896b31e645204b518192109a5a7c8e914f22a3a17dc47f05f52d3673b83da969717bc2d14b4789f61c4a5a2c29105122b225a1c26d05921bf43c78b329683218c17d4b3f91d229743c989de967b03241344b398176034a59bc8970dda266a599c6e70b312a862f48aa0965f26a41394b2d91ce22345934b2b83ea15ca420c46504d911e623c847b04d120fe41f884108f209a2594c5d505991fc622a84308c27031c3094465827204d43c7846484471dac3f8406587720f042ca897f19bd0186030806504452ace73282bf956639d415f407d80f6020c111406980d201f411147758d0e2d4c34443898eea0e22531c84d105d28863d0879f04d928467568eb11d8e203c4088521142215743b38a210d010e1e53183868717382c1c58e0c964f21e438b47579c162ce470643cd8eae0f32592c5ef119d2c8e39f89fa831b0634570818a963f054c0ab8268963b0b244fd4b1b8dde28344cc4b19815609c2589c21f00e20892494cd2f0d9634e46a7485d818e0ce22d6cab11251049e0938aba80132174004424f849e16b2588c39d161f155c2a44b0b817629a23ffcd451a8e1b1c3ff8aca960f296451646c19aaa1b046978d38960b225c4de4b0394f2171a060c0c100551c8e13480b30055175e2f687230bae0b324cac9950b4a09ca580c7230b7120266a288091a8d) (ReplayFast.packedGroup 6 0x19844f8820d0e761d0c54a85ef0e2e0b240eb86af0d661ac42e485cd145917e619c87a3018a01fc52b866113de1d0c2fc4b79828205143768a2c8bf327e455d81eb0bde19bc42d85f908ce17242db81d70d5d1d0e43d8c2086731e8c06280c9018e0ce43308c73075a1d0c5bc4c738f460324063866118e60ea45bc8a5713ee2e22639c3390f46031406480c70cc21d0c5bc4c718bd62ea238bc87911161c5a5bccc7103d6135426784d90cde068c0cb88a30f4e1e94134800109c2185c2f58ba90e411d0e0f584d509ae19bc0d188a316f209a400082d30e86138444889c702fa1f344dc4c719152229c27047878f521eac2db851111162e8a19cc66109aa1e8c06280c701920ce4158850f157617bc0f584d5099e1364337828d021e216c36d87070f4e21f45dd86cf099216dc47688770f0d31be12287668f0f062c3bfc77f0f0e09ca5b7c87916dd31b614e8837186d31ae0ae81450b921abc5ab89d684bf351412f8d4698d3222c1644c618b9220342f18b5f96be1aba62dc5e118570b44594826c97b3225c4df89bd110a1bec139471b821e1b6a2ecc5c90d0d06d65428334833f067c0da871a8b0316dc05e429f8df626f203fcc5b03d60a7c52b8c2b0bb223b44778c5b03d6046c03f84d9051a19a42a08bd9099e135c26c81970352062c4d8837f0c2e1c042c04c5b8bb201fc26c828d04f9315e1c9837a988b0c542124c278b2200e45e4cc450d0d2a961d68aa496931e4c53d8a428bb303240638661053e135426b811b051a295c5a481eb12b607940008c2b075a23bc1698891067229ec2ee88b713ea27dc2ec4b4980fe19bc42d828d0236032406384d5099e135c26c8bc9075a23bc4768b4917b2065c0d1818b0db629ec30b8781026a309c16945d98bd617641664c2b94f6290a613c891116d2f6647688ef15760b242f78467152a16dc2ec8aa0979301fc33784cf09aa046c52b828d01920a7c26c8bd913ee29ec5dc8a43032e068c3d387a503161b6c5e44bd994ae0a7c5c44bc98c2e00043c04b49896e1d2419c429f83d20a7a57dc38306a90a7e1d4807f18160a7c26a84cf09ae136408d8c5b169229ec4de89bf0e0e224436d82d30f01236655d84d713f2109461f88570bea14cc31a85b6853f13545f2428b85160a7c14148b798ae09b23b3c8d116ae234a24dc28b05420a0a1b2c7910e89063e46d82728233216c4d740ff806200ac1b2835481fb15bc71940fb8fda1fac49f88d904e502f62f68ba881473af47608afa812f1d9c2ae407f8cbe01fa040c5b716dd01fe03f8c6111de23b441a8799176d01fe54f811b17920a3403f84cf09b203e4281818b157620dc54d407f97b22f2404088e9075a2a7c08d807f0aaa1c2203fc4d5099e135c26c849b058a04641128b13043e03ec03c80bd106e062c029809700fe09c430980a301fe03f41fc40bd899e135c26c8a9b116e2aec05e818e97b32a7c0f48708831f09c442f8035031d2f2604088ed0a221ea447782d102362f24151861697930a3426784d9030a16dc2f58ba88b5b2f2461585ac901f30ac4074a3598562f245ec4065984e28d40324a1198562842324cc2b0c910f9e5e48c2b07cd1f7e61587de8ea72f243a942ed946a309c17647bb97921eea2b3cbc90acd0b2e51a82ca861f28d4613830e8cff28d4613867e8b0728d4613858286bb28d45e48c2706b90f2e51a83ca956b28d46138ab4878328d461383c082e328d40b84595984e1652296cc27146a14b23bccc270ef1002e613800b1a2e34b2290cc2b0a411576615855c98cf2f247154c65984e3452631cc271a25317e5e48e2c8c2725745648449085d020654f8c5e80db0204036861298c32a7c62fca5715c91d6601c87590309307654f87a90f5616dc1688a04916f0d6422388b7183a0d5262dc11b0aaa126a623c8350e0a311c2c84c598b161aaa62bc701137131564b885eb1195314e323888516ae25b446888d9127d31465428c4f911e26fa57bc42715ee10ba626c6f913922e0248fc7eb123d312e31388350cbe17243458705188f00e4622c44706a1310e08886da98832a145d840418062010205fc0bf084930fe228855e987b197c4b8890913b522de21f88b69877309c5e48a35061e1d4c616835c943730ac3b48a1a9873164c6974c37822a06340468224986b04744cd4c339aa2346c33d4adb89fa283456d4c3194ae01dc55f4c2f8bde0804327425d84ba2b22348c69106c12f8e3d48bcc88b30444089c4f90309024e0898be280ff0334049827080af01fc02b8b18858f11641634227811a089a091c12302121b6a616c7571bed30ae78d8a891e391dde6138d150eed1b0669f86c084c32a7c522425f84c2097c1384c298e7a054455d412b822204aa613cd0903d6342a612c0bb087e109a609c5751825305e2f78c1698472bfc7624c21938e268260fc6c30b19307601c86829837271c5744aef87ee2bbc1fc4c19854e03144874c1792ee113444289bf04ae23320c4c1170311041e0898106877328d462e8a4d07710e0651a838097bb349469c8bdc982b2cf47014c1388e60ea43fe4381949a0e02608c63b12852bce13e81eb14fa290a2c4cabf0b122bcc2d84c0f8e7e16625c0c9bb170226f2606c11d02362662605c28d03d20b8a013c043004e0d525d5c6890d0e1dd401c829d0309257621a8baa9243)))) (q (q (ReplayFast.packedGroup 6 0x381462f87b10f760d9c6668ab701621ddc6328c49070215e46318d290f12356c1838d2f1a7a25846b383850786052c4e68a4d18ba01946928c331ac60d845be8de31bd638143d8866b18be1eec4bf828d1ce23af47248edf03d2126c14184eb0b4e216c0808197035a3294670811b022a1b0c756858d0d26028c0638ca5021e29cc330814b07521134284836f0a7a25742b28a7b07de2b74106863d0bf2172446440a39bee2b3c3628c671c86395453d87d90ec208341118b4d15161fdc57f87531d8a03f476b82bf0d023ac42bd8521014625e21b3ccb51bc6052c14685090a3a0d9c1b58bc115c238cc658811b194a065c14181eb152132c6784814b1ce23af47248ead0b4e2a442d681eb1cba397c24d8cb0996b37dc6ff8cb5023632940cb828303d62a4265aca7b1e123af47248ead0b4e2a4456e820d07ce07ac63f88e505061984139885b18d532ce152828298d718bc6354cb1882625724bcc979195f19c4656c6d90ab9232646486ae846f08dc6148bb8965f15d45974cab8d8a30143a94ca99bda37fa490c9631241182655d82c90c11329e1c9842e97f7229c55d85b70dfe2eea3e8ce1518ce38f207ac0f501f2062a11bc2370fa20a3411b8ca704fd1f461468bfb03ba0a0c42d827f0cc21c5c55d85ef0e0621f45dd81d70c6a1f4435786b317b108de11b8abb17721c5c2c382c8846f2aec11b828d03d2329c13e8c29177108de42b8abb17f208dc53d8703195217743f187db13e6080c0d08718995313843d3817f1775329e4538abb0e0619840628857177217bc164887d0c6a1a9435788bb0d66225c4dd4095820203e404a895c994b0a340a5818c9947097c00289948d8734bc6248c5d0cfe293455a86c30d96346a3bfccf319ea0754159877e856b2bd4141818d012a0ad2298cd2518650ae615c853095830a345604c339a5e24a469c8c32994339445594a8194ae292250dcd6306c10c6613883750631203e2ca8d251a7119fe6248c5d149a19fa1bbce550fb21d841118b4d0fee2bfc7628ed70d02286a17cce55057e1f643b08b4d077a203a169c2f905a50d5e18e895d06ee0d5a492cb6d150224925d9c29b0aa114f614683a9089a063408a810f0f020be41698ae106ea019c29e8565168e0dda570c35915c20d5a597c4790ff929c627e8a02924b282c553855914e226f238cc719165d1f7e3fb8aff124a1f7a34fc28d03d21a7a4e6c0c513992cee1468b3a90e32a7c43840fd9c7e39445d980fd1cc9327e3808b32993b199c13685eb0599326e54f8c9a97a329745e84c9b94ae2b9264cc3a9087e02ec218470b815a0a3c3854c9784da1e5e31b879695d72a7c53c8aea992b1b143a9476791b61d9a649c1e9174d1e463c7879104d9324621f835096b329745ac4c8f8b6e3152646c5b70e2d1d162708744991725c431d86aa991329ec45b4c87929a09044b44c838a222a6a640c5db11031acc2c8438d91020e32615cc2b04d9226e3d1889a98570a8c30b48d9841a320a2ebc7a50dfa166226ccb45050d03be1898abb04e6178c07744d7818a30fa26ac1330bad133e15082890505029e3d080a685ff2db456e420599be30ac55d407f89aa133c26b84d900fe31fc64083ad11de23b41968aa5084a25dc46c820500fe136463f8c8109ae2a9446c8c0a840b32144ea8a7b0bba27d42a088ad10b606a410289b117b22efc2f282fe990b25dc55d82c90bde215c29985f50c5e16dc4ec48d989ae0eb42128977065a23b44778a9f0e12213432f89d7176e0a741d684d5099e135c26c8a3303d20a1c46c89d5054a1dc4641cadd0bf1236655d89d90bde23620d3c1a70d0d320603f84d918fe32046058a909903295c54f8ae498ff07ac3d1828d04f931f64b482410b9508e611c896898f31ccc37e8b328c731dfc36740a78c72029a34fc2ad0d3d31d64bb84510bf10d1e1a3872098570f2c63a4b298836188c2d8476d90f21db257dc8790ed9068e08e86da80ff01fc0d183ad07522a4240ac61d0c6e2052481c97512da15622dfc0c912b5068e03f8a5703462aec53d8bb913ee1cec3998a951491068e615828d019201fc33084d5099e135c26c89d50a2a29ec106890313ea27dc2df890313ee27d461580c5099e135426b84d913aa29ec1068add0b9219840f48a390cde1c5c42d81a30bf2228c5ab878110fa1abc1698bd90c6a2ca22dfca8f11de23b463c895b05a6224445b87670bd616e45d485bf15f531e626784d509ae13644ea8add041a0314330866f10b6068c2fc88a316ae1e0443e82d317b22ca64488b29116d240e61580c5099e135426b84d913aa0a3453d820d15ba17240648a5700fe19844f285dd11de23b40f4866f10b6068c0cb85f9114625dc5ab8781085e21f41698bd9112226e445b87011152175430b85c3059a062c48189f1181928960ee8a24985701fc52b8a9f18f229ec52488ef11da0314330884d041a2b745db85f9107220c45ab897512da21f42ac8bd9137e161445d8c2a98f725f4138840f9cba103c72f4c7989aa135c26c84b7096a0b4c639c27718e531de0f6871a95a723a45694c758b2a28240324c738e361e024b9c97306c52b760a1815d17b117e64eb89da8b9b050c4ed43399cba397c4be8add03e508360a0814517b1075e30e874480ff0ce45dc81eb0f4619bc42d85f906722aec062807f14ae) (q (ReplayFast.packedGroup 6 0x1c0c3ee430b86160f6a177c2ef18c515e62bc8c6298cf385c63346bd86d61af2659c3a9046d19366f5864c99631b2c6a74c9f872610dc2164c8594e626c2344c5c90c1a1a22558c635190913065588381098231224bcc2bf1dae3ac43408ec10af63b4c2908978856b2aec42b82b493db215c29947278e4e0fe44f6897709e51b662f186ae8abb15ec33885210db20efc2ae836c86bb29341ae4bfb95762ee442b85ef05922fec38b4c9b855a0a1a095c1490255326654f8ae481e72264079827282df2d740b740e7910a039c4df4767910a1d9a639cb1f04f9182e5fd8a870c1528d61de8a3498df31246668c5d149a0192613c9c7110a26fa44ec89d0bf92a8e0b6814302ba2a8a5f3c3c51d892ece226831d19312c6649f896d0c8d2b3e2db89fa91bf382c46f8e0c957b1e3c64f418f9c163834472818e950f0b24451c88b150d1a0e2f28ac6834f069c341489391220fc23e9c6270d6a20ec61345a195620e042d08c488f43333455d8ce112fe326a089c29302251d5e6338757159d193e05d83688c9b37fc64645f592b60a1a25bc5310b26353a205c85f037a112403342b58dfa2f9a12bce5d1cbe102c2098ac8822700dc08941a9872603541fc410199c206b466f40e784ae31ba051c1e9090a120c29e404989f22af2013c049153e009c0a98157062a162c0a58c290146039c34c84a909c9039e2268abb0bde25dc42b82b50a6618bc327405d9ace0e12013c05d014612dc0f2898b01ce009c25480a2804f13942a081010bea26c42f881a9004d17d60f2895b062a21b2073c0c50b16150407389b0896f028c146827d096e12a405144b789ca12dc38d41cf839e224c63d405d89fa0174614814b056a27fa2c5c451018a0c5434c42b59576229c45485ef09c217d40eb85b680bb017405182b50b1607ac548458b851a09f427284b70e35139606483150d850dc621f80bb174e0d564c584dc856b12a4051427f80ea1b7a02ec27f0092028c27e805d02ae054c0a583b113fe0cac15a86c3147630fc2af81d7089a229c642405d80ba028a15ac32b114e0ad213fcc290146017613f805c80930dc41aa8049104220944fd44b39d9a272c767437180920d5441087ab0f5216da1aac3550092028c27289fb18520dc42c58a031186282c224865f0a4614645848507051a07a4259882510320a1c0cb82a10e422b2401b8039058616444ee8a5714ee29222c5c0a306e22c241d484b30d3114e62fc85c90b151396051837106aa13940244523887a2eca272c8a9114e0cac28c8b090a0e0a340f4814b0cbe1a7c259828709ba1d1c0cb82a10f4228840c5895d05a20ae408e82c31416281c4a28a57149229dc4ee87d2896707a41d480c70192218c45186c286e3012455d873713f60dc4259844d08a2229c29144b384f20cac2af43719576028c024873713f60cac1b881e9075221b42b8884b114e22a45108b110cbe280452b8a49105e282c503883109ca259432684b31576212c5ef8c748967157c29c84b318e514e61d483ef07f210bc2af863d12b21c34062853886e3028c0248abb0e6e27ec45383a909061214195878106e21a6461f85238f4232121b8c3a9089a120c24287810d310d5627e80491806012445384fd0f420ae61688a0080b3016458c40ff99fa318a024c2b906e22c82015c4fd1401009e064832901fe00c40158355004e012407b804f0a5e148a1b8c1dd01460ea460c827f1852055c0a5815313f61b4445382b50d8621b434c8b1f089a0aac642427f87520774146827f018e03244318aaf0d850ae659080a30752017461481570296054c4fd88a706560ad4361886d187e1a64134844d0556321215ac3a90906218c3c082ab187e1a642268c8480bb0ea40f4828d050609f408080c70192218c15a81e9051a0a0c080851b06e2017215ac6c3021e13dc07a82b50572148a361c0c70f0211be539886c856f256c38d423d864211ba048c54d0a91023e361858c80bb07a42b88301051a0ea418e828316760fbc033827d047a0174064808f08de024408782b705692abe0878aae94232d347328aff057e28425a0c45d19e914f63c0827c84970214125446f87622d0413440a38a7a028c54f846e99230cac6484c8d9c2a319a051c0a301760a6421f8c8d09ba0ca4191898b177e29d46148bb8991b14f42e38a7a8da700dc369482994f613842ee453d991a028c29e80a3065610fc05d84dc8a7b2a7c60184fd006e27ec614853c86230c4444b453d905214f41558a731921326e1dd8594992707b40f78268991b3234614814b1771323664980a2839f397472f8c7b0826102c0e747a18f42075a601c9ff16e6280a3f5c6fb13921bb43f586d692c7380c3d885671bc639246f585ad1bfe397472f83e712c6300c70547df84462d343ef4c039c061ec42b38de31c9237ac2d68dff12fa300c1f34c3389fa17f2051c0a319350a5e21a843d12ba06f414b818c95bb1e04490c10f194923262ca8d2488df11bc3d587a90a7a1a5a181c89106051dde62e8a4d0a5914f639f8c8d05a10dbe2ca867a86cf397472f897d124108de22880c50d31028e14682370296028c0ee8cb28147356c62483810af2318c6668ab7016231946948d2f1a7a25846b38385046e052c4e68a4d18ba01946928c331ac60d845be87770f120c1c1e1828d1ce23b7c6f18deb0cd6) (ReplayFast.packedGroup 6 0x39c4652811d082e378c03f8deb1dbe280c3358e0509fa1ec436987bb18921f34526887d06ee26f44d188970d26239464646c792fe333455b88ed11de0b246708ce901fe356c4748b8513ee27a476f874309821e840ed8a1b1ab625fc6668ab719d203fc0588d291a7a258402e8b7d0296273462e8371189219fc52689a31bda19ac0058789078638143d887bb0b4e3ab475e8e491ce2378c34983e706fa23943ef89951a360be2187ca7b051a258c4768997029629c453d899712fe333455b896311da23bc1648ce119d203fc6978d5b11d22e147848a99152627dc4f48edf09821e840ed8a1b132e2a340a5811b194a065c2a08661051a0a0c4c589cd149a070c27c85bd10c200e46248d5b12fe333455b8ce901fe34bc0588d291a7a258402e8b7d18ba002c3c483c31c9239c4613820d0b922a2c2c887b50d8e189c3e987c1175623fc4b2830e8d8f346c5418ded0cd61eec6f1869305f21b1c4ca85e5158e181c4818c4e94e3177441481eb03260a0c0cb84e914e2255a4d1cc1f0d962a0a187c55913450be661d830f18ce0be24b1c99702960a340a6850f004e1db452b89df03d62d9c270828302fa202642d89ae829b01fc0a647df9bee37fc3358e050f621eec7248de312c620247198b7b0ade39543e387610fbd2d9e06282ad16cd13a62748957851a255a5d6cbad1575265e63c8bb883432aec38181a104071f6c10187e2926f0cbc169476390ae1c0c3b189968c9f24dc3274997932e1f6a485ca7b15761c0c2828a5f0342080e101890a98f331e447688ef05922aea4abc11b0315235e2d2841112ad03ee46b80fa83e704fc0f949559d5a2cdc72a87d704462552641c28d014518e6383863898c331841394c7998c631e452b89df1576153c5ee8c7f02ae054c2c54a2387d2288a4d4c7a31485242e4de89a9121609ca63cc07f004d31de46288d88167256c05943bf851a256c57a436d877e0db24bcce4906722a2c7348c8d169a38f457f8e511d8a39944bc4c6592e22e0212ec25d183d317e244848718bd318e03f811898bf1e046054c5b82823182627c8b5137d30060568c00977b0a9449d4a35969a28d2343c8310d0d1e56537879490972df470145ed8bda2aea0aac1550e350fde5448bbd11221f6c31e83f68e6b09b4373899885f32dec07e82f88bdb1cd413685ed10960baa609c87915b11c663c6891f0f851666370859889472aec42884a30e06068453d862f0e31303e38189a8954729ec17f884d041a17e21e3ca79189d0e8e1d183c685ff0bfc55149298f0222b23a3c7810e8d067e0cf82728ef724a450d47118ef61df456546258c4a18cc38847f1863a1fc20f0c32306520782600c2930296326a5f5c17107752bde70c8b36944710dc57b411983d204621dac3b3076a1e046394119804e32cc5ee8abb029a04645118483090a2a7c5f54a239966009c5ee8abb0232053454f8a2297d70a343c084ea9447229414684e509d519363268e3c8f3f052c5114119804e1e7c08c4b6f90b60a0a3cfca5715f11db64538b6e8233009c52b8a7d14921e943d385b713f61db461484e1167633040be81188de71e7c37086f3181d2f963c68be89013323463388e50d8a202460f4bdd8bde215c4d74bcf99be04045e1c14b19811a7e0a5869e86ef2dec1bb44b79a36348c33b84b69683395c7344a839a36160c60f8c390b192846541836283c3218c0f04675828a04fc20f40a78cc6029a12ecd451a8e19d412e41cd822a07340c64957968233ca4aace3d1421157e226855e8a7b0a3463b853c8ccb19940998c5a8e8b005c0098bc284cb04ec099874484b7255412d895704ca30025d1c015001a2faa5bfc137027a2e8a44dc83711351eb60f48ba68e3f04f43d2871e88e311c40f28b7e87871eb41e14307860e0f0a3d7c7ad0f5d148618387ae877f14841df43a38a420e8a3ddcc5f0f752dee62f8e42966f317c720435b86b63192058c0b118c90e166b48384965f33fc63141e383c62cba596ca9f1905093e54f824e955f077c5574afb91ce2bea26ac13509a91d6627e875895e7078c609446d88da2f922dcc1330b712bc60a28b36956b04ec5bd46558caa2afa291c4fb0a451e3e3c78c7886cb186c1b2439589fa2f3a198c3950661012e2f8804a81fb03f44c841db97ba14c20c0c18103b524661ce843b1231205631d8af080830ca402041b58e0206d21a7c035069d1e1e4268c3c829b2bcc013814d15e6009c4548786829b2a7c4fd8825102a05321c3c967070d22b60a588ac8b1b2ad42c64a119cd23944508414d93f62cb41684041829a0102569c839106215623c3ca9f0f0e2b4a1a3c84b0f1a20ba1a2c345068d32e66a7869098c3050c6304361873a0c5a176c2ed06c124ee146893a95e733240138cb902960a345798027199232e40a589cd051a198454881eb0506216c4b88b8095e7295c5794c8f911e323a664ccb90296009c1468b3b198207a442d827d0cc225c45c0c63b150a275c35589e1112e2e044df86fb110e1722663c14b1982046c0cb8ca4998b216c6604cc382fa09b2660c28d03d20a0a65fc6310e211d4637f875096bf17245af85ca997b165433b477f8cf61dfc2ca4cbb873a2e925eacbd50f7132e60138abb0e060cea2aecaff1d623b147608ed71da61a042ae4cb794de2a9a60cc1f5183132d6542863b10ae))) (q (ReplayFast.packedGroup 6 0xc463cc8a5d1481077e35482010621041e0ef81068abb20dc5da451d82ca137a28cc09d16b51426506899886eb23a4581410d821a047c3a2403f84e20dd401f837288df1c54565445587f6325a218c7070ebe06ba209c5b509bd0e2e0f688a484bb0e2c12e41ef83de01aa208c56d1591011e4a980468623270c4e28310858f15b416340478be2011c35243e789de115a1edc65301fe264c5974309909a0c2207ece4901fa1d8415f83db0ab902fe22a80be84ab1134218400784aa001a1d9cdf70f6e1ecc7058e0d11ca380c46d8b3d132a0e566a7838486e313f4601429788de09a2110c7ed0c8507f64df8b6d1375076e4e482210bf90466013807f0232076c1db899706e207f43d188ef11da16dc168814b03d20ac42b885190a0e12a45e985490d8604742a682970c090dc6013807f0232076c1ca823b11520dc21cac02700fe04640fe81da86e3288451c88ef152a064c15c82d10e02261c4a2436b903620644fd435d82821bb438c42f991de2eda0fec8ef11da0b441b541db98c604620c9c585152905f642685f8829b2cdc72a8e69146904660138119170a040208cc027153e2c82080c7a314f60982013c997004e052c14681e91982065c275814d0a1e248408c83b701461b0a013c997029627341468a57004e23a43b689df03d6138414185eb1011009e6ad899712fe3334260865301fe34bc55b80b11a5234f44b0805d029a143c0c9851b1bc62cf40058789078637dc70187b11d5a052c4e68c5d1ce23c2476f8e49004e0eb41b88c4918de29340ed8a1b1bd619ac6ff87bb0202265c0a5814d0a1e009c47688ef051a05f42548abd152a16dc30685eb13fe0b345d484fd0eb21c8408781fd032e139448741019a360be46708101033a150449084a90d850be62c686c518ce2dec72a87d90ec2088c5a68aff0c923ac415f80fd0ea60d747058e0d172a10442fb4193932e1b1c0a6c2f9132e052c3d6807f1dbe05346ad897f199a168432980ff1a5e2adc0588d291a7a258402e8b3b18de076c50d8b7d179e1f046f6866b00161e241e18e050f621eec14681e904fa1984141819710b6331c7568de30d2631942d38ca5022a2b7419183b70cc23af463582ff032628cc106436b947227ea17cc14d11d239241d68a7b1e12265c697807f07ce0a340a6817d132e052c17c81eb146e0a0c1ca86d285f3265c0a589cd029a0ecc5c28a7b148a0be4226811b051a0eb453d836b154a10bc330844710c2329401c81c3173a0bfc1068bd90b92179432c860685f32a4c54c8d5b132e25fc66684c10ca603fc6978ab7016234a469e896100ba052c4e6814d11d201fc1d98c6f03b6286c5be8a4d1892046c76f800b0f120f0c62e828d1c9239c453d8f091bee380c3d882f9132e05f40a688ef11da0a3455e8a950c1a16dc638886085f3346c17f820d0b92378c4308ca51bd600e40ce81c30cd637fc67087bb05f216944ca85e50c0e238432087fe87cf3ab41f3844d0a3a14242d38edf12fe3334260865301fe2adc0588d291a7a258400587891ab601741e1814b139a39c475e836b041a1af42178de318de10dc59e81db1c66286c2d68e5d1cbe0ce42098115052d0f9e2d38edf12fe3334260865301fe2adc0588d291a7a258400587891ab601741e1814b139a39c475e8df7041a378c1b88b3d18de380c0ed87b1143637ac3358dff0f760f9c54581bb022a3292369c19712ad196645c8ac68767052c1b841819c321eea0bec997029605f40c08b09051a07a4051853d09d622941d986c28303265c4bf8ccd02fa168432980ff1a5e2adc0588d291a7a258400587891ab601741e1814b029a06041468bcf198207a459d87ad10b6065c2758c6f0f82031c330807f03b63b7c50d8b7d1bda38143d88ded0cd61eec2d38ead05fe31ac632865906d60edc75e8ca5022a378c51e86930ee2064a32ccdf71bda37fc17f866b0f76169c75683b71d7a3294490811514e6064c519820c832739247388c75031e0ce42178c8d0f8e10dc5bd82231c6639543fb8978830305f4663899682fb1b4c4cb81810a1e3b7c28d896311da23bc16488e9075a3c240be8ead1bee25fc6668ab711da23bc1648ce119d203fc69780b11a5234f44b0800b0f12356c02e83c311d239245c28e71029628dc5158a99152627a44e684c106e231743d08c490cfe076c52689a3143637b45be866b1c0a37fc3d887bb1bc61b146338b7b1caa1f643b08223169a2bfc3248eb1057e03f43a98e0b1c1a239446f88e311b6265461d8d1b01e62de44238b5d031e172432c417d82fa13f45018193105105f66f189971a5e052c44a828d0b7a31ec6ad897f199a2adc6708ce901fe02c46948d3d12c2017459e800b0f120f0c28d8df71c061ec42878edf1c923c2473889cd09820dc462e87a1189219fc0ed8a4d1346286c6f686930d8a19ac63387bb12aa38cc25a84b114f620a423085dd02fa1c9c0f58b6e8f83312462e867f149a268a32cc65915951b4e4cb81810d8f046c146814b0c8a3294024819712b60a0a1bbc66118d50c3e3c08bbe8303356c4cb897f199a2adc4b188ed11de0b246708ce901fe34bc0588d291a7a258402e814b051a29ec784830f0d8e17740f58283055a31740b887a103b6286c5be86511a3619ec0cb885b105205f40c981810b4e3ab475e800b0f120f0c4748e49170a) (q (ReplayFast.packedGroup 6 0x9bc6238591013a2e643ac409f813e19b40628781153e136c4138485170d209e19589fb103e319223cc1bd03190bb64bf82ec8257031c23c8825104e04ac3d487ab01921b74458c5b713f5122e08d805288f309e413788b10e5a1cdc55d847909f2122a23cc8b10e6e2aec396827909f211e40df895688f3032409580c708f222c43a0873f15362a7c54a882095372afc1c9846105ce10dc5c948b194f609bc13b82790256031c06486dd08f222c454f85dd04c22afc52d82e709f21a8c4fd832b00a922c644d88b11576254c61b8a5b020122c654f848b09fa28022aec72d0ab9009604f802504d1219627c8864898b2afc23083d0843f1cdc4fd412b843e0cac13c8277018e0c9c5398a9f05622c0c4fd8737157629ec621812b0e0e04b42624865891621942308035116114b65a58aba88a7154c22942cf89ce143210fc7a304de09dc13c821f0a5a2afc54f84f900aa19b41678abb14c6087c55f82e7153e09e4137872d09161a8c53d8bca859f2a7c2968a9a8257310c0958a7b059d210e2228037108514b655f82e70ac620dc29684f90236014c3514bb18a2a137a459ca3717910ebe1d78bcc8ffb0b9c35042e5957e0e4c172474f89ce01fc26f421f843e031c06481e317ed0f26358894b197d087e1e4821e8aab20d454f89bb11da2f421e4c8350cda2a7c53187410e7e2a545e8421f84ee09bc5fb80bb04f219b42aa811b1626087c3a7884d075211b43fe889b0f462a244598c39000a305c44d8079023611041e480050c062ec455d885f0319305e2178c17157613e460d4c398752155408d821f00f221342e48c75085e110427c8baa9837217c4ab48b38ff622ca0f1c3a903c50bc6226842e85b30b641784bf7953e1c225efc62715852e3e23e8b8e833f2f7c0cf4be591220c045fc41c984021aa40e4827297af25c418443b188f209a41d882d385ba0b4a229c57108a512ee25d8ebc979f0a340c1432d818a0cb2571c95b174d189648f841b0c4a09ca319c6331296250a0dccabb036e2b8c0dc4a1783d2285a531c7a314c52ede2db89fe976b114464f4337866e0e9c3694baf83f2310a5cec4cd15f12e3e277831f0a192e361cb8a40970f296423b4b6d864e14725b3c327184917d614685f496bb140c2898ac896b70ccc2af4b5994f6291259dc3a917992c6e1d6839315222afa126c6ef141a0932415c82b104a11da2b9ca5b14ae15cc1ce8abe86d32c7c1b44b1589fa28122f0c5e105992c3642d863b0d492c2655f839300f52c0e09b813314312bf653e8a8095f7229c57d4a8191d22a02575c70702621f6a56aca890ae226e2546c28d1719119e55d85ef08cd29c609e8139023a251229bc9750a6d287655d850f143928de01c868a88231594208402d805a09a251aca9516b128ae26685d0944b053c4ea4a218e1a0ba41a8474f8aaa07a43a74a0f853a20d413e435b86b633cc0588ab7199a2c5467a45818266160217cc7a305f1078609881e0852f0c5414b49bb8f462eda363c2d10d8d246e199891a8a5b20d463643c1878214b21aec16d06b9199609b866492a71e644a946ad906e1ab24d4c133191d01ee03d8abe87b30f6455d410d801e04321f3c31f07cd0dc6277837091d721345f2467582ba19d2015c4ef00551cc64748aea88ef29145c38a4088331cc420c410788ee041a053c8eb014d1e5e475879687b70f6c2bc4867886e219a145c1f5051501d603a83d0803b007400c81d49347008c00f81d4932f1c9431f43ff957e0b841ff8b928d0f1ad4343499394b629646188ad492f31184577462d912e09cc44389be8c2b185431642c589c22792107c9c9041e26f2148c291058916ce17482db0b662afa179c2f3157d16965288bf68a3314642d2452b941a14aa16ac2d505e1258e65b89be92a72a7c556493f88e6241a356c29d144910e60ae86ac8417082c6614433887210cc0de493782ba050c5eb46ad8b9209cc31886ac92372e6c28648ff8f32296452248e581562e4a429cabf05ce214a46dc16517362752179c2db079d0b7e42e80c701921e0436e82de85af0b5c17948b991523152444c95b0cdd108655f8557073a0f3a01ec1b7007a06ba0d8cabb10b61c1c08c8421161a06c203dc07508060f4a02cc07b00b20f5a40dc6ef14b20932404ca5914851f7e53d89a88fa72a7c54d42438486094c466445f8dca117a3e6ca5b0aae29122ddc1dd051a16ea3d9c5910d161a1403c8447079d1eb6147855703d22eba1f9c891111e0fca20cc7a9083112de65884b68a5b14b450d40fd8fee03f23b6ce67057d0b3e38382ce8ebf0a645d747538dde2e3a3a2c93f08dd0f660dd8125036d01f603a807d07b10f4655f8afd07a11c9e6918d3f12c11b4e33084248d8f16dc64e46c3889a0c04033452d87021a3c67480ff1a4a14b465882ec841f083c4cd46bd92e218c44a1469d889e11240de462d8c5a0bd2348c7a3111119663d18a3e8c930fd44bb88ca8313118443281888b2b223c4b888ca8b0729ec31787e688df1a742374379851e07741bc42ed87021a3c67480ff0776165425b8d1b0b060bb461c8690886313bc507442190b610c205fc421017d190643d8c1a858b158416245f7874e24da2c6ca0d0b1916b62b387c68b4b0bec5ad45a1918e109a2c6c6eb139217f22c2c2a1123515b643c8b1a8a57225c4cf87430a55) (ReplayFast.packedGroup 6 0x232c2f881af095207f2105c5f103ed011e2268abb042e07f442684ad008e082a16bc005151212ac4df42438e06031433682d6800b001455d8bf904860e1c52b8bc1157d0e1e0028abb04862a7c17c8335800e03142268301042e0fbc31e84ec85f31e8c2bf42478ae22c3a121c0c5000a2aec39b827904ee19b442885ef0a5a25a446682010c021aa438388a71152090c1238b2d0cf219cc38d81b30bfd0b5608e899c842f0e4c1d483ad066a2afa002c2d5000a0ea41d68334800b0314426866d04ee001c00282d5063a11343d18a9f14ae2b9447682f9042e0e1c180851b114a15fc0ba8067007d0e1e53d88d8866b2a7c59040cd819a00fa16ac005089a2afc1c98ba4852f2a242ba8a448367031c06482530f0105d606380c90f0229cc18a82d4800b0cd43368277018a09e43d18aa305ae1c04002832b0b6e18d42e08abf158a1c6c3c04005818a19b4426812b04ee001c16b86fb0bf200143818701036e2a7c3d18a7b16762a8c19a80c7019209e413a826f11960dc43b385f1036606bc42f84b50962019c3958423083a0d4c0ba86db17c21e044f28001002e094c14b8abf05d21d0c4778c350eb21b1a19ac707018a19b416bca7b109a06dc4e0425385b60a5a0bbc12d02ed06de4e3825282ef06dc0bb86da84b3227c50f4253939217e2030cc3515d2268427e81828087281427e850c800f001c0218abf00c2295c4a3420b85ae2aea104ca9710720e1a0d2c2091335010e00388e9157d001e33682770f4629f400381a5018a018413a82790a9e2f5c2f881b31576213431d8aeb035e143c12983a10bd62054063826f153e2bf447a88f3099a082c15c82b114e62fa419a87810f9a0b6c0214253909a322c35a863b0d1a25c4441894312a2094c12c89d3075e2a9c36a82c0834b0694030888703f90ebe2d283ae834b271c030409f834a234a003c00700c3027c0628786800f29f43d1800704f209dc13a866d04de032406380c50a9e2f5c2f885eb15762a7c61381b30dd206fc22a88f511e613344dd82b1106a09a4539806088ab2a7c51f8573075d108647983af953e2be21bac83513750c264bb8cba813f027c31d884d0df6124a0edc7f30ff22a9c0ed42d78a3606ba0cfc73710a205b40a2819f09de275204fc09f000e09e4557866d000e03143c082d70e7e1ea402c42d7953e2f5c53e87a30bd62a041d784cd157e21cc5958658813f27241e3406195020ebc55f82d70f9a018204ec561168d016637a8598800f031404e8871000e1e8a012c9711245001e04f80070792016454f827704de11dc52d8a57157e009403e8b1304e20b84351409d813a0c243d585b6861319b402c8a9f06ea027455f8a7914562f340bf89a9174a25dc184409d80b22a7c1ba8abf14f21ea43e68059153e0dd455f843714f20cac1588be30f0210bc04e83e307ad029e05388b68793008c00f811510be329219ac4fd141a16f210bc023003e20dc08a885f194902ae31183c880fb06fc6524059950a016406380c910c60cd202cc0c5018e0324431884d0df6309c61e40258cda02ec0628087018e00943c0809d00b2032443185b514f22afc613888f066a26fc10b8437187a1724210881f1026208c03c8a0109fa22ca02cc0870f0202740638025157e03241f4809f04f209dc13a866d04de2a7c02c8b9b00fa205c23b8a5b022a010a03eca9f022a010c54f8a5b1056298a02cca9f010e1e0404e80c7004a2afc06483e9018a02ec3368a79184e0cd41e38217187a172440f881d102611dc3e689830f6610dc500803908a9010e55f843717262b840558abf00fa016413885f30086280439b81b288ab13441a8441989fa283444a4133954e2802003cabb0e6e001c06480c71736218c54f8a0108aa10643d4813288ab2a7c55d873714d62eb42664133931e11da003ca9f018a19b455d885118b6031c0648c4d0e6e152c0038abb10a21cdc2334007800e04cc31b84a3102e28ac2da84db0d1a1152251c13b026619b45964007818a152c04f866d1576214462d80c70192313439b827704de001c55d87370b6a1a5a003ca79094624dc5af82730b9217a44848a2b099a09b44b58817148e00044468a5b14a21e044df89b9010e15643ae80068d1b1adc4b586aa88ab20c4569845489b7221c13985c909b61852003c007044917f64d08b69133911564b18a00813f1e6404f426189fa0d420bcc85118b5034639f8abc813f0324063809f0b6a296453c8260813f031406380c9013e04ac13c866d04de2a7c5c3886301a205e422a8a9f11d5136e49989310d55115655f839d086e10bc4bb881f0d5618ea0cdc2e115c105e6062812b0a9602ec04f88350cda1e5c382859112ce259426d81790ab221145f4819b10f20b420bcca670f2e17f44d086e710f21154168817913f9136e27e84da81a3152c35886b30d6a1adc068889714ce200c5058a07154e1a345378715100e309c2e440d1957e1adc35a88350a9603445538a6114de10dc23b87c3184e1722068c6b30d622ab455d88270d661ac452c80d0904f17243768b068f872984376880715e21f0c17480790841152e53f885512e5034644b8abf08ee30844cf824d073a0ba408e8437031a10bc57081bb01a20164227854a9007299c3a18bf50bf9066e53387430c4e2684114855916be066c44b88030791136e05d82790cda))))) (q (q (q (ReplayFast.packedGroup 6 0x1e9c0eb432f950a3042160c9c3058101ce55f80730b350be619384de84f325dc217427788fa09d20f8c5d50bc104be0f8812f04d1080640685ef0402225c4de8c270df2276a13ac1e90105099653e84e1147d091e35a883b17bd08a637e8b6b125d04ce18e855e81d720c409940e99cba256472f4083872e091a038c08300e20f5206ec14b1399016e381876e806700cc069402f805e0f6c0b88c5d0702312422883ad015e1a62017c3db005e05c462e8381189202bc50a402f84520f6c0b88c5d07023124057829d01ba016c1ed8381189208a421f898b005d016e14e83db02e231741c08c49015e08a421f805b153e23c433e8c0104ca0ad456740dd95760bbc41b84eb139a079c555402f87b605c462e8381189202bc21480e9005e256a02dc28101ba03ac34c8369006e016c069426f88a20e9c212425982961252114c3db070231240b88c5d015e10fc191822907b605c42288c5c84530e9c21642059576337c371823e83c31c9c02e41b9851a31ca0c3c94b0d79019e27f850b1591010e52d8557020100fe1fb83f8807b00f401f8737177100fe01e8043063a09e40028a9f0e6e23045298b15176100f65e08abb00862afc54f83e7007a0eb41d481e1104100f601e8005007e282c50380670d621acc2c78897118a26fa033c0bb1576010c55f800512ee0f9c18e842f088e2a7c4608067030e23144608b7f070d061e1b582d10c3a2b0a01fc0051576010c1f38a9f007d01d6230807504e105de102867a824f397472f897d18f62b7c00181868143067c5ac404380862a7c40c8839106200f400288c5118214dc4b680a1140e2812033c8c113f5010e0938a9f0086019c5038a0b017600f4002866d118a230429b896d16fe0284343861d1375010e52b8a9f000a25dc18e8177088e010a0bbc66d025602ec54f800504f209bc0bb8c810d66069c342861d007217540dc873f118228120dcca13023a0614268803e82ef02ec336889f0256295c3a18a9f000a09e41378259145a09cc08e82290dc221e401f84d1030a00e42cf86c6824f2f0455f40a18ab21672033ca57000a25dc223831d008710bc1d68ae4807f2304501403d953e00f401f800511821e0415880431576146c13c827704ea2e6c0bb891a808707845818bc1157e295c54a89e4807f09e4002803f1182228418e8737008500fe00288c11736228201ec00512ee001c1d380010192031c180803f0a3212a425784ab17160fe431e803d1182087a01ec00504f209d4336803d024e118446081e116062afc5918066807f00144bb832f000e0e9c217827904ea17dc1dd803f04f217dc0028977065e0e9c2178737075d00fe01f82f9097215a42bb8a57037210cc55f40678c2209b201fc51b060225dc03380a1024e00fa1ddc27915760cbc39b85f7000a25dc1d3842f075f0d2428688c113f50a5614a84fb0e250e9655f83a510d10e2e242838a86bb1ec43da8c2d1c050cd61c083ba859f20d43138a6706b9093e2918478848b070c3b740a1814202a41fc423f99d203fa118ca73087e1682117c1f50f3d084656489cb092d0766108822f137906ce0ac80c518fd067e0f587a3050505f618f82ce808f1bb4118880710022a9c4cf40099a7a354a002c0470e6e0f3c062866d10a2203400285ef0d52080400483ef183a1f4c41c85ef110a163c0be827280130314336804710a217bc10083cf101a00240cf8a31184e1bfc37c860e833f07640238737153e0c9c062866d10a217bc35486b704022dd427683cf000a09e45cd819f13b608fc1228241049e295c5258abf154e06cc50282b111522602127c1d9153e04ac02382f913420cd44f78b2483b30f3c02380c510a200143368737153e228427685ef140222a43548201140e144459686790ce60fbc00483af0b4a093c0ec826d05621bc43c089db184e180c24181b287df281c505858e879f222c002417d8df21df43b74047800a19b402386f3018a22140be4047808e1e8c55d80050cda03144268885111617e4551849d0c6a018419384ef11b5018654f83ce808f0184002866d018a09d413c8047110a2aec551884d02fa26b44db8491143a1bac0e186d70be21f2c35242ed872625e2030c0c505da2964080866d1546001455d89ad00c10f3e16888b085db213462e80bb1892293416b8ce106b62aec4bf8ccd156e33a407f8d2902e21e8469286c10eee12dc1c2812b079e378c59e8deb0cd6002c3c483c31c0a1ec43dd8a9f1dbe39c400280071c9219b41768aa318d60184784870902022afc71a8a5b0ade2f0421b89551bee2c246ff8c051919018606380c904ee218c2b9806083c32a7c41287ab0f5222c2030c0c7019204ac13c826f0752218c59581e10a9a148c1c584e505d230d4030818d06961a7421742ed85da222c44289c9112e17242e586ab117a17ac3158b2304d90f3e55d866d064e13bc46d8aa285db04fc176418792fa103c1b3885f006a06340c3811d186505de0bb8aba875f1c742d28a44870f2f0455f42ed8282173216bcce11576333417642438f462912105ca5b18620f3a0fec5451596292c52441af93ae225c0fe4047941a14d2002c005138e19b44e480c502f9001600289c114f50016002824305ae1c1c54f800704f209d433680c9018e03140d78707008d06be0fe8701109a12a44318387035e1a4410585b6870f) (q (ReplayFast.packedGroup 6 0x5240d04229826e10720f0c8ef06d5038e42d863d01c61aba0e8c443052905d654e854a821b04d44d440f991ce304a033c15f0219016635c8b38807f1e240f08306805f07446668ab7016200fc29087af1ab600bc0e8803f0a421ebc6ad8ccd156e02c405d8059153e1e34556405995760bbc4568d2f00cd00be68d8d270e4e0bbc017865f0f461f4a01fc1d1199a2adc058800b01f200fc3c482ef0af2349c0b88d1b18ba08a402c815702a605d2114c17110ae31743c6870b0e722a7c5f441d183a202c4347817118ba0d6c66f8c01131608a20e8c00b04c6346c0e885211ab61cb454f88ea84c7349c3c485211ab6226a0c9c8a9032508a621f80bb09b908960b8868e841f2afc1f483ba841b2a7c35341d19a3603e401f81d10f1a2a7c426855c83a30de40ee828f18ba05c43478205054a052c14141938bd616e20bac06f08a20c5421f8a73085d05ce23e8a24829b34bc3658008826718ec5428bda81571fb405540fd816203e60058d290f1102b654f869080cf34a469e896080b3356c29080ad007e0a9c231403f9a5e002c3c587890d96346c6934027804e11e45198a3911de23b41d6803f152a1d0432f85b711620c9c42685ed00b21a7c3328c6b00ce2f6202cc03d026500fe01388ef11da016407c82d1115a00fa07cc02711da23bc16880f9029600fa07cc0f9147a009c47688ef05a20a343808a33109a1f8c09a8a7103d203f402c8479075a04d43808a710a46063434c869d007d03f62a682630449016651c8a3d004e23b4477847914660eb4168803f051a0ac405d80c7000a03243c08a7312ea25b413c802b0e02016409a865f14e22f3c0c1803901fa309c4de85c915a6164207ec86310d903e601388ef0aa900fe55d885108cd009e23c80f911d203f41d68b8502ea00fc1d680fd184a189c26b80f90296009c5198a3d177a080466080cb10b61c044d28c270fc623642e487bd04f2111c561403f81fa03e423c8b8511d20eb40ba803f075a23a423c80f901fa009c158814b0402330447688ef147228f45198de3026a05cc6fb80cb177a07a45d384d710b631ac1e48ccd156e02c426085791a52346c393800b0f12356c02e83c318de34bc6918edf1ce239240c9877111b232244e1818f067225d44b68279117610dc5018e3314161ffc0a6417588da05d20b9c3ad11d211e40a582011982032442d80c70196135c5c288ef11da0ec40ba8193036e231464440fd81f2052c01382b10402031c539403f804e0ac401f885d181500fe6058027056203e407e814b08f2032c3c084ef144a137c03f8099007e07a4337819709d100fe03f82e901f2140c289802708f228cc51e8b8511d20eb41078c27029607a45de866f172e148c44a849b10b610243808c75007d03f615884870f02302a07cc8ef11da2aec1648bb8804f28cc51e80f903a208a447785b71ab611e4260857901f20eb40a588e911da23bc51c8a33152a009c0e8864f196631bc2988a1b0c1a34bc58e8ce101fa0eb40a5802703a2193c659862711da183454a8a33147223bc2f588b11406083461388c302e6282c2e48689136a2b1c4b288f712ea240c3a240fd8296330442d8d1b1ab613042bc8ccd156e02c46948d3d12c201745be8cb312fe193c3e08ded0cd6378c34983ef16f6002c3c483c306ba1eec7248e550fb21d847388b4d077a29346248c5d1d7a3b7c2d385eb1162280c1068c27118631ac0b988d909fa282c2e4827312ea25b43ff8c3b01fa3ab44c48957137e070c45a860684532aec3b188571215080614684ca83a311b41d688e911da2e1451c8479152a009c47785b7163a2aec0e88175829615c414681e90a4633041c580a3093609f42a482af0f0205d4272854d05fa102c1748613194a04a427a8507186a080426383430a7508060a582830e420abc0de41d183a2031c1c58a7283a3052c1518323177d06860968748804f2a5423c8a3911de23b41d6802702b206840ac885b198106865c7832709ae17ac306887d00cd009e07c8a9508f228cc51e8b8511de23b41d6802701f22a541518a33147a2d6c19980c70b6a13bc0d0402789de317c0ac802710b63302013c32702b217ac26b84df0b6e1dc401380e70c1a21f413985d503e22a844f88abb05d2236413c834b0401019e30685eb08fa056427782f9144a16dc4ec8abb177625d44b68279059216045f98229086a10f41c38a0714161e0c0e88acb0586019a100cc0d179d068622b8abb0ec6215c0d040f9952a11e451988ef11da0eb424a80f903ea15d41ed847d02b20c9c27782f909fe124a07cc3270c1a124460c80f9090e12243a38857040103e6306849109de05640fa85750a92137c1648581070e03e42494495947223bc47685b7163a2aec0a58bbc89270a2c291854d12760aa4309449182b22ef455d4479892228f423c4491952a23bc47682a30c2d11e6372872917a511de2b28090829b2cf41ae85670f8e380c70c814c875f30c44c983af04d100ce3af8299022a09c4076803288ab0cac5da443388a21a6a216cabf07260ffa08fc14b177a001c456410b8216047c24486da883b04f42668ad8813f027c465440f8f1a213444c43f792fe2aea1f7c75719190c5e009800d07d20c5a1edc47d0a910f3e6468c67185a1b121ddcabf088a214a1d7cbf105e5060e1a4834b03050e1e14685ce86d7) (ReplayFast.packedGroup 6 0xc12027cabf08c20694042842d04e1013654f8534805700ac41a814d09f2029408981110656015443382e7086e0d641a8865f054a013408880a502561152026c9530b8205ec0a381890726007c01181250dd20f6402580f7009a013c1c8852f07560e3c09083fd08920224294418985ce158c35141478d6218844594111814a2a7c1c9865f0a6e044c27c802b106a172c17384370222051c52d8a55149e116c35086a300f2062415e8a3713ba099c2e44147828e04020e9c65f106a2a7c442888b0b92286430d853a82230b9c54f84f900aa20b41a7832306520444468826911160aac50c4147814a154c08984371552084c2e74113953e14d2052ca9f157e14d2015c5cb029a0294089814703a608ac4538a9f09fa0ae452c802b072610fc19587990b56290440f81f784f207da089c0a5029a172c3cc8a9f14b20a5c0b882f7029a029454f81130b561602089ca03006e13f421d842d10be1c82052c14d0b962a7c55f8293114e029408d8112814b029427e82b90b56147a149cabf029a16ac2c0422b815e11520e9c32b153e1e6452c8171006e0a5c64881d305d22bc4149801f010a100c1c1822a852700dc222832b052622ba17bc085080606961f98648814b10fc1958a9f0f32296455f8513006e0a5c648835305d22bc439081bb014a0e0c04282f70e7e2ccc4d381a485ef22a455f8a9f0b6e148454a861f07521c3c20a822b87e6136c1fa41478656210a084c8cf11a225dc449408995de1cbc17e82f7094a1284044827104d20424091822b028d0afe22684a6829b053454f8535157e00f4249426b8e6e0d1a0b8c3a11719053644d8a9f0b36052c3658d2f199a2adc1c0878b12fe2a7c29a8abf0ade38d46fb87991dbe39241d4814d0f322a7c29a8abf025624544fd881f134a29ec5e583a90cbe052c173843707ae219413582c30d32039c63a414d9d5a169c6f18e71086e32cc62e884d12a6103c0b889a519c2063c1d88beb029a23243d78d390f6e0e542b38c150f8e2bdc1118e551cd22d3457f8805057e052c55f85bd10d50afe33f8cb91bd637fc6468991057e3ac47638ed70d0215ec1b68cad0ce23b4c7608ebd03d20ffc1c5808306e2120c3c0860484cf221413345cf829617022e6c3a9075a2e221f7cded1bfe0fba2e5ca9f02ce166a2e0cabf05ce0e4c4328b928b7b2afc21d8393157e0ffc19e84ec8b7318a44fd45a19a8e1fec6a2402180460084604459f827e05040c7416d82ba05b40c740198032006c604459d9bc6118a2bbc7990aed166e53d88fe8b332a7c50042c1940e0b0222cc45905dd15ce287847d072d14c62b98d38872f053c17c41678a621e6432f8835109a2a7c417883302ce2afc1cb843716ae001448a837107fd164e44b8bfc8b2329e43dc4581953e2c8c5818a348aff32f42864579879e38f22bbca9f170d06be0d78abf109a15dc3cc8a9f14ba147c52088ed05a22fa22bbc1af157e2134167865f196631ac2f282ff04e515ce4bf88c8835f15cc0d7884d0cc60e7411b863516ae1aac00286b70d6a0dec48a88d9124a300a2b9ca59020106be0d78a590201153e48f854e835f197c4268cb316ae17942f580d1135606ba2b0c333127d157639f8a2a88af0ccc22b4555802e00545398a228a9f190c139454b991a114a231cdeb08c514ee3908037146d14d6298870882a305440a789fa8a632a7c0138bd088c7102c2314521952a0c4228fc8ef06211466193843710910ffe55f889507fe0f242ab8074881b103438445138bba009c5244511873a10dc3f8450d8b26301a27fcd1b094513ee445809e89db01dc49544d7829a346c393427b8e221b3a0f6c16513a907566f6869283470754464416190b6213413d410b89f6009c55f83ad046a28a426b888b18ae13fc1938abf086e10bc24481610aae07b40858b11085a13b456a807505ce1c1c20c81a289ff00043c041a38346266227dc88b00020c9c55a88a7164e2afc1ce843706c210bc3c0848903f213b655f839d16220f7c5c944df94f6147a26bc4d7157e009c453871689b725dc46644d795760c9c1ce8437085e25dc45388a287330e645ff44d1829e13bc44a42f989de0be2102c36b040a333223cccdf08f1118e57b8463185a37fa245c28d0915132e19985150a39131e42d885104f50246208809089830a0c2df8540897316dc5b844b7953e1c221b5c36b01fe2cbc58b83348963034c32f86b918b112be4bb842a894732f460383bb093b164c23d44978b7634ba1e5cc5d079512562668b62879729341e54493889a0c7464f436f92fe0dba248c14b1779103652b802715c9101e42f8407081a06f2143c03d050d03ee07d891e88f734bc1b7417182e203fc5978b1717d511e61128ce9165e0814233cccd17d50fde1bc88c9199a1b8c1fb403f8ef200fa165c2250595118e70d8b3688a7386c5bd441d9c361eea1aecb7d06b9102e5be8e0487b72cf41ae43859aa20e121ddcd5114350d6e1ad8d2880170d6c00540b18162349a1d8c0b11a510e06058800a80cb019433b437980ca34921b5c3810ca50c861c0868e82e305c4329425590fe095203ac075157d094e00a8252825f2c7c097431b826a29c2177c3210761042e0b0810a8417295c10542d386360b4a161c39708a50a9e1d48b1a854711ec5d74295855a2c32131c7a517a5068609a86648293))) (q (ReplayFast.packedGroup 6 0x1dec00e83c0873729e452b88e90ad50bee1cd82fa87fb0ff4136421184220b5224ec44d18890bb609a8d38803b00744d182ec8927186c34544858e661d4207dc70314f6303c07d8b0488eb18d429c446f82ba03ee3c980fa88d71884358891c88bb331410a42c7855e0b1a22dc5d704d905be3c98a7b02de269222ac66102c10c2e724856f061510ce064855e81f71c0c42b80fa8853198432f8938882b213432f8b9d0b4a322a14fc9c9053d103e4eb8b04834b333409a8d1b034a0b5a1ffc4710f010ff627084cd0c290fce37283f287f7270c4e282f5036d0e3613685b707190c561e5836e80db0a3408d80490c8a0cf418a806d04d10fd609e84b8805b11c43c08aab14e600b216ec2dd08ea1d3a188c971111e06d4188832e85b32afc2b1826907320b6403a43f38e52098a039cabf05ce01ca1f6c3ed0d9a29ca1f8cabf03120f8c17243ef8f5623d451f437782962f0c100885b06ed092e32f824a84a31acc341424b909a31aa098c57d03ba0a940988251049501160a5831d008a03244d842e5886e329a05fc31d008202fa03dcabf0726158c03d82e504e106863a081a084b30a3412c43db8162084a039c43700e5080e55d88570e0613242f1820285a718c429f417b88d605ec0b48333089a21fc21282d30f010f66062851087af346c64a80210032097c1eb439f98920e7a1ebca4d1875078e2af80c703c50f2e62483ca878b00843bf433d89f20cf21d7cabb0bde07845d08c6909bd0eae5948272873f31745268176870b37dc02e8c150b3a2bdc60385a115150dfe1ca849d07090d4e1f78e3c867f1914134433d83ca079c3228ac104d1013e02781e115760ad42db8bb90e760b2454a8716825f1914097429389c2277a120cabb070206e655d8bb90b0e0b22029c55915d9013e0298abf157606e454f804f065610dc1c98279000a13720e4c3930a3106e655f8053024b0e4c092418b94ee1c72070ceb3052501c642b8a7b11b1014e55d80e1031601c4195899700a501c655f8393086e038426e842f04f2031c3308abb0bde0a3442b83a10002229c3c08b1f132e25a4592810f0482072437b818c80a70c8c4c58abb157e0e4c21b85ef051a215c0dc8661018e1e0443e8b1f021e2b9c0c6808d00a60cf4038845d0e061b3a029cabf00a60cfc0c241b983721d2c366863d13d9062e19384ef157e038421b8c57072610bc13c818a834b0d4c1bf857f141201920c5c661157605642f7828d10ae275c1d08001114e0e043c0894d12d20e3c5cd810f04821c940d28639031503860708abe867f118419f8b9281cb28343928a0081c30314072898b0646243c0dc86cd073e038434c40e5818a10dc2148317084e0e6c0dc895b163e07940cd80e50a810e8655d8ab113d90e466f18c3a871f30bc55d43838726012a1c0c88b09bd0b8e14682e286ff14341a94379864e0d821b8cab30eda25f4655875480e72afc1cf807286d72a7c2e8435995761c0c2f7885709910d4e6978d39180e235c2514205864208121a8c63518b10d3e52e879314f6144a0d1c59d15ee1dec01081a2868f0dfc5004311899a24d445c40a5887e029405d84dd0176262c534430d85d20b9c3778a590a110c1604b836c80b717bc164885700b50c0e76f868085fb3b5c34a42f7908e149217ac84710b22b2a165c5030a390b0e4278a10847f25fc11f40d192fe034215cc3fb12810ade04b83a284a73ac412942a39bc60f6a14bc3c510090a4e1e28ec684cf2bfc402425395fe3b1a115ce550fad087e72a8e6a84270e043c4400b80161e220fecf091021077e7848768812f3c2404b407980f20bd20e9ca5b14ae0eba084c7e10211069600782b683432dcc2ae419b801a321200bc01704a506263fe8abe82fb13b455f417b88d605f2032c13500c9059e0a982a2829b22a40d0413586d60de2088c13d026a138207fc46b0a1e0442068c2cb01fd029601585770b5605ec052832b01760622052c78d005618ec42687e5014a03442bb80f9029a199c0b380bb061a10fc18e8428831310fc26e417b80562afc0bd832b0aee0e74435417b957e02ec01580a50aee1e3431d884d0fca24640a64171940e300a0a6c17512e2300c5058646814b1e3401580a5029a2afc5a7816717ae19b450a40a58f1a00ac0528b4f015e0c9c61f40a5814a2afa0a6c02b0aee0c9c05d892c828f0ba439a40f7886e066a015c02b01ee2afa015c02b072604961bd8327086e048e13c800482270d7c161411189ce2db207dc91f0b0503de54f853481bf378c4c240a5815e10ca044ca670e86225c44e408590f617ea030c43d085d01362f380e90099015648181de80a31214091404f8e6e27ea026c7110d7d012e2288b60805700ac0258393089a0c7421b842e80972a7c0158abf0096113401e8698805708340a58799153e2964015832b009a05c421b8279000a1812026ca9f157e14d2025c3a9075a0c42015c02b153e29643cc814d052e172c10f8a031646230c1b88a0b0a6e0a940268abf02e210dc0258371037e00d4390404b809e0af401181bb0dd20f640e988cb11a225dc4b6804b12ee037c3a5404b80aa12d413c832306520c0c028804a80ab0fc41fc863d080a015435986b50b1e16a423780fa80ab25b432f8537106a1e6454f853b0d5e186c422806103fa240c2a2823508de1efc3b5405180a2) (q (ReplayFast.packedGroup 6 0xe6208bcd5b189233841028abb12fe333419a880f180e378c0ea401b89f2045c00d8338847b2d942fe41f39d5a169c2c5412d95660f2419c40cd83e60c742af80c71c9238cc1c68abb12fe3124670820506420ec466683350842084c6ad805d07861b2c26a8d2f101e301c1ae8cb3011e102c1be8af709460ea41788447089a1b4c022814b1ce22afc3138a5d004e05bc2cd85af0492172414e81190b8600e46f181d50fa2394410f8b4d077a1164022844d0752052c2b88301047a14dc431812d00a2033425e44599d7a11640a58ead0b4e099c61185550a363b4c4bd83c9024e2aca0f9cabf069e135455f8a7b0f2605bc54984b9071a2aec6708e490d9613546978cb3011e05bc738853f1c6625fc624820506420ec466683350842084c6ad805d0786203c603835d0b3a128c1a98e51043e2d341de8df7157e169c6f181f30b420a5c070854508da3af229fce3312fe312410283210762333419a84210426356c02e83c3101e301c1ae859d09460d4c728821f169a0ef46fb8abf1d5a169c1338de303e6168429f44b99c1638342cf816d11be063c47180f3097211aa2d0cc950eaa0f341e4833889ab0e342488aba86db2f9c40585a709a907ee2d3840b15ee128c49e8b4d077a1fdc0fe836d012e15545f38ab31ca21f446f181d483f307e40fd82ee86e307cc0a2837085831e1447082c086a737dc1a9438d957e0e342d08a5d091a064c54a8b488b432afc1c68a5d169223b405e43678592215c3818089168613f44f385e9175a2ea412285a0817b07843c7860d0b6e02f208bc36718f61acc08b8baa860b07f42aa830483e738cc55f8ab303e60dc66fb83708b4724f43fb8b4d056f07f461182b68b3709242ec4245848a168a2c7c5b70e2d162e133825309ab07f415bc555056d0e362c7858b157e009c2cd83a908ca0d942d5816f06ca119455f857f04e613541c645ab8cba198434c8977089a16022c5c58b004e2afa2d2c6b30db116860a587208b170d941d4858b0cba198434c8977089a16043998abc8b17162c55f459b94f6017a2c5c5ef06ca215c381878f0b6e1c5c164805b04da2eec5db8ba90386166a2b5c6970b6e1c5c16443138c962d5418942f1863a0bc229fc2530a7e15aa2c0c58b04d90a962f78581121e0a94305458f8b1e2afc01384911772078439d89f30e2e2d0a05ec5ef0e06078442b8b4300b60b245dd80bd038627fc2cdc14b09fa1c822c7cabf069d162e2db88a28b03216c428890e84c322a405e826113fd15fe41e8c808aef2f9c1e68544860725ec76983028a771fdc5598c230aed0c0e40583030a7515f66f183ce87db378c1f6457b8ade114a2bbc97b0ad71554769851a849b20f4377824c8a630344298453b8a76107620e836c8a8b1514181841d074614ec2d38ed28abb16dc2ae456798d614e4139863d00062e422aec5ef18fa2c922acc85712ee321c63a451b883a14ec1d14481953e1cdc240446f899e1712221cabb19c225fc541429b9bc61932066c51b063a278c36180cc849b09342a7423f827e11ba04ec44305360272102c321047e0812181ced90605077e76b81de8aab3b5c18145459d663b0229fceb10eb5102e6f6840a8a773b7c65741fd9dbe07f220ecedf0ec908ae20e822a8947159c115418183021f1a241c41d0f8d114e20e87c8826b04d4360442191921b021e7c3cf08a50fb61e78e3e873f323471f436f87da128a0afca9f02bd0c5618a839e82ef0dbc0bb419b801e066a00bc011002d0fde008855487db03441fb437594b20aec210837484af07a404184830f021d2c1f68360842b009c31d897114fa12845e183770922250442d8215135e17ac27041cf839e13d412b42a387860a8a01fc05d007e0a8a29bc1fb03f208f229ac4e115f908f613485b304790eae1d58abe84f711f413d452f804e295c54f8af885872a7416142f982b20be224ec007093914a621680748a4b2bec5ea447f89de11fc51244a197ba2aec0a589711366128412843f1957e11c42b1807314e60fc218bc0c7062d148668d8abb18920c84670823f1a460f2c251451f8f26202228eca210e1d14661948866868f28341a342fb85b60bea24ec3ad06f5120642b85ef06e61a5c3d286fd056a0c6c3b781c319490346068820486e71c9438f85b70c7d0d161a28372886301141a0c14b051a13041a08bbe87ff07c4139439987fe29d21a0c19915b90ab658f815702a6031c24e427b863e10c211ccbc1047617bc1c9843715322a4c42b82e517da08e413c83a113da290c563887714da1f5435b827b037d08ee19588a707420b9211ccbc1086e0b9413c83a1047608e20dfc393086e0b945f68c748077052c03e81bf021e2b74134803b03350556240815480832afc146814b055a010414184370caa256a0aac12d03ca055216cc4f91582052c44a828d10c20f242388abf10ca0b9c2b1839917262e8c1a088ab05b1144e12882728a23315c1928780898b2afc1c984c482c72aec1908ce1047e0fdc6ad84910ef5057e4e6815f0b16058c4e6450f85ce0a344328b92858725bc1614509950a0a7a27fc1f104d913b631a89ec89b71bec54284c99392274225cc95f05e912d642b862f18d614cc369408f957625fc6708ccd1ab61244047446b8c5e11aa253c38104d91296724856f1279128e4bf84fe89431984334401d826a) (ReplayFast.packedGroup 6 0x17e0108019031e0af403a40519bee120c6f18984803737dc654857c802f006c00b84370705005e00d8bc1002d009611185a2802f005c5ee8abb003600940288b3f07e2043459f81b5062213342028b4914b6062202ac971111e04343c98a850ca2147c54c8a93099a2af438089f313a2191c04f89c3138a225c2c182f5129e11aa012c01700a22a1400d86510a3e23cc5e08a931532296415d8793021a25c426d826d157a1b9c38089e913e6267c01285950c8e270c30c858305ee11aa028c01717ba2aec00d814b150a12840f4828d06ee2f6405188a504ad005e00d84370706006c1c9843703f231241908c5d149a03441d8821301e6135c5e08d5b00ba0a8c2b78e49002e11940c9805101f638d42d6801d0f260c340b78de31bee30541ac883d1ce21bbc02f8a591726338411084030796063c0d18163094a26145a687d1077a3944559836d017a3af2028c01b072610dc0fc805100aa154c1738bc101e6005c0b7879308ca20f437782ff14b217242a785db0f661984306842b0c0a25dc27d40519ce23ab4624832118ba293406883b1042603cc26b801b1782356c02e82a30ade392400b8193019a38d42d682230b4e378c6fb8c1506b205bc3c9805114b20934670859f07962bdc0b184a5130a2d343e882671ca22acc12985550a363b4c4bd8ebd02960426641827481f7297454a8b4881e7005c2488358803b29ec3c98465107a28343778a590a3e206c3a98b79046a17242a788410c1a176c24940179bc6006c00e80170a3203cc00d8de3003a005c28c8055048205bc00b82ff0036052c27c8bc30402255c42d80c7032206fc0b38a7281e7006c5e0801700be2aec0a58a7b09f20b9c1c984370a3e158c287811b051a0f242458627120202f436f84c305fe07fc5078661029102f60a5864508e20c3a02fc85714f61e4c38187e30b0e19442428a99152616dc6298b19058203ca02ac6450225014600d839300aa15c407d401780362f046fb8d5b0d9629346248c5d199a34bc1768c07130a017c66680511ce2006c5e08df71ab631241908c5d149a03441d8813500ba30542b78e4904260a8c3658d2f05da301c4c284831d5a088c2d3839302de02f400d8393086e07e40848547002d042600d857100a2052c6418b10817b3af43fb80fb011e0f3c2528b4d1846155428d8ed312f62acc72883ed192a0ddc0c7405f817a05bc53d818f1516017c1e48aba81f712142c3838101f616dc2d582c909fd005e00b835e80ab29ec3c9816f00362f041c984850bde1c0c42b85870a2e16dc3f185ab0c7a1fbc3f4855d021225d44b688b5154e2ff45018a9300a9014600d8bc104762aec2f7870310ae1b3c5dc873b056a1e4c53d8587048206e411f8a5f04fe15c444587e903162ff45498902803b006c6f1801d0a32124453d8bc1072610dc55d8bb9056a17bc381822b10ae1cec367823d025e0e0460781d908ea182200ec49100360e4c21b805114b229ec3c98a4503f22d242d38ead178237dc6ad8c490642317452680d10762333409a805d182a084c151856f1c9239c455d8cdf04762ee415a8239045608fc39e873b13d22a5443a8323047a2de471a8269031e15642d68af7044612945a681f304ce2acc0fe8e5107461f4404b89850aaa007461184bb03961c6a05ece711d5a006c5e08df71ab631241908c5d149a03441d88ccd026a017460a856f1c92084c1518483044629645a4854b094a2d340f98ab31ca21f441cf8e35192a23b405e808e839712b475e4051892207d400d83930aea29645e08abb04762ee415a873b0bde1c0c11588570e7a31ac367818b147227a41b28b7905921564000838110ee1a643c080510acd062e50188c31416215c38185ef03161e4c53d8b190fce18f431a81090b0222d40e58592853b0fd41a3427f890a1602124cead0b4e0c0a123c01904fe302211ec2ab018e12bc2c042379d5a169c1338253060908ae5e08661086e13743a5887512ee196c32e82a4843f1ac416941f986522d420eac1d50af1052627c814b12ae046c0e18bab0fd61722096c4530d9208aa08bc2ef03f2052446e816680370e3455d801b157e2cfc6598b3f01d32bec10a40cd88ca1634533856d0c1a1e442bf824c8037006c2328abf14ba033455f801b08ca009c1b281930b1e2102066cb4903262a5200dc6cb1c9239c46248321071a338410283b115762afc3138e331ab633344bf814b066a108402e84d51a5e203c60380cd14ba0d3c54c8a9316920eb411b808f02de102c096837d063a11341788aa515ee1b4c223824701d2006c49e8117169a1f446508e71157625fc6248ce1040a0c841d88ccd066a10841098d5b00ba0f0c4078c0706ba023c205837d15ee128c1f280c7008a169c14b81fd0746025c2aa8be71d7a1914238826881d338cc1c68abb12fe3124670820506420ec466683350842084c6ad805d0786203c603835d08162bdc2518abf0c4e3ab411180e91ab63124102897f199a0cd44078c071bc60752074c7d11ca2087c5a681f31566397c2f380e911f22a9c11e412d819a135455f834f14ba2d241d6823702de0e340478abb12fe3124670820506420ec466683350842084c6ad805d07861b2c697880f180e0d747248e711c6616741a984a31ca2087c5a683bd025a07cc2d3829703fa0e8c04b855517ce3af4322833d051a)))) (q (q (ReplayFast.packedGroup 6 0xd82066cbdd15762a14250812c80c32bec5ee8abb0a5e085201acabf006a12dc1468a5711d2251c5a781eb17ba2aec275814b0cc20a0c42d84db12e217e201ac035157e0ea431d852f14ae23a454c8a3b128e018422682f10da6111c33a80cd1576047c0a58bc308ba216c1d58b5f091e27842ef8701124e1622066c3a9089a1b4c31d88570a0a1694099868d019a076c1394061802e14bc074804e806b2afc52b88e9006a00ac223894709b6128420f4035821a2bec29a402580c2009444d8d5b006a005c7388bc1009e039429084910b0e0dca072c0171a36312419080b11136356c62e8a4d01a21c9c01f8e490ade013471a85ad086e01742d3859d094a2d341de87f703fa0e8c04b855518462f9c7568ab305ce158c7288247031100960128bc1006900960128e351c9200d42b78c490642005c68d83db0162317452680d10e4e333403283b9009e25fc1bf82a30b5a01842d38437072601f42ce84a51ce22d340a583bd0a1e1fdc75682b680fb312466683b9149a317400b81a505ae356c42b85ef015a07dc2404025989233341dc80350ade01847248321002e346c0588c5d149a034439384b71ab639c41728bc100ba069421b839312ee37dc027803f109625fc24880511a5e2fb4128807d006a005c0308437072612dc17289771782013c0fc809d17da346c6248ccd0772317452684911a5e05dc2b78d5b034a0c8405880d10e4e00fc724805d1bee212c0288449089e29ec1a080e5066200946f18985031501f6670808f003632a42528025169a046c1de807d06da328c559839107da39420d1c1e114ae12dc53d8b210bba23b447e81eb0f4a20a430682830b6e17ac563885b14061ad435b8363036e13cc55387c50e2900d655f8035009b0fcc0f081a2806b392403081ab15322a4c6248321002e346c0588c5d149a03443938abf096e356c02e83db060e33341dc81a506ba0a34024837d1ce2078471981ad006a005c0f081ad18920c8468d83db096e356c183835d0862000402d81c3009a167465285ad0236009201ac08f08162bdc251802510c200d463d893d169a0ef41b68ab31ca2378c0ea41ad95762ee415a8bfb0e762a520d5c0611c922afc00b8b2111da29ec2ee84e10f4a31241908d1b0162317452680d10e4e12dc6ad805d07b60c1c66683b9034a0d74024837d1ce2078471988b10b6e30a439d8a031576023c20c8c7b03f5012655f81e1034e005c68d8c49064202c455f84b71ab6317452680d10e4e00fc027805d1c6633341dc836f0b3a128c012811b157e005c0278c490642346c0588c5d149a034439384b71ab601747198ccd07720dbc2ce803f094600941468e7103c201f40248ca518f602f40e1893d169a0ef41b68ab31ca20d4c047838100b5069e1f981a3832605261368a950b1d00960a5828d1ce2169c7568127004903963818857101a103a030c06117820392030cabf00c2045e0f08149053901866248321002e346c0588c5d149a03443938abf004e295c64c8d5b00ba0f6c1838ccd077206941ae83a901ca11342178425018e032436980611ce207a40f08a7b1c660df472485a717f6052c5e1849b10b60abc084808f08162bdc0c781cf094624f47288b4d15660ef45f387f70aaa146c769897b1d5a11b463b8116831f31746248a4d199a0ee40d28de303a904265f28199035a06ac1a240e581ca0d8433083a9086e10bc4bb8251002e04240278a7b113604b20c4cdf70fa2378c4c2412d829604b2072c0e502122afc0a4c19314720fcc0f0858f04d9039600b81091bee31241908d1b0162317452680d10e4e1a9c14e80e51ab607a46f182ab0a42017401f8c1503120b941b08437025e03240f085570ade37dc6f18985075239c47248e350a52167400c84a50fa22d3472883bd15662f9c0a482488313078455f414983120f7c41f41098752005c027814b02920b9421b836112ee2fb40028bc310b6042453d88d88293059c0a4418b8a96097400d41679c662afc00b81e9051a013c0a585231ce231241908d1b07b602c462e8a4d01a21c9c4bf8ccd077201941bf82a31bee39242d38a9f147629d46ad84911786133c1bb866101920dbc69782af0b3a073c251893d169a0ef43fb816710b6005c027849103c2295c1a0870314be06640008ca500b60b2408e811b0636058a0b3cce1011e0d4c7288ab317ce15141e687551bc60f5a0b1c22d128a105c2db83fe829305246978017009e052c1d48a7b02220d8421b866104f20014128812d86ee04245ec4111802e07a4027814b0a4639c468d897f189233341dc83210162317452680d10e4e01941bf8df71bc630541ed82a31c92169c55f8e33081a009c52b81e11ab62f0c26789e506de0e141578111130a04b40e7856b127a33840478b4d06a60f5c1de8e510eaa1fdc07985768293005c0278491115a00144bb82e5081a2afa097ce490ade01441be818082272a7c53c83ef1646300c5818a19099a12544c68ad881e738cc1b840e181c2155414b80970839033621981e2813f39445598236810b04fc21c40758baa2202023cabf010a2e0c55f8a6702ea189c41a8705034e235434380750b921adc0448897008e1e54553408582ea2afc31388350e0a069c46a86870b621adc0448949154d00ae1d482f0802f00ac00b837480eb2afc53380848057005c01589531575) (q (ReplayFast.packedGroup 6 0x1b340638ad107c21d2a02dcc03083214a201dcabf002e006418e804f0646018402683c9029612441008d2f0f020e2c75e81670221006600c806d018a2ed200cc06d0032016c05183c907e62f0401d80830315028e056806c80b7312419080171a3602c45268c5d01a21c9c0368e71003239242b780ad00f2356c5e082e50792017401f808300b638d467085210b5a01f42ce8353127a0c2c72883bd156600ec03680ad072610dc18b81f90145027e0fc809e815b005c5e0804e80db2afc00c806d009a0f22051c36d03e6017c75e409f86da07cc05e8ebc80db01b400c40838032005c027804d079101e644d83c8807701e45e0803a80fb2e5468d8c1f092e0c5203cc079157d01ee55d8b530e4a03ba03cc01900da01341e4406d95760d645dc870310ae17bc61486cf051a073201dc03b00da10dc1ce812306c101b601d8abf00c32a7c206403b996600ec21b839d06c209e4330825114f6005c027812c8077005c02780190792013455f403590c6020a012c50d08f60eea00cc01908a200941728abe804b03143a68cb3018a005c5908a9102be31fc13782ad009d006601a8abf1782006401280ad17ba00d455d8491157e10dc31d8393085e2a140c587010f4a1f6c42d828d02962afc21b83e30caa130201ac0190c762a1426d888f12e2128408f402d821a2bec1364025803203a40308abe803300d400c8bc1009a2afa00cce7118920c8400b8d1b0162317452680d10e4e00d401d889b1ab6017472480251d7a013c01f804d157e38d42b782e5086e16b418b805b19c214842ce84a5169a0ef4016804d002e38d4027889b1ab6346c1a98019183e0c54697813118120622016ce51156607cc322802d00f5017e238833e803337dc00c829a80b713b41b9403b804a3af401a85710752045c55f81e9086e2c4418b81f910c500d66248321002e346c0588c5d149a034439383db199a01941dc805f12fe0dfc1e1803500762f0455f84b71ab606941ae8e3302960a341be8e711c92009475e806d00f23ab409385ad044601f42488bc1157e078452b804502960a34226870310ae0d042f780010fea0e9c164805b0cc210bc25a8245021232940cf811d0636058c52f407d811e102c57b893d169a07cc5598e511bc60752036cc490642005c68d80b118ba2934068872707b6333403283b900be25fc1bf83c3006a00ec5e08abf096e356c0d2835d03c2295c719814b051a11340128ebd060239c453d8e490b9a17746f1842f03d61e942318435087a0a0c2db84a305420abc0848a03039e023c27e8419127a063c5a68e51077a2acc11b811b08e2255c25f818300da101c18c405f80762f0455f81e1035900ee6248321002e346c1ed80b118ba29340688727199a01941dc804f12fe0dfc1518df71ce200d472480251d7a00ec08084b7153e085c1258a5b157e38d416c8de300be15bc21b8ead182a060403e822315ee2614252809e8077312419080171a360f6c0588c5d149a03443938ccd00ca0ee4027897f06fe0a8c6fb8e71006a39240128ebd1ab612440d2884b004215bc1c982e5025e00ec0128ebd006a00841c9843704f2005c68d8c49149a3174666806507720c8405880d10e4e013c4bf837f1bee356c0d2884b07b60a8c097856f092234bc0a5828d1ce239240d1807917da07e475682230146078421b8017009e29ec3818857068206dc00082db17fa0b2402d888504c217e4270821b1289028e6708443003632a42528b4d03e62acc72883ed1bc60f5a01dce3505b2167475684a504462d34051843704f2005c027870310ae17bc2c389ed0c7a1b3401d824517da248465281f904d2047416d85d704c21602051c44306a6394455981f2813f1f445a6809e80771ccc2db8a868043005c68d8c49199a0ee462e8a4d009e124469781771ab606940a5828d06420f6c05880d10e4e01944bf837f054637dc7388e49157e38cc2ce84a3004201e47568127127a2d3411181f3156639441a98c1f0032037c3e840219c92312419080171a360f6c0588c5d149a034439380650772013c4bf837f054638cc2ce84a3157e078452b8df714f6169c5c485dd11da378c3d28829116216dc39d8a0319c2110c20c835307ae31ec7288b410eaa03cc5a6803a8033008400c825e80f30a3419e8645073100ee1e683bd01c100d600b80350cbe19840f4828d09d6157c027403594f60ea400b8035004e28f451c8abf0f9a0d8421b8bc1085e14a40278977000600140964035804a3af401a83a9002e0aac31a81e10f4e2afc03c8557086e2f0426282f30076013a01ac0a317822afc52b803517f5028e53d83a9004a3af400b804f006a296c52b8abf06c210dc217852912ee000c002812c806b0e2c29183a90ae232645e181e9051a11b40a582a1055e13ac051854909ca153417486130252141c27a81c1049e1c8461a834315ad0096012803501d604cc1f9818b17822afa0c5cabf0c7604344478971099a0e4c1978437080a2e4c55a860d04da0a4c2708079178904ce026803481d700d444d8025019a00d40268abe806b009401a8bdd15760c5c04e84370c762a1426d888f12e212841c9842f084e047c21b844f08920f8c32a803b15ba04cc29440ad8c76213432f8175015a040454f87a30d1a23d44798a4b034203ac4dd41338ab606f208fc8e90c662502074c0cd000e) (ReplayFast.packedGroup 6 0x59426883c909de0a345ec88d90566188c358885b04e22b1c0cf82e10be217ac54781b1152a24044fb831b1755014e52b866100060c9c53d81650b8e1774476890509c20a342f580a110b606dc27989a10f9e13c446d89bc80632afc624803919c2002c10280250082135c6ad805d05463ab4738805100060c9c7198d5b149a31742d38abb02ca338400b8e491892333426883c9011e13bc4bf8c7b078216b42ce8353044624f47288b4d1566099c12981df0746025c17e8ed312f63af446d847f0a822efc4d88031032a0e1a028c1e1034d01361538425053e0bfc63a404380062a3c193832c8083000c02081250072124455d4041802e2afc25b803909222aea01cc0030072315c330832705ca25dc0e484ef14f6215c3818071036e270446d888b074100e601c8abf0086005c020848d157e064c07d4043809e000c0b283270092010c00180ff032601340218193000605940ee84290d5a041c3c080c310e2229c596404d8b0e1c7c253404985ba000a021c003064e05942738ac109d206740cc8bef002a031c2fa4041800617bc01c8abf02b213a41a788570e0627dc1224039957e00e40c981e107e6052201fc003064e06cc1968a90807317bc55f801714ae000c01c8abf002e121407d834f03c208fc09b865d0e7622a40f883668073013c0f088570e0600fc4fa89eb13ee09141c38ca500720474550877308b500fe0f08a7b051a000c0ac85ef14ae2c8405085dd11da06643d284e10c1a0b241c385b700720b3201dc3530fa20f1460f40359da60bf404b401b80060c9c18b8c570192000c17386dd0e9d0066320829f04e5005e00b8a9f0006006c015843516b60ea40f480c7019216d423b80190a2a059426582c708dd006600d80171576000c5ad802b17822afc00c8327075228e451d8a27145e110422686d313ea2a6454989f716020c4c22f8589006a05ec5798202806b2aec5a986410a5617241c4807b0bb632042f1877504b608cc48680528033031c00180c90b6a006417c834b00fd006e00b8a9f0076000c0858017147228ec00d819307e609b40eb8035157d00ee00d83588017002c012c20506b5006e00d8017153e000c0a7857301ba317c2488c0b17860a341cb8a2f021628ec330885b032e06344fb89f506ee039c3b88539023a09cc31a826309fd006e00b8abb0006215c2f789f705d5005e00b8003081a049455f40178752000c00b8165003614540158b5b058e10d421e80c7019216d4265802106920d340f484cf01220d5a00dc003002e0c9c00d8c57062e0b9406484490b6a009201ac003064e0b94224831718ae03242da80258042000c0b2829103d22c4426784108037006c55f80030216295c013819305890086001832709c60b2a00dc017000632cc00d8c5700060c9c1d4843704f219841288a7b0259006e0018327002e2afc27781650ae60ea460584d103d2148c62f8b9719821244330849b072e216c15781190a06065c53d82ff0c26102456e829f18ea159404c83f8802f0d640018017178200ac5ad8abf018e03242da82f900fe0d2c00c40178006042c02780170371006600182f902b213bc66081e9051a0e1c0c28095021e15342b286ba802f000c0ac828b03ea0ea4193866f051a148c62f82a90a4e0be42a6821901ea184a001c0190656005c18e804f0006006c01081131316031412c402180320c7400b804f0d3e006e00c831d0006223c00b84db150a013c195863b0b2a25c42f2801b0226047c0c5898b0e021e94248814b051a2dbc2e9401b80320c74001810d0656006c0ba8171153e2c8c20a401b80362afc06680028037006418e832b000616542f289710c76223c26d8a85023d000e00c831d002e013c1958003003632cc001401b82be2dc41e4801700320c74027815f0656006c55f8a0302a2106401a84610081006e53d84b70bba07ac0628258800700842b7800318920c8400b8d1b0162293462e80d10e4e392400c831d009e37dc1948e710656006c03c83c91ab6265c026805d007e33842908e3500fa212c028859d06a612941858e51077a2acc1b681f31d7a01cc02f401b8042005c0018019063a006c106832b0c7e056c7388d5b132e14840728ebd0032005c4c5831d009e133c1c9832306520a3404e8bbf0506108c3c082af021e13dc25484ad0956127c1fc81a908c213d40e3401b8032005c0108003063a013c0a5803518920c8400b8d1b07b602c45268c5d01a21c9c00c831d199a01941dc804f12fe0dfc1518021072615bc0018e491bee0c8c59883291ce2356c2488341004a34bc670808f1096014400d8ca9094a378c5a683d7077a0fb4650809e806b0e4c00c831d002e013c598832b096e010c02d40218006392400b8019063a013c55f84b7009a0f2402480211d79000e01d856f002e155c1d4801906460ca46498c490642346c0588a4d18ba03443938e49063a013c5988e710656169c00180790792356c08b899700ba00fc71a806d19c214842d6803504d201f42ce8ebd00ce0d4c2528ead06163944111853a800729ec01d80170aae0ea400c831d009e2cc40418117041a14a4001812c8107005c2ab83a900320c740278b310656052c041806100b5020e0e8801700320c74027814b14f60ea4191832919262f0c100812d055e19842118add0d6617940718191038a150c29e406d8026))) (q (q (ReplayFast.packedGroup 6 0x1e0038abf004e32cc005863b14f2000c0b281e9111e25c44a18021083626cc22a82508043136c0054007801610dc1ce81e900060c9c0fc842f0b6a0fac58840058752000c0108005000e11f428582f8800f0064005803f0042001409081050206002c2c28047000e2f0a023c021000a040c08281210b0a011c546403f9576013c45f8c40804332cc023803f157e000c00c81e90016008400184e3008e0cac28088fb00aa121c3c08b5b00050086027888f12e2008423e84870912043457d8781150a05845c0865b116d0016002805d0006011c55d81e9098e018202ec0050032013c02f80470016000c0f4832b000e0174141885b00c32aec4fc85ef05d501761448b4512ba112a002c05f008e07a4005832b12e201840028699084e033c21e805c80c3017c00181e9008e133c4ae832b085e112430985c5168a154202fc047007e2afc0f4828d08ee000c0f4848709121e04030827c808f0564001403f80060064005832b073a29e421b804702d205ac0b28abb009e0f6401f8661018e1e0421785b505f621bc4bb8891043e26fc44b880d10ad00fe0018019008e05940278437007d011e5e080030032013c005897100be32cc033800b0006019419d810b0e021834023817f07f9019e44b85e506f2001c33082951981019613b800280bf09dc1e3405d8b0a136202dca7b048501560b4800f0026104a029c08b044d012605d8049166a1a6a024c0bb057d00b6045802c806302ec21f8354805b023410e402583ca024a00ec84d0961006e55f843b02f900660168abf004a00743308003064e30fc0168abf003a198400c800b0006197c32e89710062059400d854109a6216c4d98a850c7602ac3ee87010df60ae2016c01d0cc2315c001401d803a00b40018327062e10dc00581e90aae0de41ce80c9085e16d41f58548803b002c00e80030062273c4b8804914ce223c53c88e9128e061c029801d0921014e0b78512805b002c0248b4f0f3600643ce802c8093002c00c80550016000c55f8327062e10dc0f4855706f20e74064842f0b6a0fac2a4401d80161cc455f801d0f32002c001849d06d5007601880030ae6007455f8a670c4e20d4005888f15f62a141678c5105860bfc053814d0e3218944c382090b51011e0058971009100760058003000e0de200cc00b003a0064023828d196a08bc0184047803a000c00c8abb18be0f9a00cc0470cbe20d400c826a808f000c00e800b15762f041f384730cbe011c220802a8033007400184ef00a6197c00c803080a7317c22b80308033016c55f883500a618840ae813f028a000c277801d063e05cc1f381af090e122405f8a67009200642cb8977076e10ba02dc01d089a32ea029c01d0006016c029803080b700c462f83e680a720d400e8bc100a6050c0a0800313ea27ac55f84ef063e002c2b08a6701f2197c3cb8075028e312a029c00313d62f0455f801d063e0224239890700610146005865f02f10136316800a8093002c0a28084803b2f0400e4045814a2aec0228737014a2ee2022c0a5157610fc05d84dd06520c8c022873d15c501160528bb880870cac21f84dc808322a445389f504c900fe199825480771f440b6803a807b39242b78ca080632aec0058cb50062002c5ee8aba80730a340ac82870cdd00d649b8c6080632f1c001402580161e4c2c8401d80162afc59f401b801629e455f810d0a49006655f800b0b9228dc20d851c802f0a340ac8af4801700640058017178212dc55f401980162f04001800b003a059455f801b063e012400c8050803b2afc001801b001605ec1d7401b80362f04005401b802e006c01f8abe8037006c0058017003a2f0455f401d807a000c18f8a57154a1f7a00dc00b17822afc0288003002e006c7388e331ab6002c6248321149a317406880fd0762169c756831f06fa392466684d1079225fc022813518f601741e1801d00060c7c2268a7b10ae10c423f833718ee137a00ecce1011e0f04205835d03022bdc111893d169a099c00e8ebd1846077c1d1809705fa3b4c4bd8ab31ca2378c0ea401d800613bc0b2847f11b62efa00dc00b003607840d6401b97822afa005c00b003604ac3d18039157629ec426865f00060c9c07f804c8037002c001803915760594193801d05ce158c18b8291072610dc1728c5700361a840fc844908020f745f78b5d05be0794267401d80722aec001800b064e059455f804900a20066001832709ce05942748ac111122efc0cb80c717dd002e00b8a7b0006002c00c87a30086049455f4019801600e455d89cf0005002e00580170006049425b8abe801700e455d801714f6000c193803118ae19841c9843704f2094400c842d00a6016c7388ead0ade39246248ce100160814012804109ae356c02e82a31c6a16b411185a71d7a1fdc62e83cb1a5e293429882ff0326265400e8c071a3616740bb84a5183e2d341a98c231ca2077c55983a312f600d202dc00309a20f2413882b317b1014e001832705ca11242278393086e07e462b829102ca0c9428888db12b602dc27184f1099e171406a855b0ad21a841e882e9040e084200cc0030062315c3308327072610dc13c8251002e29ec01c8abb14ae014c00c800302aa144200cc05b00322d4c4b3891312ca0fec576405b8006315c3308327072610dc13c82510072010400b8a7b1576) (ReplayFast.packedGroup 5 0x15c1ea4001957e011401c81150046007c002803f00060a6455f8077006e29ec0008007000600dc55f8077088a0a6400080af01a6045401f8adb041a0024000872501ba2aea004ca01004e0fdc2a083bf1316036c0604007959a063427e8053005a217c0f58a5b1576290c02683f700260eb40f28230800300fc08a8003053200dc0248009037606340018abf00ee11140038019000608340008ae28033006405d86688033013c001813905620d1c1f4802713163092004c0391a36317411280b1172a2afc01f80431a5e00240248df7022a000c14c8de3005e38d455d8cdf08f2245c1ca83b309662b6c60a804d1ab6301c738859d130a00642bd8bdd1d5a088c2528b4d04ce00942aa8253007a0d64233803a809f18341a88c2a809b1cdc2cc4049957e003c006800314e60e4c612403f82a6055c01f8c2900062afc1f486d1184900fe0a58abb00062afc03b8445006e2a7c05d804702ae054c55c83e9064629cc4c5891100d62ddc31e80d910b614ca01acabf05c2239407b401794f2005c37d84c8802f0014001839b169e07ac00b82e30cc200fa00ac13b027a0202009c0130029009601a800503f900866188024803300640104047851e2ce2022c0490005010e00c85ba807f18ec53d888f12e2094408f4035806a0e8a00cc045003100e60228018806b001404b402b91d2002c4768035005601bc0dc402b805600d41d688e9001600e405d8c2500620c8c1b44039953e23a400588ed11de2aec16480bb075a16e201ac02b11d2002c05d88ef11da0eb401a8a9f05a216e201ac8e9001600c4585402b91d20eb45b3800a804f2a7c5d34025978a02a41054021851e2afc10780770049005600680150165006e00c804e800f0a3c02c4005800a001c0138a9f14ae1e8c53d8a48800b001405d81e9142e2aec478846910b60a3c6598a65076a10fc5d985ef0086006c279838f0c7a2fb40f78a72803725dc34c4007800a2afc21d804500ee02ec0f48557073a0f4c00d87ad125a10ac04d83e107be1b3458880870461001665980030016001455d8007157e00640278309004207a453c803904f6216c626804d00a2316c3308c0a8043087c3308378800f0064002804f157607a40058003196629e40108661005600e413d885b000e00d2015c019196600140278021157619840138a570016188c4a5821f06121c340154021803200140278b5b0005001e55d827b18990016002800b000e008447980f915b22afc17484370749008600380c705560054009800b14f2000c0b281e90c76058401f8007018e07a4659800302ca0584010403f89c209b438089290fb5008600585eb135d)) (q (ReplayFast.packedGroup 4 0xc05d828f00150006004802b0001002e0188a748013000c05d83ad06f500160028a3e800700440058017157e10dc1c98003064e0c94217837b17820f8c5cd85bf0f02006c5c981ed016e0ba426d801509e2003c00440118016005c55f8393002200140058017157e10dc0018327085e0dec1f186550f020ac42db88f5008100460058017157e000c193801107c60b92008c00b0a12005c55f843707262e4c32a82e904523144007c9c70b92002c00b8abf086e25c41c9800300960dec065878104a22b1c15888970bd60ff2006c0030002001425b80bb001a0a3c381800711e20a0442d852c801b00c4001400989320b52003cb0b0005000655f839300062afc03b8445006e011c0048003000200fc55f8077088a00dc0f381e5131600d413c800701e203b42f88bed158d001e39182db000e2b82004ca7b0072000c000803f05322afc03b8445004e0024006800f0022006453988c7033600d4014827100d231fc3e6400980060a6455f8077088a00dc004801f001200fc0018039000a009c14c8abf00ee111401b80b50cae18f4031801d157e000c05a86570c7a00dc222829900ee00fc42d80d70962004a00ec28500b6296c01080330039007e05a80d28033000c14c80370172034a004c003053200fc002802703a6016c05d827c800f) (ReplayFast.packedGroup 1 0x600040068aba8003001c0008a7b00120012003c7a303d6000c003800d1575000e5cf8002800300040158abe8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x848a40400900000800000a000000004000000088020000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x848a40400900000800000a000000004000000088020000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x848a40400900000800000a000000004000000088020000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 77, 87, 91, 122, 157, 159, 183, 204, 207, 218, 226, 229, 231, 235, 238, 243] 0x848a40400900000800000a000000004000000088020000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
