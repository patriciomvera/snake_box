import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642b819) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44688b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca354628c3)) (.fork (leaf 0xd219c31847) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x10a177) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d81f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xf61b435863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1161f7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb255d2b8)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17e2f45d83b)) (.fork (leaf 0xb614c2581b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x16224447889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1b635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xea1541a815)) (.fork (leaf 0x1422744c821) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x13683c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1dc39857) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622a453889) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de37c678c7)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023f460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c638a7)) (.fork (leaf 0x19226444809) (leaf 0x125643274))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba56d236)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc54839)) (.fork (leaf 0x1b61742d84b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1101e9)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c234466891)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xae12423843) (leaf 0x19222424809)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee19c31827) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3583b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b45288d) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c63857)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10f1a5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d61ec35863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f47a8dd)) (.fork (leaf 0x14227c4d897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xb6565234)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21742d81d) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12e25449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa212422809) (leaf 0xf616c1d81b)) (.fork (leaf 0x15629c51883) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xf21a433849) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023846f8d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x13783e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a631461883)) (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee1cc33863)) (.fork (leaf 0x1d22e454889) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c4784f)) (.fork (leaf 0xde1ac3382f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x6704e)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbf57723a)) (leaf 0x1ee2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf21642a819) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1c234467891)) (.fork (leaf 0x1021c436831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x103145) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f89d) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762744d88b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622b45588d) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45a89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0x123896))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x20220430841) (leaf 0x11f637270))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xb4561234)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1a224446889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822c456831) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619c31843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xee1cc2b837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722a452889) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21bc3382f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x87)) (.fork (leaf 0x1be2fc4f897) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1822e45a8a9)) (.fork (leaf 0xbe16c2581b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10d18f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233448851)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde13c1780f)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3983b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf21dc39857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x13224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xb8569236)) (leaf 0x17a2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc21742a81d) (leaf 0x122894))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15a29416825)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1b435863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x105163) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023f44087d)) (.fork (leaf 0x1762b45588b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15a2444688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a819) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0x1021c436869) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e891) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1a433863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108139) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1762744d893) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e434859) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b4558a5) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2744a893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21d439855) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x2022043f861) (leaf 0x11e635270))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xb355f2bc)) (leaf 0x1762dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b61ec2d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14224446889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1151c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744d895) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e22c4568a9) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619c31843) (leaf 0x12581a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c4748b1)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xee1cc33857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a453889) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21bc3582f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x85)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c53867)) (.fork (leaf 0x3103205409812022443084) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 100] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b61742d81b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e234466891)) (.fork (leaf 0xf61d439863) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2c45688d) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d42a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a473867)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x11b806)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a625449883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14227c1081f)) (.fork (leaf 0x1662ac51883) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a433849) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023846e8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d89d)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023c440871)) (.fork (leaf 0x1762b4558a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x79072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822e45b839)) (.fork (leaf 0xbe1742d81b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239454869)) (.fork (leaf 0x13e2444788b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x109145) (leaf 0x1322240c809)) (.fork (leaf 0x1822844f899) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca35462845)) (.fork (leaf 0xde19c31847) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xe615429843) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2d45689d)) (.fork (leaf 0xbe16c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c63857)) (.fork (leaf 0xea1cc2a835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ca2b452825) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xb5563234)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1a228448889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe21a433829) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2844e895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x116a2b)) (.fork (leaf 0x10617b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1ea3946a8c5)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31843) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc214427849) (leaf 0x20238440861)) (.fork (leaf 0x1722c454889) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc35867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15623445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x11d80a)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x120890))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x12223c46889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xba1540e815)) (.fork (leaf 0x1822844e899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842e821) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc2b837) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b43582d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x17e2844f81f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19224444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xb956b236)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3946686d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da374688cd)) (.fork (leaf 0xde1b43584b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1111f7)) (.fork (leaf 0x17a2744681d) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb155b2b4)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x10a163) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62b45588b) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x640a813024043084)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a2744688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11e88c)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21642a849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744888d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c66891)) (.fork (leaf 0x108a0f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4e899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c31827) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x104139) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1d62ec5582b) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc217c2b84f) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb2d5e2ba)) (leaf 0x1762dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b616c2984b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1a224447889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b635469853)) (.fork (leaf 0xf61dc39833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844e891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0x398370680ce18823026) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744d895) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac33863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722a453889) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1be33c6384f)) (.fork (leaf 0x10a16d) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5)) (.fork (leaf 0x1be27c4d897) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de39c63867)) (.fork (leaf 0x1922a444809) (leaf 0x125643484))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbbd702de)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13e23c4580f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c234466851)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12f82e))) (.fork (.fork (leaf 0xce12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822844f891) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1131a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xb6d66234)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d855) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1422741081d)) (.fork (leaf 0x16629c51883) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744681d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x1378be))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ba36c6a8d3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631c61883)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc611421803) (leaf 0x73066)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15626c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbfd782ee)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822e45b899)) (.fork (leaf 0xf617c2e85b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44680d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434851) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x107145) (leaf 0x12222408809)) (.fork (leaf 0x14227c4e821) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca33462845)) (.fork (leaf 0xee1bc33863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b62744d88b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1be35c4f897)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744c895) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c69857)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc35863) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xb4d62234)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b616c2581b) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16228448889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433849) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2744d81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1da394668c5)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x202304588a1)) (.fork (leaf 0xe619c31823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1ee1dc39857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d22a452889) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc2782f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10210418821) (leaf 0x5602c)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13623445883) (leaf 0x13b846))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1822e45a899)) (.fork (leaf 0x1b617c2d84b) (leaf 0x120810))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x11018f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1c22844f821) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842e851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ef)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21dc33857) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc778df)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xb8d6a236)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea35469895)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba344668c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0x107163) (leaf 0x12681c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e634c59873)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde19c2782f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1722dc5a839)) (.fork (leaf 0xf21642a849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021c436851) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x102145) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f89d) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca354648c5)) (.fork (leaf 0xee1a433827) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62744d893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2c4568ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d857) (leaf 0x123816))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21d439835) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x20220438861) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11a804)) (leaf 0x1e62ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b616c2981b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16224446889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee15c1b817)) (.fork (leaf 0x14227448821) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2744d895) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1a2334648c5)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31823) (leaf 0x12589a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1622a452889) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21bc3384f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x10e189) (leaf 0x126645274))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbcd722e2)) (leaf 0x1ee2e45b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 3 1 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf617c2d853) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e234466851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c48821) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1121ef)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x17e2844f88f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a473867)) (.fork (leaf 0x10ea1b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xb7d68236)) (leaf 0x1141b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0x122814))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7a0d416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a433829) (leaf 0x129822))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17a2844e81d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021fc3d877) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be36c6b8d3)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x19a324628c3)) (.fork (leaf 0x103163) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1d62b4558a3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xc0d7a2f2)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1b617c2e85b) (leaf 0xc658523e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19e27c4888f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a233464851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x15222414809)) (.fork (leaf 0x1c22844f899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b62744d81b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfe17c2b84f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ea1d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de344678c7)) (.fork (leaf 0xf61ac3184b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xb5d64234)) (leaf 0x1e62dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21742d855) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a22c448889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15629451883) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021f43d875) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x1de39c678c7)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xe61ac31823) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc33857) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1d22c454889) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac3384f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x5b036)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13623c45883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11d88a)) (leaf 0x1ee2fc5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b617c2d81b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x14224447889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844e899) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ce33c63847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba36c6985b)) (.fork (leaf 0xfe1dc39867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xee19c2b847)) (.fork (leaf 0x15229c52889) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2844f81f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15226444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb9d6c236)) (leaf 0x1ea2d459835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2d857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x112a23)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1021fc3b83f) (leaf 0x138840))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb1d5c2b6)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19a31461845)) (.fork (leaf 0xee1a433863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x108177) (leaf 0x110619430))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xafc67342dd85ba33821acc2dd19bd0d5e16e8cdc86ab0b7466d435385ba336216fc2df19850d4616f8cc086970b7c65f434985be32f219dc2df19750ce60058cb2866f0b9c630433585ce317a199c2e718b90cc61738c5a865f05ac61f42e185c230ba196c2e118590b8e1718c2085d30b8c60f42d398220ba41698c0286570ba45ff432995d22282193cae50e9d0c16571830481432b9c05043258d3220ca191c39704c10c7657884ef06130c841af4307910a27ec4e3407b80f6098217ecdeb1bda0bee1918af085f337340008dce85ef1ffc4008803100a099c17ac911122a2c02179c1c515d90bc6576805915e10bbe575879f16fa1e72176cc37012230e2172c66315dd0b7e65b826d19710b7666a8cd702bf2bb40af8aef0eba2bca16accc51672331a168ccf119e60b060ca8aec857f338c1408ce482db32946518b3318f5041e0838c8e8017002c64f8c8f0576002c16b82e7193e05b46288c6118e6002c173816b193e05b46508c87191231ec6378c5f05da313a15dcc65165e319a0b6cc8f188e2c94624400b85de05b41738c6305ae31541728c4505c230d416082bf05a20b5416e82bb00163e9c7d28bc48017002c5e942bb85762f8216ec2dd17d50b5616a8bf885a30b4460442bf857e3062160c2df184d05b617382d702d60b841718c7718f2319c6308c5118a631246208c2f18420bc416982c11802300c5fe8bf102da2fba178cc110dc23032177c2e705ae05ac6458c8d18f60bac6398c6118a60bb661f8c37163e30e2175cc7b18ca2cac63342e985d22fb41348bee85d30b045f842e798ae09bc62c42d782d60b94621416b85ce0ba416b82d30582304c60a8c0d1802300c5fe8bf102d62fba174c2e318450b9e1708c3085cb0b9417182df18490b961708c3285c7306c0018c1c85c330a41358c2a85bf0afc16b8c16857f0b4415f8c0685a30b541688bf685ab0b7416a8be885bb0b7416f8fa51f462f0a16fc00b17a10b7615d8bde85af0afc1698c04857f0b4415f8bf485a30b541688be685ab0b5416b8fa31f422f0216bc00b179d0b5615d8bdc85a70afc1608bf2857f0b4415f8be485a30b441698fa11f3e2efa169c00b17990b4615d8bda85830afc5f182c105a23e747cd8bba85a3002c5e442c185762f5a15fc2bf05823e7c7ce8bbc8583002c5e542bf97b20aee5738bd480172b8c5e3400980122dec005429580122de4005428780122ddc005428580122dd4005428380122db4005400780122d640054005800a2c440034281800a2c3c003426f800a2c340034003800a2c2c003400180022c24001426d80022c1c001426b80022c14001426980022c0c001426795d22b9457e426595ce2b8c57d426395ca2ba457c426195c62b9c57b425f95b6002a12ecad70015096e568800a84b32b1c00542579586002a12aca630015094e530800a84a3297c005424f94ba002a126c9b30015092e4d8800a849326bc0054247916a001a122c8b1000d090e4578006848322b4003423f9156001a11ec8a9000d08ee4398002845721c4001422990d2002a113c771000d08963b7800684431db4003421f8ed6001a10ec769000d086e3b38006842f1d9400342118ec6001a105c761000d08263af8006840f1cd400142058e66000a101c73100050806397800283e71cb400141f18ce6001a0f7c671000d07b6337800683a319b400341bf8cd2001a0ddc667000d06de3328006836b18e400141a78c5e001a0d2c62d000d068e3158006833f18a4003419b8c4e001a0ccc625000d065e31180068313188400341858c3e001a0bbc61d000d05d62f9800282e717c400141718bde000a0b7c5ed000505b62f5800282d717a40014169800e178c0024167800e17840024165800e177c0024163800e17740024161800e176c002415d800e1764002415b8006175400041598006174c00041558006174400041538006173c000414f8006173400041498006172c00041478012172400541458012171400541378b7e002209ac5bd001104ce2dc8008826316dc004412f8b0a0022096c583001104a62868008824f142c00441238a0e0022090c5050011047e22f8008823b116c004411788b20022089c33b0009042619c800481ff0cdc00240fd866a001207cc3330009037e1988004819f0cac00240c986520012062c2fd0001030e17d8000817f0bdc00040bd85e6000205dc2f1000102e61778000816f0b9c00440b585ca0022059c177000902c60ba8004815f05cc00240ad82e20012054c16f0009028e0b68004813f05ac002409d82d2001204dc1670009025e0b2800480fb04dc000407b826a000203cc133000101de098800080eb04bc0004073817e0012037c0bd000901b605c800480d702dc002406981660012033c0b100090196056800480c701f4000406180f2000202fc0770001017603a800080ab01cc000404f80de0012024c06d000901060358004807b01a4002403980c6001201bc061000900d602f800480670174002403180720002017c037000100b60198000805700c40004029805a0002013c02b000100960028029000d008e0028027000d00860028025000d007e0028023000d00760028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x17ae3fb8aee8bd31fe457745e78fea2bba2f2c00110e9178e1428a668bc327cc57945df93da2bca143c287159917764f48af28bb727c457945b5852a16d22ecc26f0cf1028617280a085ff000417f45d784da04e22eac2810ee5174e135807e807709a401d41cb83962bb219ec0050679127e24f8af2894f129c57944a5894a2bca251c4a315e505e61408178838f071c57641b383662baa2e8c1ad15d501c60018070835306a457545cf835e2baa0d8c1b115d51736136873686c30d8457845cb8f3a2baa2e4c79715d5171e3cf8aea8b8b1e6457545c1852a2b521b4c36915e10d7e1af8af08b73002456e434b84d618f2199c0090b850b8e51d8a931385011e023860b15d5032e1a580cb195a328c3858ca48577319434e8c66819716e41998c8f05760ccc64785b901960b8c6408c690662153c176832d05d215d41958bfb162a2ff215dcc7b18fe0aec17140cb98ca032c63341ab83562baa2dfc341068e0982288caab0f8e14422dec0090b3a170a2bac575181d0cce1998c968ad315a47b645bb8ad23daa2dcc33319310bb61768c3a8a9f153c62545b7944a28a41ee45b39e8e292c7a4438b84d60e2c2a345b19aee201c6bc45af9aee20346bc45ad92fa259a2d5c609119116a61a189668b2f36cc19a8db08b2b0b942c4c7f315dd161e000837f0a75161619084a6839b0734576458383160adc155457989ee060426d43658c02230a19cc7770efa098a19ac86715dd0cbe15e82a485d7062c15242e795d6050c16281aa85bf0d9457842dd8efe1e0413142d789f6143216ac2690be9050e0a1874d15d501f603e80c304c10afe577875910021fda0b5c3f107da2bfa083ce3d06f638fa005c2d50af20afc16e82e119a60b7c19a832f001605ac16b82e71966328c65a8c6505d6041c6338ca50d4630e2083cc3f18a6041c6338ca50da23122083cc61189e317c63a8c87020e326a197c32f18de0ce40b68c82866b0ce40b68335190e32740058cb48af30b4467e42d59a22343c2bc8cff05aa34022bcc2e1199e0d641b9835185a233ea170c3510af20ccc64e82e1066a32222bcccb10666325c6478caf194a2cd4651433385c2321464182eb05c70b4c63542e185a60cbc63842d3866615e42c182e105c615d4169458385da30f22bcc54f189915d65788aed181a016c60545739b7e001c6e045719bf200146fd456d9d8e108c764456b9e7e28f479e45699ed22a4c7b345679f120a547c543379f2200247c94335865e31d419b854f05ae3142197c3350ace0bb419745678a9e313a2b1c15103a607322aecaed03ae01341ce455587b60d8c53e454f988e0b94624454b99463294393872104cd151e043807e839325f42ff88c2838b2a04541893307b5026e57681c5013607222a0c97d118514fe4be8607118514f654887b5150114ee18c834105fd14e632587e28a6f19f42fe85f48a4726b445245218cf619f4131451f95de195437b81f10ff1145678d84af1e39144653e8bb515010c8e1c983228a1f2aa453e450d86421272285c79b15d5142637c81bb0a0f1c141334505951e2a0a27ccaeb030213b6575814103a606c2275c0cd01a20982274c46f08da0982273c4dd09be2bfa272caf108460da226cc90f1232099a0ddc6f903761bd226acaf3013a02cc25144cf9e3627fc78e44bd9456286225dc231163608d225cc2d9096305f41d144a1894e2cf425044ab94fa0e041db8a930a9a2a02242c9350d3e2592230c7a90f5a2c021e4caed15e2110427b83f906be0714067809b04c90d8e49a83c8807f24cc4b3402788c200fc575803d0056009c576848514622bc41b185011441123e3408970890b2bb4230803d0056009c22044838d0e120649a896688ff203c4048b0088c31184578447b86c62bc223ccd2d1a8511de3838709084111d632a87f887bb2a8c1ee447195da073c59e839c88c31a04230421d843a2baa230c423088a25f44b4445f8eea11763a0873688b73d441428f5288b31d0413144559d1a0fd474743d590820f52229ce611ce90a0e76a82831dad10fe7b9843e888f1ff4577444195e213dc1b1420b84163df221fc20b1ef510f64fc89f71601108e2298af088432a945508b00883b27bc57943eb92660faa20dc2a7169a0a8a20ccaa510c22b7210dcaeb0f36086c3cc440b88162baa110c9ef15e50876110821d0f2d08261048aea882f19ec31e440d8b4a0fda205c225043e1e5a1ffc88b06090fee57884f706c9090e576839d07f214045188a2083df07bc12143f995da13dc1ce420b9eee0a1c7bc42098412082c3cb43f792fa1a044d1896887d71f4c3e8826287b324c41ec43dd954e2c021edc7cd0f96098a052c6870d89006e00d80a487b324bc13141cf839e2bb21ebcaef0ffa2e943fa43d590aa0f4e0fc82a487a31b145c686c28487090c13343bd90820ef21e7c889151e270a1e6c4a316be12921e5caef0f8e2aac3f943c99266098a1e2caf106ce2d741b1436786ce2bc21e1c2870b110f0616c82ac877f2bac420877b07590ef64be868d0d890eb6575860714621e621d5c26d0e7e1ddc39b43a3855a2d54153439f87e60fbc132439d83922bb21cbc39d073609821cacf991f510be617c8dd887230be46eb438f85f237521c6c2f91ba50e1e17c8dd0857f0afc6774373857e33b21b6c2bf19d50d7615f8ce886b7) (ReplayFast.packedGroup 6 0x1cce17283de8e5b1ffc396473197022322095caef10021b0a092cca51946049409582648e5f1734131472d900a2c02395ce851d35020604085d28e530b640c982a281a7015c0694199833205dc37b45c78e86098a0cdc5c50336171a393c33914311c960af85888e47064c57647219e8e13f47a4471f832e069437b44b9857a12e238ec80304cd1c5616d8afe8e1f35546b5470d8f561722380ca3111891bc640185e88ddf180c46286d9034a2e14365450b9386087c4e541a78c0a23140d3850a8bf717ec16a46e5844e085c2f646e38dfe2e2c37c46e19112067e461819f11951b7e30187050d951b7651586d48db7181c51d88c2856b0ad416783a28db306940cf86c68daf1c0c32586c88dab19e4351467d8cfa2bba369c975130210f2368c5650aee29f2361c7590bd91afe5138a208d7717fc16a46b983761be40d286788d6f1de43ba82628d6b1e443ca89c28d67180416a46af827e1ab60ab85d68d5704fc0bd85d68d531a6441e87030c9625f436446a7837e07c437d46a58eea1062351c9cb139222143a48266848b272412289c28d3f25cc4bd843c8d2b21f42f2469190761a163bd88328cfb195440181e3888e2e642f441dd83ba078c1cf467993f627f41334677952229fa339c5190ce519d62a68673952629fa0bfc77b145a288a069c04301a605fc01d431f863e0bfa338c85d15dd19be0e981d7073d19b6235846904c106a60d48b3f035519ae0e981d704c912862508af28c672a3c53f4625827e08ba311c4551d35188678f854e8c3f3bd4788461d9dea3c2a1c6cee71d7a0e3230dce931d4d18667348e828c2f39a473e46159c863962308ce171c5915ce70b8e328ae315cc2b8460f9afa3642305cd7d1b2d159e2b38d668bfb35446b345f79aa235b21adc35b1a850b461688d1e8beb341468f459785a234622b6cd051a310e1e1c38f210c4a3c221c3c3870c4a3c321c3c56d070e188c774456d8ada3bda1c3c355071a188475f435586aa187c754435586aa187474a435586aa186c73f435586aa18647354355865a185c72d432d865a1854722432d85fa165c71742fd85fa0cb41aa83871bc50bf617e8e18865b15f419686111b5115f62b5860f1b2515ae2b4860b1afd15a62b385fd1ad1159e2b385f71aa5159e1ad85f51a890d6e1a9835b1a5d0d4e16883531a350b4619d82d11a0d117e13687d108bd140e52c875288af2b3c508430d88ae0c32055c45701550c2e281830a814f15f405342d385a618ca176c2d319260bb42b58caa86770b4c19d85671929116e22d85688c5f116c317462b8c5618ba334cf171e59199e78c8f2a8ccb3c5c79546639dde3c0a32fceef1e01197675983908cb33a2475046579d163a7a329ce891d3d19367308e768c9338e472746439c76394231fc36d1c450be66ce82f88c7b367c17c463b9ae6362231ccd751b1518de6a58d5c8017002c69d4635801634e2319cc9306750b4e31982d318d918ce6348c80866f3e0419b43739efe0cda1accf811f090d467bf8f848197032c691432b81963482005c0cb00163492170c32b1a11032e319835106e60d6406582e119a118ce1958d0c8c630cac68543379f060cda105cf75041515a67b285688c5f3d8c2b445bb9ec216ea316cf5f0b75116e79d845a8c573ce422d45759e6e15d2314cf350ae9153e799854e8c4f3cc42a746259de615b63118ee487233b141c8438f9d860e3a141cec1050615b4767428385063b72311c6210c463aec2b68eca8c470a0c76c46219d4a187e748861d9cf6186e73386199cae185e72086159c56165e17e8e1486db37a41b6435d9bce0d721abcde506ad15c66f0835485fb0e1c2cb85711bbe0bf46f745718ae237f22cbce071c110be66d782f8869336b41a443319b560cc22b9cda706590e1e30883870ae636942cb8db48ae715cc6e146119b1e183e6bd860b9aca17f66a785f79a8217d6695835b9a2e0d4e1688d02867732a417642d18ad60b441ad83531992329c19d42d185a233d22b5cc910acf31a463e42e997fa0ba21cacbfb05d10cde1ca83370ace3e3a19bc3371f2d0e561ca856b0ace3e322b5c3371f29116e22d8f4f0ad63d1222dc45b1eb115d62ba8f4d0ad63d0a2bac45b1ead153e2a78f4b0ad63d022a7c45b1ea90e461c8856d1da50e461418ee0871f0e3c2b68ed0871f0a0c76f438d871a15b4766438d85063b6a1b6c36d071a0bf46fb438d8ae238121b6ce071c210d761ae836d05fa37d21b6c5711c050d767038e0e86af0d5c1ae82fd1be50d762b88e0086af381c706435586aa0d5c17e8df086af15c46ff43559c0e382a17cc2f906aa165c6de43558ae6372a1a4c3910692165c6dd43498ae63722198c38f0662165c6dc43318ae6371a196c38d065a165c6db432d8ae63712195c32b06da032c666835686570b4467c42ed85da0d741aa834919950bb61688cf685d30cc42a782ed065a0ba419585748be7062c19745c3852a2b5203fc26b010601fa29dcaf30aca161229bc0010a7511761348536883309b422e413984da06340ab8138882f09ac20b4009801210622cdc245048e231a2a3c3e516be0f9a279c0d904d602641c181f70a8d112e27980090896166c2e145f187d22c8c1f145ef92ce2e4c4b741af854a2d0c15441ad95d606b459b81ae818309bc060449d893a2bca2f6c7fb15dd))) (q (ReplayFast.packedGroup 6 0x25224aac46315e5254e232879292a33abc1c7494f832200ee02b803a929b28c430388c29297039413049478f2a099a4a1c0d502091d2633c8749138925063a185cc927f07e449ec2b904650eae0aa814f0f620eaa49dc0d901ba098248ec8890db5197632e865e90f3247443c8afe80b7016c576493780ca019c119430591160c12498ce97125f22347558282925b280c78e45a992ee16a2494cd2708c234a20f5cd2703d634a2036c06d00e608ca491c6c916fa1b2a490c85d1065246e4a08943138521e671e891b1c7d179643c85e4910322042f2491d9c7e38f41ba8af086f30dd41bc8afe92370de4578461b8c360e3248ccaed032623a248ac0ff04c92446117806b046922d65778d610b6235ac6c0484795d6181c42344a595e613c42518b5f0949158e2b18aec8d1f1a3c45a490f92de2e3c4b249098712241e2a68542920b24a4496826292072a4442749019b0e35846b548ff85562ca415145db8cf2176a47ec92b1336259247dcaf105be2d6c23d482f923e20ba47cc465063d23de13084eb00751dbe3b7874504cd23d62598afe91e725f430386c691e32bac15e85d091df264c21e48ed910e3bf2475c3210be123a627b82f2907f20fc51b85c091cf023c47144a595e613c425248e5896a27fc57946ad831e1ab2471c97f12ee0eda470c3e516b60f8a46fc3e9062a099246ec3bb163a0ed246dc059088123664bf896691672bb445988d795e22bb402884f708f6013c1fc48d5908204fc57548d38fd2000c13248d1938a2e544e548cf8f8e2aac54248cd82ae127245fca91150922f657681cb162e073245cc13f058a08ba45bc68d116b25f44b348b380b20f22458ca2b0f71048e08f812315fd1efe3df8262915f25fc4bb83b2915b0cd42f643bd8c0e0ef2455caa9150922a604683b68d431a841b1462595222a4c0478624914f2aac53e48a586fa035422287ce8a0f1c0c28346fd8df22e2437e48a392fa25a2450c22f015208ca44fc13d029a175a44ec11304c9016e02d8af091372aac53e43b187622d9c1d948998702225e2a683b2881f25fc211840f12dd2256576815103a6072a170c5b31a2a2bb45758d010ec20b8468e8d308cbb1fe432e438d9dc61fe41c64621872a1882313c3950c4d0a0e3fc82828c6316cc31845718e6a15c217ec5b30e6a0ba417e8e3286af1cd41ab456b8b660ba42b58d9686bb1cd41ae463f8e6a18fa195c5b30655224e2d982e085a30ba42d982d0819716cc06545678b660ba42b345698b660ba42b4432d85d216cc39a832d1cb1165e17485b30b2d15f62d982e90af9224617485b30ad636421adc5b305d20d6a1a9c5b305d20d4a19dc5b305d20cea0b6c5b305d205b231bc00b0c6d18ae1ca862a88b70e5422d462f872a18ba2bac3950ae918a61ca86288cc73b8c331465f9dc6197a1c7c7f9071d0e463fc8eb5072122367718eea910f3b8c7764883931a170243fc693126a259243dc18d0322098243bc2ab16620ab243ac959150521ce211899b15e20c841ef487195d60af40c581aa90df2494493826290db13c40ab82f290d735dc13e8d7890d31f1c5568a7c90cf1b44431c7c715dd218615c81ae90bf32943858ca28ed7399422a876a909f19e44e44847909a171241dcf1b0fd23c7241ac2e90b6634541ad482f92ee259a2fcc60d0bf20b52413c7b515dd207e718881d9c26386a40dce491c2618423fbc20b0c5a10fc3fb48198bce2e7c2c442d390ba1f14169481394621c9a403c8030caa17aa402c0d5057216940d747ff93fe12dc57947fd888a0df41ef47fb88460d7a3fac4f70a0218d65158a20801716cc31a87fb1a261c843fa800a8ff70cac00547218ec233fa2d9ccc50286331a1cac5b315e61c8457642e985d218241ca47f99d72263c75b47f79f0e0cda3fac2e101951fce349865b069509063008365048223123f8caab15011fbe27784da8fdb2bcc19087eb89de1272025c04b004e00ea16bc2d715e51fa65068a0b04cd1f9e21c843b15fd1f960c9819514311f8e4bf84350bdd12e606384b88cc30b9433083e28fc32aac54247df8846266c1f444fd89fa13c451047dd862e0fbc2f847db90ee223c2f247d980ae2bc23e8c8851196091c4e047cf886a10b23e4c7490f7f21f44e140d781ae03544b347bd864211141f446f78d261a5c13143ab84c61d6c1d541a38312068c37b41858df6061437a47b984ce1a8c442824711951ece556857707d11eb638286030dbe1ea65c286c68de32bbc32a86f08e131c1c3848b008f4b1c0c32a86fe8f431c0c32a86fa8f3f13c426d479d8386070425244178cb6105a3cdc84d0c0e0f423ccc1930f2f0b6420d45c3945e170a3cac8c50482230a3c9c31b05fd1e2e1818a2b1385020604980808f130af40c582a68f0b1e14577478795562bca3c2caab02551cc639888ca8f070dc413247759e1e3c8a3b9cd2703d234a23b8c15f0bd91dbe6bb88111af11db632a83d68ed739b4176ce811d2d0b4e32d858882db0b4c0b682ec8ed3000c1cf47679c3638c23b2cd270f4e34a23b1cf1b141a3c723b0cd2703b634a2200ce8d08023a3a3afcef91e1d1d7640a82668eaf0d441b947539ad61d3e6a68d548e9b2d7c25147459aee20546bc42118bd208442c4473f9462286239dc87b0bc91ce61a2833f04c11cde0fa81f704c11cd66ed888b1bb9) (q (ReplayFast.packedGroup 6 0xa7c45b83f712fa0e1449a893312d21f7c03482dd07de18941328ad504da0d8c56986ba95ab13ac2df853709ca0dec1814ad395da016c3a6467184de1362312c4ef15da054452280b1039901d6578813909de18cc14d829305420a2414f869b0aee159443186d114ba19c44fc8a0d15de24d4499808f045e217416e832515a609b4312807506c62bac52f86b295a7033427585bf0a6e1fbc4458a3d12fa1af446141398c662bc414d8293053e04e42758ad50aca023c5694ad5853618cc14f829315e204e42758ad505360344150863302720e5c2a6854295ab023c569ca2b0fa62bac50c8ad315da20b43c0877f06c629fc1bf87e30e220e7c337805108e11f4e516877b143104e609c87d30ef604fc57547d3943228b409f8aea827304e457646718aee159429e8aee8c670344066829b051219b456e80d1019a19b434d80c5017a2b5449a87d314fe18cc549808f0ce20eca56ac00115aa0b7456c4add89d601dc0478a5300ee2b745764ae38ffe127a570c91f0c6518363a189528bf718342fd460b8c160cc256fca3d14312576548895c95bb09b42de8ad9105a1e041b18a7e95b719b42a14ad994562862089c11301660992348c85d0f5e1a42020c035008211c2037c06f00922452199c44f06652b5e057823695ab119c23284ea95a72bb427e8562829b02c405681b28277053409d85d695a32bbc5688af31ede2ad47b84ad19ede15dc7b849019ae2240246dc4d915e213bc1a18321088a0da20efc8db15e107760ee81df02d51b363648b7f0d9909f613e827904c9060e0c18aec959f34f40fd8d3e8faf23b478945038a061f5a566c39f07692b2e4fd89ca91e71c2442588f295931844307c60f0ae12b1e30b861a958b27ec4684ac395e213dc1a1835e86770aec19d4ac1911a38d255fca2b13950cee42f833a935716944d545cd8efe173255ec14313852aee15b81f905d51aee34586ba95730fcc04a8546956f0cc46c08d9495670dfc130480990121752558c0af04c92abe0fc85a5130d2aa61ef8b6707c12a6e54d8a7c8ed71dac4974aa5873e1f741f2809504c92a860a181aa8663281c1984355940e0d522b8ca070ae10d2650383488c7b281c31e42f9940e0be2196ca0706592a6e5d08a82952f2a1c3844a898d0225f44b8431186fe0c4417f4a7995e60c8429d809f0939295e44589cb1526295a53ac5490b69299e21187df00d22452532c9ed048a089c1334a6380be018c1ef4a61813a099252fc05b05e501a61f4806907bd29762b285771501296633f883d10651d3e6c289010b621d3a456c2a71159295e0fc854294a72a4c548822e8fff23943ff82648f57349c3d58d2894a33bc477c48d38ffe234a527c4cf1e45210e71e8e3f020e1e0a41bc83710862c02526c00504cd234e47288d294972bcc3f584ef1493027c2534a4589de12a2491c9230d8e024416488a094870b2419a82aa8fd71fac5794a3f92ee17ba51ace3d09b238fa519caf109f601641af4a119422173250ec75b0b99286e19c82dd15d62bb415b81ae942f1ed43f04a1182be1d6c5768af309f61272506c38514f9281e6d182c91b41032e0658d151a39281672a83851ca514062808af08d131a2435d471195262a3c1db42078e221c5c13341b5836a081c1314a0186e22bc24fcca930a262a024fac39f07cd27ce01b8033036523664638b7f119519c621a88d8886f0cd420d8670886310b421b843115fd27c608980fd077127be4bb897f11c603e41d9431386260bfa4f6c9c517562722226caf100b211341af49eb83b2075457f49e994422e7450b49e78b4e064c15745b9956216e24f0caab0f6a2a4454249db856e1cdc15246fb90ba19fc37d49d9866a17a2342c85d0cfe1a124dcc2dd10ba26de33f8832936b0ae427582a49367216c38386fe93630bc417949af811e08ba22ec15308b9184e309835e935b184c23d49ab8572035415249a990fa1b6a4d3c1d1128d2696232846710a9268e11a8b21046d267e48f896a933b023413241e781c21e620efc1df03ce0e7a4ccc92b1336259222ec33908b903ae57582b709f1029e05080a701d5265e6bb82791af126561dc8b21077526462a985b49317108c4cd839f0a8d261e1528b2d055525ae547865e8e4f28b439346398c7235bc6b049539522270a4a5c977123e25c20e8c6c703a21b12443c2b90cc707e41574259938609644e340178022005c1918319088a0f7a32fca7f174a2a0a1c8ce3d122e38fa1c6c39107190d5e1c8865e86630cc41ab432b865634d2065c0cb1a6d0e36443866286db221c77f428385063a4c7564355871a1cd417485b306a90d761ae873506da3892447c35d1c4122361ae8e1e85070a0c446438f9d620e3a42ac0e3129514062808aec85930b2442a8aea8793235c1e4474982c21d222f2c88f0bc921b60fd88a690b31114211896a900f0394347479d900e2bba3a6c18f10d9070e57981c103861d343ce4303860628ac46546af8cfe216438386f882f705ec35748f58682254a1d5c15b07551ab649986948a2b3c6c78e851511e916f623386ac85a70b4c57744f589ea0b6c2de45f58c6217d21d1c33510ba0e8a4bcc37d088a0c841f3496b92f21a044b5498586fa1ef240cc81915dd260e518879492eb222451588c292c71194233826092bb1eec53f49578c0623224a4c889153e) (ReplayFast.packedGroup 6 0x247c5be4bd388a6194a5e8c15f0bbd2f3e17d85de96f727ac0e647158eca1eac1334371859e1c52083cb2516f60dc408388350c1d1c666528719194524764c4891c83e307c437f474d8eb63c1a05bc1570e9a02dc0e54bcd951e197a4dbc841136d2f2e51d8741079d07860f08264978f03f45e34bc9945a270a259c4b3095e2bfa5e3c0c9093d2f16056822c9787057c1794bc184f609dc1324a7995e6159453c4bbf922e2c02496c92d1e352ef60ff807e9777032406f82de976b17e41314bb3842e089c2f34bb195e615943f647338e662ebe02d80590de9221e2d180c7110d2eb606480df06d52ea606480df06c110b6222842c910f064c16c88868d9f28ac3674b999b020d2258bc66b162d10762f08b9908392dde4468b76974f180c38286c683c7078c5774ba380da09925d0c7c715562a0257ecc7b191e2bf442f8b9f8c1e16c456e456795ba159c2d8860e972b0cfc57c4b93908609bc51a4b358b4a0adc59a43a1867e0e825c8c73713692e3e3b7800310692e3604c854697171954223435986b20cda569c83d15a51006200861a96a311bc2368b8a8c17182c5a883309717215455d438f9d2e0e3a5c4c5070d992e1e573838e8d9320e43644b85911e38d25a9c045035929d65a98a34859b0b3453a439789d20e5a0c3c1870ead2e0e34a826297030a0426c4b7d951e233a5bdce1d1c262c9a1b9c2e507cd0d461a88372916b22d45814207994a081c6514b7982da15b25bbce3516eb392c53346279df63c3c794862908b60d4431383728f872cec73642338a9a023c119473d8f861cf43aa85cc96df3bec7878f290c52116c1ac83370c4f2b243138f2516db3bc430e4b699c262c9a5a7ce871d352c9e2b98ae51c52184221fcf23087d2b766a68d610ae126ae78d88d31e3925b65568a848f270adc2d2896d164d0e861d087928d0b2104342463d83f226aa1aec63d06b90be617c835c8c7f18f431f480185f218fa1acc20b06b10d4610583508c9b20043264ad5900239ca533c8011ce10cae1958adc8197032c56e43499b360d22492cd3315a915de2bb8af3156a2bba448c99b14cd201e1348363100d0b0e1618aea88bb052422e474982ca1d223eac1fb0fa90c461808310879b0f34579474d8e9a2bb239dc9250e751a963e1875b0d490ca617d8328864f050c193411380e6044a0dac17503690c3e6528ca3169e049217fc30f05fd15c6448857096cf211441c843c8ad7050c11743318ad60cc25b2ca2b1112270a343c6870d16098a5afc17304c52d7615b81f905552d6e23c85f6891f266c2474b5991da3be47898f0f1e4e3c8c2d9c6290c4e16ca589c629087d0bb6176838e8b9f06c458985ce85c30b8456a4ae59c922b9259dce1b16752d5e5768d150ec20cb2596cb2d07d128be517885111052c7e28385210d9516ee6528ca3163e049221fc45b0c4e082c2dd8359087e0cda5aac67d0256099a5a9c28110852d462d88d62969f00141034b4d8366050c4e14b4b85920a924a0c36d1e251ec63d88940968b2bb468a87610ad12d0e275832e968303541974b3b9c622c9259cc5010c6925de4bb8966966f0df40b583e8966b07e42358469164d2cce13c8178966336641a44b2f9e361ffc78e4b2d80d2013c48a4b2b9a622b52594c39f07d12c9e42a82a4964b391c5724b238d3a20ba58fc281040d2c76033807311c11aae3558260963725dc2f74b17828206ca58ac04711851f163e28416846308c459b8232962311e46ab4b0f88f217f2586ce3d1c7e0e444898b00959316ec21f461595921852585ce4715ca39b200bc01710a90dc671e83711c7d206e40d8ae49613222455f4b07906a00143b746259aae358445a8d6b0c492c16740893096073654198489d87d201a444e4afd98f6323c42f856695f72bac0eb803d03592be618c82fe95ef156409783e88afb15f42b8479781c21e5a57ac60311892ba678d89c51e392b9e7378e8108aa3a5a4a0c75b12810e5e1cb826095a32b3c30b4a9f911228ac54f89c2959f184430a4a4f800a141a503c1f910da2bba342c7c70d09086e57586071462086a394c0e10e510ac616782b10555281613786788fef15d43fb45b388b616ec2d943fd8802099474683fd1d1d25b60fe8756903738a470e8e311035191e137866a882f191c20b48359aee09f46bc47f98eb2099a3abc13f0bad1cd613782668d8b1a2c2ff86c485670acc16782aa8c5b0acc16782a68b67082c21f8756872f0e5c29b454f95e63c147878a4e872b18b421f43558d02266c4b642bb940a0aec5678354870f2b3c15d883485d3281456782bb140e0e542d98ee30ff21cd417483870a9d1856502861485fb2b3c15d8a0705f915ae15d8acf0ad51936502864c88a7281422942d185760b422b3c2bb159e159a2b4c2bb159e15a22cbc2bb0b2d15f615d8acf0af9224615d8acf11210d6e15d8acf06b50d4e15d835282db0aec0b64479959e11e231bcacf0c6d002e567800b1a96357a105cad1041510fe568843e95cb281472e4add959e352256acacf1a8d20065028e5e85870b0c0ea81b08d9f0b74511467f8cfe141c367471d90021c72569c68d10650cb65678a05057638a419647f795a218bc3fb49c58ffe09bc3f4463382862712312cd831a9a17f209cc08f14a501d603a80d50d362664578813909de18cc19080cd0526)))) (q (q (ReplayFast.packedGroup 6 0x28a60af81ce930330e411b809d015e073a2e0ca29108a260454585c08c932bc471488430c91321602d850105e52e5e4e58b97138d320e4b48bb712cd32064be896898ff28ac50c47b18efe1ec2614c0911851298602d8a6095332c0454c86d4936314044d84c7d8ec20cc263cc57713f126de3bd89b68187030c0178260908f28ec3a5884698ef0d8c45b4c758d0a2bba639c05b0d1130e60518097039d027e058809f039d2d3657681d716fd293e30385c48d872bbc40886c293e7293c13243c593e60f140278c3893830c6460a464794762702301c6030c12099c3238b4c8e0f140447d40cf92fa016427b892b08a20e1418a80cf07ce2d8c264809914023164462826d0e0d308e0458c2291e30994335804511e106ee5d588c4834b06ec37c81a504cd08e62d1891f14e229dc53d8933126a0e1460c808f076e0ec41f683f111160ce457582c505ba284c0c18b5d15da2af40fc82db0cde173c2738a3d016a2af411c4c7185ba286256dc56515b52e6e5cd85c898df1bdc4b4499188762642636caed0cde073a635c7ff157d31a65798265062e129c54787ff1611319e57984ef08c614ea0dfc5ed037e162258cca910e962d92459c8b315e1073e57681cd1632073a39ac7650e6a0782402c1f9100924863e3892098cb24cc49a83391431107620e8af298c70c5c1f783e298c305441324c5f92f625cc3964acd91422b3262ec08f0449316e1c08a7e97732a445dc49539476254a464c8c51756232262cc5bf0af128ce5788451064228ca62bcf0513aa3c1a62ac74b145a0912427c84f04cd314e1be8c2498a30ae439b82ac989f057c48c4c4d925e115474b4c3f950e2a023e7c37d0f9d306e047822f027215345414c138ef21aca5f0c0f718f52d260af8588956b03bc07983b293732bac35b85c48cc70adc33148a995e20c541b380ff0ca30f9c57782e510ba0f2a320c8a911950d2e320865106951b1e3638c1a90f7059c0b282068e8b1d1457742a5859220f4152432b8656349c06588931a0233fc5a48d288af72bcc5778ab50af5138651e84e081cf1a0c07343a9875230fa305c60b066118963e389b886b70d6c3124011802221ea5eac91f17c119fe0b0867e816f02dc57641a7834e2baa083c10715e125b6495896c8d1305243444bbf86862b622e1c98d0b852dce5df8af0859b10ec1664b5196e62d4252ac50114a92ee65408bb914fd030604580c088db24d4609439b873611b2546c42317a9034e1a280d2945f2a3451743a188d20e82625c01f00320782624c02500420782623c85d15dd00264d08a4700111c1e2ff83628d931c1c36446bf94821afa03dca931522023c45c4031818600c403d403986d200e41af4c4595561552621c02d04c106a60d48aea94732a4436a485394722a2c4294a9795162a5a530c35f05e602fc03c885491af2ac446b8a609563073401b8ab098832bcc36882d686cf2bc41b38b1906d1214e42985c0987f222c1d3856b138530f61648841055130ee0a18743046930e601e81b28fef3c8c7ad87f69323137c4c84c37911630d60478c19076530ce13783c896bf080c5af4c3191162af2427c747109d30be3dd8a9115011e7e0c985a7134a1e7a363c34315e1148613185210bfe1e5428386c696ff01441ce455d95da0b642ae45b582ae09822c7c58f0b690c4e180831291532dfc46342ef84ca19ac0f482ee8813154420488a88d130b743444c2d95da11041e4826f1857099c26c8af4985315341c483b2806f073401b82f2984f2f0c59f81c6984b0234611c3f3076d3086211844512c921a64958868983f0e1448f8994983b1d2c54889c898372bc4222831c8e7f1dec39f4c19952615345404c1782ba058426c4c1595e2108c2728b1906cd2926524849c935f0ae42a681f9135d08960fc854d1141087e112821f05dd304e3e687f2982325f43d64c0f8f6a2aac5404c0d95e213bc18d835e9817222c1da4c0995e60c8452546218c3a18821dec091011e0ef2603ce99125d22fe3dd88be980b222c4ca4c0387de0c543ef4b5396a60992600c2c5135d22f6576866b04ca054445e49538e96254a5ffc77f0f020d8a5fec36313c1040e08081030ba12fee0a1874b036122ae54888aa850b0a1458048ab925622aa589cf051df63c3c2a78f2916252fe6444890d9456230a485c23d048e177a17bc90d12160bda236c46d0a6d2fde0be8aec89630af4258487b90f600ea5bdcaed02fa2dea3a7cd5515de35c43a74bf580e601ac1da4bf384c61bdc35940c187e6025408d80c097e311145f7c32100d12fb644e84a08c4b0cec3188d1d165618925f5ca2d143119fe0b186030cfd182e2b4860a8ae3358c2b845cf8b9e2baa5b1caf106c22d8c1b3477386c629fa0f0cd271a522bb43b981e0914f1f1c4534be98f8e29f25f3c38506fa17ba5f2c24104cd143e495850e891f25f4495848e97c724d416e4be1870a0fbc46e4bdf873e23725eec33914452f6e0fb886097b307ec43045c3908a2a2c2e144798b26167c57f4331867618c468e8b2b0ada11e43128d4d06623582440c88104c52db62ba8b6d1e490c3e4cb830e921b1cb448682f6977f114418e478392262efa1b5c37b0f05077e07f836a819f033c0ef4bd788f6033e067835e97ab0bec1af4bc3866a2f0a348c6990d212e5642e87c7136d0e4e1c98b9496fb) (q (ReplayFast.packedGroup 6 0x2bcc2478af10642005c211829f0526038c577868506fa2bac3528af3002e258443346a587d201a43e286a5093e01e439c46a595e20c84576836709f603fc01c82650647158c575868515dd09f62ae88bc8477122c24882f2821f2bb4087804d021615dc2458a0d0ac627d2110c02d0ff500ce1c08a0c802f2bc457787c7006608ec3ad8aab10ba162417285ed0f621a942e681430efe2bac1368aed04420bec247829f05361a6c14488a301ca0c8c5df8445002e19441b388a918f201b43358c3b036600f413e463384ca235c319423b8e6a2bb4578844504420bec2158a8904760d8c3fa86130d11220e16e8ad88e771adc5ca47358d36320237dc97f007e31ba169c7ab0e6900ce34d88a315da2bcc01984f1091e0a7c149869b15de217457886c7088a31d40288baf06fa2bac1728563073e151a019c48f15e61a6c37d8aef0d0a2bac42e87c700660e14576822105f60a7c1498af1088a13ec5a68563073e1ecc4bc82e50e7500ce5778af310ce2ce434d8af30df6038442e8293053e088417d82d315da12841be868515d6038c07282890ac612740ab82610002220c0eb847100b600cc37a85d10cb628f46384883891e107c44e47c595da111427d809f169a227237dc69b11450b4e2478af3053e0a4c34d88a315de1a1442e8aeb0df62bc2110c22115e60b4c34d87c5134a220a37dcaed09f62d342b1839f130a25e424882e50df5220e4be86ad15b22f8c4b847c58d36228a3d6c83d0c4a19142364757908a220a369cd1515da2bac6808c7c8d531aa451c46bb850209941cf83150ca21d6457746af8f8e2a0224bca93011e0eca210c42116022a1c5424495914e1a945ca877906c510765768af108a201641af8c870185043e085810f15510e6633c841c844308845558aee84430b4c11083990d5a1b3c49a8a88873327ec4fe869b0a020e6403c849511450fae54989f907d62a0a24ac50715de2bc414f82930d36038c07084450e72298437e439993ee0a7c1498c8513621254149829f136214046428a470d360e642938756892b1a6c52386af0da625a223bc527185e023c14d828913f22834566822f017a01dc27542218d36228c16984950442125c2ef8aab15dd08862e180e10d360b4c24a829f052608842808a41148e321423b85270ead11de070869b073211dc35d42218442269431a449585a6123c14f82930d36057c3d687c511462bc424a8aee8e672a3c5844495888a2bb41be841d10ba125439987a69183113c57f48299456288a3e2c15f053e0a4c34d85011482291c4d889dd190a228c1ccc69b15e20a4c14f81cd15da123c1cc87c510ba2bba3e2c6f505ca2bbc47086850cde2baa35dc6f9188d0e6629883990d751eb60af82d3053e0a4c34d85770a4e124c2f08a41148e26c464287578aee1d5c5408a970dfa2bba3abc7c715dd1aee5418a7d152e20a437c42d385a62bb2284c86314b90f262b28906878b050c4e34307910a0c1c56583a58286294a1c9c8cf15dd0b4e169869b114508e657787c715562a0442e816316aa08e42fd42d395de2bc463a8aeb05a61a6c149829f091e21741be839315e62aac64b83a506861f1c60c841507890ebe33c8267110a2afa1d2caf301aa1a6c070885d0f420a6c144897d1456286431a86bf104a291c5d3867904ce22141838abf028632221c9c445064213ec3de83df0cde0b945d7839c85a710ac2bb8c7515d60a7c14d850905a62bc4070885d18ea2bac222829f05261a6c32d8baf0dea0e946428c0d08390b4e1d7885500020b7457885770f8e27e434d80d501c221743d0897d0f5a0f142848a2b053e0a4c49083930d76196c5d786f50792287c1698c848d771aec63982628d770a4c1e48ad88a43325c57943af82f62f443ab43a58aee0b4e0af82d287270a6c144826d0e7a21541d28393075e08ba1e4c6c7189e177a1e2caf112fa0f141be80e1088a0a7c149869b184a2a24356893505ba189456c852100b60f22290ca8910ba1e8451586bb0dfa0d8c38286b10e7a251a284c69b01aa2bc4070885d0f421f1c4be87ad0aee27e41e2837d145631d45758445053e0a4c28485770f8e27e41be869b01c221743d0829b0512148406a897d05361a6c04883af0dbe2be433c885502f62bca290c22f027e215400086e501aa25f43e3869b01c221743d08a2b053e0a4c1d28921174e1dfc33c852115e6196c39d4509984a234c54486ad0fea24d416e8ad90f8a27ec4fe850900b630b23e2caf3079a29740af89bd1376072439747ad95221eb452e86dd15e51cee5a486fb975e1e9a1d2c48f12fa0df434d80e110ba1e84515844511aa21541c9831911160e941b383e709b20b9446086b10df50f16578848f18ea0a7c1448a8f0e762d940a1891f0f8e0df422287c5119e2a1416e8af3188215dc5df84fb078a05445f88c6883632a5c37e40a9815202bc0d84633987208d20d4c63311a2272c51e81a89937091c32047a78f4e2bb2606c0e3053e0a6c3ab88550e720c6c6068b3906bd32664428640949f293c575416382ce058c36e45c5828604fc2e24c978eb2325657989fd0bbd324e5768c9180b2323657681570f4f13ec17945c995d6181c2e442ff86020bfa0edc1db0f4e2baa645c05b02be2462488c911156208d2644ca53152e02443664adf89862b7a643c07905e513b651e8a2d09d9) (ReplayFast.packedGroup 6 0xe64579405d830223a201bc97d090500b649a834a80372bac0a080a90469005e576801b0542019457987f5145600b400b8423091e0a7c14d828905261a6c2e08063104a210463f8a2315d6097c5208b4d006e25f406a80f101ee035c35e882f13020e14486839f180900de03c888b006e01745758b4d15da0084012898109f22c84264863280bb0174444837d082a265202ec69b105e1a3c1c280a7070a023402e8265062a033c01783e700ed029e1da8a930a9a2e845774079907228ac320824b16ce2c045438abe80c7018c5774077814e039a01bcb4d073e00dc590898080c7018c0aa815b0c49018e4be8aed054200b4247806305120a7c149849100ca2bcc5558c1900662df43fa8a2b002e108c14d869b00ee10544b08c53119e24840858781169a00dc35d84ab132a024444586cd0fe61904283823d170501de4be869b007e1a3c241836305ba0724362810f1116024401b83b480c71a6c06a803f09061892016c06515e600b463f87810efe2bbc5fe402d952201945798a2b12fa1a6c031801b00ca2bcc515802d1116161c43e897d0d36035407b80d709d6120c13682630471018e37786a8805b019457981c913861d0c1b183928037006c28084cb0c69006e14f829315de006c5a6868515d5006e00d806515e62bbc5be848f002e108c009801500ba017c0318289053e0a841498491005a0a6c1cf8aab00ba260445f89330f5900b61f283e70a4e31e423983b508fa0c3418a8304805320e44228b008037006c05f82fb018600a40328af300360c54061829f05360a24149826d005a036403b402d801e01dc548807915dd00a614f8289052621541308029005a1ab44be82f30906201c0af82dd08be173456f8aa081b30194579814917fa2bba03ccaab0a7a1f842748933110501de03b807912222a4c28c8ba115dd030e3e38aee8037006c144829f05420a4c57784910186149c2bb806515e60a6c6178c79092a2bac01bcb4d18da0e7c04e80970469006e144829f05420a4c57784910186149c2bb806515e6005c06c8a7d12c2005c211848f0a520f9c14d82890aee149c6178c79126e0a7c149802f083a0284328801b02be03a401b847701cd0366032851115e5030e14f8293083a1a6c0328af301860364577892117fe229a06cc0c3002e108c0328af3091e0a7c149869b0a620f7c1f482e515de2174490877b15d60882061c825002e030c211802f09d22b62061c48f002e108c19183e907be01a406c802f00ca2bcc1e5837f002e123c211832307be0b944108825053e0a4c34d80c304da01e41b18a5f0dfe1ac416a437f80720e7c577882305360a24555853d15022a4c450808f01ce03a41bf43cb914e2bba1bfc01b01410c8e06c869b070a16b2110c3cb02be31b206cc06515e6005c211848f053e0a4c1be8aa907d22bbc172885d0d0a2bac636815f0795019603284fb15d9019606c8065091e0a7c00b82930642108c57783230d0a2bac5a6837f16510366032829f05360a2400b82a10442124c06c422195de15bc2ad88630a5215942bb80010642108c2e08be90a1224d44ac8a8705ba2b64515810b06821fbc29b8a2306d2137c181825f0f06001c1bc406595da13ec110848f0642005c211829f05360a2414985b515da005c211829b0026055c03287b1030e01d4576829b00ca16f446a869b15d61dec08745b5805e098402e805f14c6018c2bb856510c631e424d83e7185e228401b839e805f00bc3e2406585260a7c2da848f00ea005c14d828915da32340288157001e004c27d83210fa62bac2b186ab01ce03a4636801b00ca0e1434740658026108c4c583e901421424032813f14a51aae211842b084e25841b48867112116d65768c911275088606c848f0642005c211829f05360a2414982a1044200bc57684fb15de12443428aeb169a158c2da83850d0a2bac42e802f08460e7c3d9898b05ca017c5a486aa8b6b0c844338c4114c616d2110c0d9091e0c8400b8423053e0a2414982a115da13ec57784910d0a2bac5a6856312ba298c16b8157044209824aec0170846123c14d852902f60e7c1f3805f18861fea4a3c89d094d241e0e981411665190e3218e291c69235e38e81e28adb016427b835e880b0c04454411b867615b208cc08b080a10e41dc40958236025408c48a9804a007c5ef45ab910a27ec5cb41bb837616aa39acd1d16551a960b588dc8ba702142e945298aee14a450643bb95e609941cf8317077603f42504673862a2bc21e1caff078627fc2598af2892307ec3e382aa891b181c4c1410f95d628c4087448b9ade36121d2c039113908ee1bb836084371a0c3478bb71145069e57883210aca298c454410f92fa181c10d81a7134d042e57583bf077a0e9206cc48f15e6005c211810b01b21234245810d1551042e579849115e213ec57640d981ba03644b1866d091e0a24149829b053e005c3e98aeb15de1f1c21185630aba042c1c280c512ba19cc49d807700f224441798317021d042e1cf8aa50a8e042c11d449195de005c352829f05360a4c144885d15e61a6c39a857710c61594248823b150200dc02d8a931522219c5068933126a1cec575856313160b9449b821113e61bfa454c46b0cda030c3e2c02d06bd1ec6578846712c616fc016831c8e6b2bcc57883210d0a2bac2b18b4d073e1f7c1c2868e8d4b))) (q (ReplayFast.packedGroup 6 0x5c44194177832e05da3f4c7e90d45111e22388850e39107620e8af091af0d8c4b3471b8f6e31da284c05b02be072a02ec05b02be017217bc7bb0d1a2bbc17b897d13ee2bcc41e805b15a6285450985ab0a121c6c5788445053e2b0c5d388d68e371d2457786e70e36078a46bc2fb00c519fe52f8bab12ad0bde57989f7107a0bdc3228aef12fa28ac2d5865b0cfe235a38dca5f0e390bde57989f70c6a291c515897d15a61c6c16e8aef10fa255c32082f703c6195433c8b9694c311cc73648d59a3a23524abc19712ad297e0cb8af48a731c7429c47b78f6e1dfc5694a53868615e229cc53904cd1af64be86bc949f2a444b64a27970a201a50fcb111169248e70d89228933126424d82f2943b2c445ad4a0d81be0d9a504c3430e7d248e3f68922917322e457549f9916a2cea45cc74b11712416211805b120927de42e8aee93eb108c451452982c205940b4852893e72bb40be866f08e1277648f8a848ea72bbc6b087b50ea5201e40f88068abf353428245578abe155c57f4897811e225a4ebc77f1431272e27d8aec9383014403849bd8ca235343a749b18d86099a1f0c3e116d60f9a1c5c68111f9026604c838a934f38742b9417782ee231a151c33510ba0a8a4c8caf3093e2dc4251498f87062aca4c1c0b3178917ae27d88f08b73291c2dc42a9855a2d1c15445e38bd2178c2f5496f9e36282478e495d9cf22b9a4aac56517dd210e4218af08c9b2484326492783262bb2491c807124338a4718491185be2d841b04905862a2d8a025c19d009523a6340897d12d10d564be8354917b108c222896e91732bac51d8a4e8dc7275c57143738dfe1b8c1b9433b8676249468a811a9137038416c82a28fb7169c22f4701873e0eda22fca3114421aa43bb877d06c6117c35485a50efa0a84577460b91160f12150caab054114165ad87a91011117e21488b9117a226c53787db03f62a4c282828108be181c283897d0d02182a282caf10a0228c457688e9117a226c5358a930d5214042d2877d0a0a1c02478caed00b20b6404d445f8572117a474c05111f60dec303897d11891c061cf837d15e21114474831506d2280406f8995131e181c38048e986fa09942098c249137169444d86a90eee1df41b1489b91362bba472c8930d3618c467f8c8f18f60b140674597991e165a45ec6a90eee1df41b188bc8b2f217c2cb48d596561c840b648cf88120de245ec5a50cbe2bba45cca31117a22e44f448bd8d5216943bb877d06c62a6a45cc9cf1839223e4c9897312e1223658787210bf90dbe578831506dd14165e5886f0a091fae232831b0fd5219e57885bf1465055657682d902a9218e00b82ae908b2cc407b483f82362c3a411caed039a0e740a8804d073d20266b08b0e8f4727f43d188089043181c4be88c4902335ac5cc416d82da249468a8b78895717d458884ab19fd01e631b80788d5717dc3cc86390ca21aaa301c60315d50b4634d82d0900f393453347f39c9a2b52326ce4d0c99190e44786428fdb223c71b47c5911a190a1a4cd8306911ea66c18b0286570cac6ac400b8656002a065c0cb1ab11e660658d5a8bef032c0054387870e17da2fec3870bf917d61c38d5686770cec2fa4631867618c20b6c16d0be91bee21a86fa8d2705f4478460b8536248a1adcb3d15e2039c0ab8738831f0d6c305413d831e04f2286c50d15e502fe49580be853f0d0c14f405d80ba2bb21ccc39915d900b6349802c892f2a3c24b47498d1a228a38dca9d107d0b2e16589908ddf1f2c50e411580b60cd408a86f8882f249c20b439387262bb2362c33505ca044437f468982a61a2235ec99b120a25c235dc97312d11ac64be83630bdd01e631c80788d572cc417c407980f20be2354ca3114311a6e0b686308ca32bbc6b085b1091518ce18c87fa8ae30cac6a6800b1ab218e21e5c3cb15d50f4e15b83d28ad315a42b84621994a1c6c651461192fa1a3464142f185e2140457681c7167e26c22f1caed066a057c613456d8ada2bc22edc08f0a9a07f445c4571973e15c22e6c08f117106de0db81ed0bd1170611682790bd916d646388c5111622ba237c6211591052e4bd8968827b04f40a5846f0bad089e10b8227088d163e1c08bde8a1b15942864541818e1e62294ca911472099c5d587488a23181c0e8450995de1ebc42e867c89973c6c78e8a0b11ca0b4c57584ab8ec22bb224ac5db15e50dbe578836f06d1124e34e868d054511f62a684778b46118c2a1447395ca38a4308445f811e2282219c60f18961eac583442d88b60d42014ca410051107627d80e6882f1f3420b43e593ee178a1e5cb9b0b95024e04983e2858f154c16384330b1d0f2600b842c8647118c2d18322873301641fc439383020094010801d09e222f21bfc95517610d2e3048540864707e40f3430995e6258c3f64305955a0a861ed8a7c853f169c452429b8f521b2a149c9c115e10a26280805b01cd08e65208a27144508d61cf82650ce60fa2110c81115dd079e1c083c882ab2bb402c89188217156c57f40f78c86384c446406b80e601ac1dc40f183ee07d4008c4eb04c216fc021801081d30d8c44d40e795e2111418440d98e6e01fa067c17d0781030e2d381e6817f0e141f983e6814f2bc418c80a681530f9c2f882e50aee1622053c34106bd01e63a78b3080cb28ac43e88c280c7) (q (ReplayFast.packedGroup 6 0x3cbc21f8d151d022de47368b1113f10616137879d0cd628a2079c7af02322bac0be83d281df0e0408c8aeb02fa159457884fb0642061406a869d01de16642c682910ac607743ef88a281df1ebc16b856515e213ec1908119030a2a4434e80d5075628ac0b181990aca0e0457582bd02fa054425489ff029a295c25680f301de2ad41dc85490a3a0acc0b5419982322bac57787b505ae2aac0be81a3000606645a641a387020e7c3ef88a283330cd45aa418595e20c8427d87af0aca0b5c1c0811915d605f425c82b509620cd416d8aef0332168c2c68a910c6a277c4f2881905ca195433088730dba06143b441998f5e04645758aef15e20b5c15e817d035e07ec106820f124a16e45488199052a0b34555863513c21afc4ea89e5126627b445687430e5a1bdc35d41998f5e04645758af1057a06bc16b84b103f60cd433e8a910dba000c16d817d056a0c8427d8565070206643ef839f02d6054425684a883331ebc08c8aeb15e20af40d782d7096207ec19a867d15221b74001817d14562bbc2dc83810aca0b6c15a832109f612e40c2839f0cc2078c0d181990e3e0f9462f88c4830b000c0108151095227fc63584ad13da21f40b587430cc21bdc0c242d788d614b423585a515e615941c0811915d605f457884fb064229e429d82d705221a744cc86fe85af11ac08c8aeb02fa0af45798af109f629e429d85170aca0b5c548815f15de1ed41d185eb070228ac3f4800312ae163c4bf888b033d11ae57987af02322bac0be871708d314cc235846916851bfe5a686ff11391c5e57981f903cd189e3348626887f1f5c79386290cae24c432e8ef906da3c3c21f44ff95a20a0a1d5c4ff0e2d025616c80948233046457783ab15561ed43a58a2d183a2ff434b877d0bf2288c4b789028b7321944d085b883c72bbc4ad81e292df274c3ce495b85720e8a216c57508de10b208cc1190e962a7a08cc1f915e61ebc08c846b08d213ac296886083bb07745bf839e8e2f0b6c19943bb82d61f9c1dc411995e22bbc3da8af30aca0b5c0af84fb0a761ebc548838103f20eec0c985a308ee28b447f8549066a0b6c16785eb0e96270c08c8c1c87772bc45778af30aca13ec29d8a7906422a441c08a2d0e2e1f9463287e312de16942cc858d0a2e308c1dd805112e6108c3ef8af706c20fb40ee837712b525ce3a5887f0e4e21f45e4496f95e607e40f3495b86e2090a08cc88b0231251e06383c0925f076c1ce492d91261a6c67f84b9191d1c86390833a924b1ce445249219e5e18a2476c339043d234e2d28b4082330464469485b8d02228a203c85b10ca2c0210fc6f71769066e575884d043e066c29c44038806101c57f48bf9116225a408c65d1021225627d88948fd719943f547c1872a1f02390c7210e690b460b6872105a12046395881090f70ba41a8483d9df218e2408c66512a21fae1ca87d70f830d6479386668f5b19943eb87a3872a3c9c1a886678c520ba2141ce970505187630e8f2486db0db4333465986da3c5231dc8ed0ccd18e64768f148c6f3a1432c45f78bee18ea317c6370c7518ae2fb86388017002c31c43959eb618aa19bcf5b0c5d0ba67ad839484932594124896684170ba419588931a3a046c4928d5512022cc45608b751d0a3a6c4a888ed1e2635ac55b8e1b1c622c947368e811d2e24bc77c8f0f1e5215d4564800b0c7218fc3e284530ca61974334845b066e082c7c346038c0e180a338c67115e11b8e3be87ac862f0c5c57946bd8d021af2289c5770dc50fae2bb851307d51a4e3498aea8e2f1ed452745eb94262bba2c5c5eb15d90b362c582cc80970d1c02545f58e8e1e8a0fec7eb15e504f60fe813c870f17d41c342c789be0b1a016c7c1005917d619d85f48103020413042d185a22caa310ca2b194a328c43d86210e2e2a7436e47f3944a29045104671912a0d84338836a8967114c32b4119823212ca003c00709cd1ebe57781710f5e293a042c08513e11c360e5839d02be0cd440c460595d6181438647c995de35842d888108f731a343bd810e812b114402c80948f6f1e043bf877281830304132431784ca0c5c4a342cd89be0b323d1c7590f451eb651885f917c91c663b287ab1499188638c8ca5194621ec310871715311c6e4c9897312d1188e73c86228e0b2bcc0a8814d13211bfe21188a28c47188c2db8e848d2339e422a86528b6f24843f944719ac22bbc40d885f0acd036e496896f1601026606d8098809b0134238417182e21a4457741718f7605c4577885d14b21edc3c08bfc82e32bc45778171107a2bac1be87bb02fa1a345798321152229743fe871b05ca26cc42e87ad0f4a1bd437f893312b6264c38288bf0b6e1f243dc483d95de1eec42e8a590f6e1e0463b471b89f61f742288ab904f9111e0af80a885ef0e1462d41718f7627dc52c89b715d62bc402d82f702e20c8422284fb06c2065444a837d15de0c8427d8445152228ac52e898517e22aa4596839f06d60b942848003088e1902224c37d08922a920b8c83d0f7627dc0b8871a8d77264c35d4a979af208846bb4a6b804a008c421416182ba058451a416982ce05a451a4a67803200744214a4d949a07822b9ce1316d215cc3f9495d92ba24ba50ace6508aa2b1a470c381073e2382509c8031715255e61183ba87cb290451283e4832f05cc50c417182e6) (ReplayFast.packedGroup 6 0x20ba28ece7908aa31ec3188d4d08d2384c40080cb19fe0cec3a78b3101ee399422986531c522b04647838707ca1cac1ab866515d62bbc6b085fd020e12e47368617170e3a041418b588a2f266c42d45158fca1e5a289cb2516d229ac0b482d315b912e67098e2915e212c46258c490eca1eac5838b930c2912c66478e2915fa0ee2083ce290f521d9c083408d870202341f983b4895335dc6bc85af0ede205c17a449d9a9a1272067c2b7019d12765ad8348852b05b46aa8c7b1ad62adc3d48a97052911ae4e981be88d3032c31543f99c26386c1fc444b8d1616b221fca7b0b5910b64458091128a0ed20f6c50704ce07b436543f987f22da2201cf270859100677c861b0c3e196410643f990be15a21dccc7b0771046673c8e6d0c4604621dccd4d159e29ac533883507710f965ba880714d6299c41a8ab685af195c498865d05ad0ee642f832c874731ec2cb4397903a19321a4c80906910466740811886e7185c30d837285af3be416b43778a9a07e456d43739df60db2106cf2704190cf63958951071a185c30d8e8112620cf21b6cf070cd23c3c794833706b22db4174433d9df6196416684cf1de23c1c15e8b6e865f3534265883b161e1d1430742b59df6196415a84cf06da1e8a175cef103350b5e32c82cd86da1f0215ec63b0cd2133c78342b59e0e189a14ac54b0bf909f638186cc84570adc175420f8cd22dba0cdce1b1cf21a44311845506463a0432e8951033506ee5798f070a2a1faa0cdc7d7126203ba0a6ca2d17b9042618c84ea81df3c9c77c8f0f041900460778aef00222a44607401181de2bbc4cf801107e603bc57787b517722bcc5488a5d15e20bdc5f883210a7a0fdc3d940859e1e0d647948666802303bc57787b50cee1ebc0cd8af115e62ee45488a5d05ee24cc29e8321145608ac0a683ef18c61ecc211808508ca1344233801109d601842f94085803e2bcc27d84a1093a042407e8157041e23d437b80110df602120a6caf1029a09940288003033619ac1158a2b15e606ec57787b51522297419084fb02fa0fe40e5833502be17ac3f484a109a60fdc1af422b8f5e066c5788af301de2bbc3da8bb91522297417b814d03763a8c7788e291cca3c1c3b08d8d1e5e078c6808d1505c2224c35587990c9219442298b3104fa007c3ee8b2f191e058c5bc822a84fb1ebc6c688930f3219445988d1515e613ec78380ef15de1ed40be87610cd6099413e8051169a323c0e5833516f2057c58885eb116a26ac513816283771ebc0cd8af101de2bbc3da8bb91522297419084fb02fa03540698445130a0e7c01c8429067e276a0d2c37706e105360778aef0f6a2a445798a5d0a7a19dc5dc8ef115e20c847148e6509f63c1c2d88d610f5e066c15e817d0ec23634140801d004a074c0a88a49029a2cbc289804714562e5c4e48e13183a22143a18bfb1a02130c4498f2f0bee20041b18a19032e05d468a827d0ac60b8464783350f322de43288b11166222d407b8a2708a6058c751895f12c206940dd422b943e289a0a6caf303360af40be801d02a2127c289814d14563072107ca910c1a1d0c44589ed0ffe0cf2106c63b0fed081e6038ef91e1e3ca419b835905d215d4791861d08022cba026c1d705b201320b1ce7908aa058a045c08b07e60ee20f1cbeb0efa2a445f587770ee5066e5778aeb0e962a4451689c9048a2f240f1822b126a0ce43da819a83c703bc548865f15dd068e1b8844a83330b64649417782be1e720b1c653102104ae7408b4f02330e3c1ab87ac81eb0ba41ac40f39a4e34a40f581e103ca100a077c7af01de247c4028a3e81df0b5c22a8e650f5e24b408c8d0115d612e4647816d0f3205f43b08d8d01de14b4299846911fe234c1978aef0d56194478283351d46034406687b516621e1477884e91c2619f451a84cf15221f144b684531cf238a45bb819881df03cc3d785a502561a7447e8e7902322bac0be85a305ae18d42808af105222d34732892d1a0212e4647816d0f321d8468a8b79162224043158d8d16620d7407b84530d7e291c3108e29099e3bc429285171d463cbc0778f050702115415e8aef1ac222d4513872b12a210fc7408e6d1036159c5f088e9081a03d46118c03162e08d2095ce650f5e24b408c8d0115d612e4647816d0f321d8407985a305ae169468a8b79162224043158d8d16620d7407b84531c52133c2948ef11d4603bc78284550962209c19a867d1156384c45a8a351cf2289c0cc40f381e60e040fc854d0a8503ce16b87af02322bac5778aab0f6a05f429588ff066a04ac0798a9102c6081c2678ef11cca36344968d010972323c0b686ab0f3219445988e130f8a114c33e8a3501aa3a8c34e8d6101de3c141c084550ec223f473c8653145619743328e2915822dd439589510fae3c9c0bb826d17fa34545bc8b11116a386c7188b251cda3a044988ef91e1e3c8c2ba845b06a211bc30d8617159e159c5f08c37039105de08c8aeb0f5e363468087610972323c732845501de3c1407980d51d4615840be852b0566384c16b8aef15561ed447f8335025619f451a892d02da1aac3cc865116621f142298ef1099e2bc434e88fd1cf203440668e2915822dd40cc82cd15221b7451585b90ab20e04275831918b20e5c26e84e7111605ac2218b9702ee067c1b987130d3d0666395895102da))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe21bccd4d18f60fe21bbc16506f202340b383890a9a1a6415b885d15e61f1c55585c3145625f456c83d513ae1e041c788250d920ddc0488231060e26c21c7c00906c61fcc447842086f3059c046816515da1a142478927056e11141a1838906f2153426185270a56006c470839f126e237a1bcc167011a05945768927121215842ac83430712005c1e48663085e069a110c2210eb9086e10d8aec82cf05940b38a2b0aca1a341c0897d007e00dc16e847d1431059e0b28af312fa1a341c08a2b011a0adc2a683d512fa1a3401f803705ba08e445b8a7b14ee170c3a489a113262bbc42e81670eb211fc2f643778e06189a15dcb2502c214ea10dc1d700a2072a0d5ce291c2612c45678d010c1e12343b741a789ce294a0b2c1a7145602340b2832303ce28640c18b3482cb31ec3188d4d08d2384c6c688010196023415b81a714562bcc5fb8aaf036e240459887c5091e39e442f83d3082a109c3418c8f099e3c144be845502ca2d442938aed1a2a3bc45788e290ec20e8c560850516b62bbc6b0888d072e386c08386530c460d5c332838f111225d43998a8f129627ec4fe8c030c05059604682b7034e28ac5798bf7155e0f4c341848f08aa31ec3188d4d08d2384c6c68801019606dc4808b310f8a39e420a84cf1e0a2bbc6b08d6b1de2083c3d48e1b0fda193414a86530e560d5c33283cf011a069c15b8a2b15e62fdc55783d30d06109c4be854d07aa2bbc2a1857716ba0cd42158165123a22244ba8733123e2a3c4a584170392182433c8a85157a06ac3d287cb097e016c546888082cb023415b81a714562bcc5fb8aef0a9a0f4c21385430aee1a0c4be83d5083e10ac20a8b5d184a086c0b2828106ee148424a82fb15da14041af80390382099418887928437399404681a7058e2bcc2678f05056e28ac5fb8aaf07a61a0c213848f12fa15341ea8ef108aa39e463d86311a9a11a47098d8d1002032c0db890116621f146b08d6b041e1ea470d87ed0c9a194c57782950e560d5c33285430ab22d7409b885f083e10ac20a8c8f043634045768d150ec20b3c5cf887916d239b45788e2909623a045298617170e0a0c26e87d71df205ac7938209132a15d4445845b0c820d441bc846f08820aec0288b06879f18d450c8aed020e1d841c788890e66247c1e78417039227441008b82871f345457986bf1456286479785b9091e39e42678f0512fa384c7328e6d1d020e3c3eb8f270b66082477c82830c2e12c468089a910a6152410d877d07b6223c2fa842087a3186c2588616843725f4303848d0db626a4324888b18522c7a107c85f15da345433b41b790be323c63d8d5505a22bb20d3c1b71e5e3a8c5158c7b0c6235342348e131b1a200404682b701961a2c31a8a191a0214040c18aed1a2a0b8408d898707a61d846aa874f16b6323c591821b15de35842828b3110be0fdc5a28e651cf212c470d89230f8a041c22a8e6f12ba186430b87ed0c9a18dc395838f0c360e3477d8659041e3c140d381e6836f023455d86830b060cd44be8a2b056e17bc1c08a7b14e229dc191854d15e60f5457781670eb205941e885ed028629920b3c97d0bde29dc5388a7b007e2bbc1d78167037e06dc3ad8b1f0bfe1ac21eac0030dbe1b840cf809111162b321e8c9a3087e1b0a1bbc75915dd0cb6575897d0db50a5670985b7020d0236575808d0b461694345408d8b2e0232104caf31e0a133c3ba41d1991e33fc5758d4d18f617f425c408d9b1a2bac04682091de2181c0e8829512fa01941c486a915da0ce413585f306ed0a5657984cf1e0a3cbc42f8aeb0c0e25f42478bf91a2a14720e8c21d041104f66a68cff1ac217f45778aeb08662b72046caf104120e2414a8aed032634546a6885f19fe323c63d8d610bfa2bbc340897d1c2618c423480cb06761d3c31f8d8d16621f141c38e1b0fda19342a68ef115d6181c22a832315e63c14267891d1cca248c32b85b9091e243430e8e79111622141e888530e560e6c04683ef09520d5c0f0832d0c1e199430b8b691cda2e1c74087d705063c9c77c8f0f1e4615d422d835108de100c0c9860714ea210c0e8813d07a9100e15d8e2887ab21541ea42958412030c576421d95da2bac16c80e1187a28c43dc87e5113508262cb8e1318f618c46a68469019633fc19d874f0c7e363459887c512fa2bac3038bf91cca114c03280370672214c48688850d163a8c7788d5515de35846b58209191e217c340848f0e36216c14a85fd1c52043c73c86911a2a268470d810709722b04425832308aa19743b586230c2e036c7828ef912a2186c33286590a9e100a104caeb0d162bb4578897d15d628ec303819309ee016416c867d0926144441087950db2099c3a3840b0412087449785d48c931d04324468b8c0e25f43548065006e0ce233ec2c91082261a33bcc7b191e0e8c4464663859e198a333ca67178221e2324c7770ddd10b663d885f070d0f46445842d132a0f4420a8b4a8c4f06dc36646219116190230eca311041183615b817d036517ce57884fb00ae0d1407345ad8ab627aa2cbcaeb10821ee22bec68111e62c021c3cd4d19fe0cec6aa8aeb070e0d4c2be458f80ae1cda2becab710d635342828ab70e8a1c622a5cd4d0a0a041c70d81188a9328c4632453b9a9a2c9440d8a67160e15f2295caf100a22bec22045258d02) (q (ReplayFast.packedGroup 6 0x299c43c86670aa2268c118814113390bc6535866685db384c6a681b71ac235ac08342c98b4e0d0c0c5829b134a1fbc26e84df056e21dc190844505620b6c0d3855b166d0ace1c682a592820b3214dc5a704550616489857c82d305a442d416595da016416c845102fa162c0268499154900b6474899313423044294897d152216ac36a850702ca00b414d884910a217fc21e89ed030a2e5a03bc48f00ba01dc5798a91181e2bba151cbe70fbd089e54082f70f6507ce1c18b8c83c72a44607410d95de2ba441d821b169a200c0af83350ed901de02e8aef0f6a2bb45488ef114561fc432f84fd14ba0bdc49a810d00ee043c0d18af080ef01dc57841a389ae13442d38aed0642128452483f70749043e5768aef133e399454887b50fe23c1c17b8a5d145613f479781e31a022bc422a8e791b1a384c63d863115da345439087990c5620043288b310f8a114c329876102362c4445a89230e560d5c70d8aef0f6a35840b382f115fa1a046088b271cda03943eb82bd072a0d6417486291e4e2ba441d821b169a057c19a85ea80ef07cc02e8aef1522197c49a810d0f6a0bdc52e8aed145613f40b3897d06420bc43408c1100ee017454887b514ba0eac32f8935021a059c15982f70f7a0d0c1f883ed09ce1e7c115407791d20fdc439806903460b9403b810f0d460a8c11341f395e23634576805d15de2a4432f8935021a1d8463d86311a2a1c843da81e31a02046c58888b50f3219445988e131c361fb479784551cf218ac40087c5133e399422986530fe23c1c17b8a5d1ac2059c4be8ef106420bc457e868118222c9c08c8763107607cc0d182a5083e0fda0b3c19502fa059a15fc63115da345439087990ca22cc47098e1b0fda358457789230ae639942b38b191a010aae579832109f6127a13eca9115d604344268c550c8a19ec5c441f38dae2e9c45841a38f6a192c381865510061b5c2ec82c907ea0aac3d989d8830b21f42e3417795d627b451d840a821b2bac4a9887d02190596325827c821f1a8c13388851935017602e8af0809b05f402640e59cf21154176408d836e1ca4576405d80ba247c42c808d152a2bbc4c4864f142e2bcc19087b5152a247c4a48a8507020fd43d940a595d60ce4087405d811a2a44515808d014a0394576819300ba05920b4c1550dd61bcc392416595de1ed42d1897d0d0230442f78a7702ca28e42d5816916a905961bf817702c905a652186d681cb023402e8aed0c2205c202ec08d014a1a04608897d15da04ec2d0848f02e21ca43408aef03261ed41598a91145601742b280e507da261202ecaf30a522aac2d587e11472141c38e89610caa1e744ec805d0df905963f48c6682772bac0b28166821b2bac19c816681cb064c1a183890b42118c3f784dd09be155c23b854503462bfa071c487043502960718aeb0c0e0234426897d014a01965758607109a22e40328338814b191405240e3821a123c73c8d8d1e5e02340718af301ca04340468a9101c62bcc5158aef0f6a2aac09d868312fa30440b483350de22d5433c88850392232c4e68bfd03e6242a0b4caed02fa16945ae413b95da05f42d283d281cb1a2c31a8d010d7e291c22a8e651c2631ec3188aed1a2a1c843cc862b10021d8408d8b1112022cc43e284530ca62bcc3fa8ea3145e133c782817d15de22d43da8aab12461cac4a8838d0cca3a8c22a8e651c2631ec31887210f321d8408d8b1112022cc445a89230e5625447148d6115de3c14579885b0d02264c608872d01ca016437585e281cb323c57e84710ed62504589861b0c2e2b3c535816916aa0cd43748185057e28d2071caed02fa123c1c0808d0aca0c8427d8a9107a2123c0868aed0aca05f42d2898507a6169457684fb0aca05f41c080e301ca19b42a183a70742215409d815704360e7a1e8c3f712fa216c3408c1112aa2aa42f78c030cd60b9453d8a770e1a014413282810ac60cd437888b085e32bb402c82d913e623aa03bc02f14c601da0b3c84715d50596303879b00ca191419c410d811a04340b88aec821b12f43bf87810d7902365768af102ce39e422a8c7b0c6235342348e130842363440080cb082e05942d18d150e421d3c59887c50d0225f47148ac11aaa02343b087f50b1a166431a840d14560adc1c0854d07aa043420b816512fa17bc42d840d02ce168c31a808d02fa16642c687f507021594190887307d20b9417889e513be29ec2c483350ac60772178c41702ce05943fa808d081a0e0442d856512fa05f419083e910e60b942f785990b1a14b453d8a7714f214342178b48821b0f44579817d00b2033c16c855d11e20434178839d03ba23841f0815f0aee0bec18a85df140a19aa1e8c3a30a0a0e5c3298e1b15e6133c782885f1e5e3a8c5778d611ad619dc083862312a20e34332882f0d1639943b58d0112820f445b7442f866a0772210c1650b46105c4be868d1456100c4eb88d6882f16940b244038f0228621fcc4fb0ec62cbc028867082cf059c28b43cf8c3231321e4c4d906ef326461541678b4a0596578816502ce0ddc1e48aed16720e242a68a2b011a0adc247856503ce11142f9832117e219b4135808715b20b74450823510fa0144320837b12210f261bb846303cd0dde578837715dd0e3e0de8bd6847b3404258406395e628ac367887d0c82067c0318495047a) (ReplayFast.packedGroup 6 0x1e0c1eb880f03d9046622e86491889038e22a8e791e0e25f4303861d17f2305c7328ae90c2e199414189411e4e0cdc1ac82e90aea3c8c7878ef11df1033e51d887d0a7d02364c68852805f2bc4017808d071500be0178aec809b247c5e6402f809a13dc046818b12fa0adc0178451130e033c16c805909ae1a0c4518a8d16e62bcc0aa815f010e2aac577402f805e038c3b08d6100ee133c73c808d00ba149422a8e651c26363463d86311a9a032c0db8901166234541d1855f12461cac23488010f8a114c3298ea312a20e34782866516b6083c083876b12823c9c19b835905d215d41048ef11df1021e5798a2b192a177c2ee89fb0e0e22cc1378c2a805f25f404680e30a4a17bc1c283f711d228ac02684f703160c8401785910b3a135c60a8039023a021c1488aef1de201342ce85911cf2023402e852508aa39947098d8d18f618c403b8d4d019606dc4808b310ec234541d1855f12461cac23488010f8a114c3298ea312a20e347148e1b1c62133c47489a1056e0aa41678d6105ee083c08c8b250c2e257420040878ac6049c448402f864239e4046805d0a4a11547328e131b1a31ec31880771a9a032c0db890116621d844be8681007e038c68a83a30abe248c395846910021f1422986531d4625441c68b5b099e23a44d083f70bde00dc02684f703160adc1158583056200bc19a82db15de358410781070ed6059419083850d0228ac27b84d309920d040bd826100be298c0438547017e126c183866f07de086c0e5826500b60a0427c87a50c920ce410f826682cb0c7402d8ef10f4a3be432c820d0c3e186c30b811914ea0bdc05f8553126d049e24d855b16f5038e5778af3064202342928e6512fa17bc1c283f711d201dc515804d1d46363407184d7182a0c746b0811d02ca13442c88af309ee070c0d181270ab60dc20b2cd4d036e35ac2ce85911e0e2bcc7098c7b0c6211a440080cb12022cc43e284531c522b0442f84f70ec234540d183a30cee156c2af810716f639b42438f1b05d5038e73c808d00ba149422a8e651b1a38a403b8e1318f618c46a680cb036e24045988ac1056e35846b583e50e5611a440087c508a6194c7518951071a01342c182db15e60c8427b83f7045600bc0c582b11e0e25f42f7838510be28ac3b08d15074619dc2af81071cda1dac74089410cd2059457983211e0e062c02f8a63017e3bc40cd8f1b01c62cba0b2c7b102f616fc1308c59007223d426f8ef1040e222c17b8617033e06aa08ec11d06e902360468af082c73c1c4a08ef101dd02365768077056e01340c585a7130e01742478e79145636347098c7b0c6235342348801019602344808b310f8a0a6c2158427083e105443b8761059e0b6c5778d611de2267c6b58e65058e115422982f70ca6058c27b832105920dd41b44163841e1ea4491872b06ae3534579820f0b72133c782848f133e11547328e791c26041c7368e8101ca1f5c1068f0f1df20a0c30b8d150233384c7148acf0c1e35dc6bc88170b5e25f425881ab1a02187442982f4809b123c57880771b1a017457687611a9a31ec3188d150e42355408c868b1a02046c2af80cb0e9e2cc47098e1b0fda11a440087c50c9a3a8c797804d099e0acc0678b230d1e39941c2892302ca3c147788162809b01dc6c6805d15da1d846a68c7b0c6234543908d5502321a2c680811b0abe032c3a78b311c26386c3f6846910021f1432686911cf22d6c7518ad903063cbc5798f0703761144067804d0b163584591868f07fa2c3c1c2829515721cac08382a0856739e47098e1b1d46323c29283791cca188c2db8e6d08aa25447408ef105ad0a8659789510ed60aca0ddcf0715da1d846a68c7b0c6234543908d550236157c065874f1662384c70d87ed08d220043e2864d0d2239e45ad8ea3191e217c2928b4515ba38a40838e650ed615cc3118e6d08aa254419e838d159e0a94533816115d10466578805d00ee2bb4577899f056e2b640c1887705b2123c22a8d8d0ec2353463d86311a2a1c846aa83a30abe384c065874f166239944918e790e5611a440087c508a61a446478d6110be223479781bb099e0bb47368e8101ca0e3408c845f1a0212c430b8283059a294432c411980ba01dc5768aef133e0adc56c818310ee0b6424784551b1a1d846a68c7b0c6234543908d550746157c70980cb0e9e2cc4732846910021f142298691191e358442f888d03760bb42678e1b0fda3cbc08c805d00ee2bb4577899f056e2b640c1887705b2123c22a8d8d0ec2353463d86311a2a1c846aa83a30abe384c065874f166239944918e790e5611a440087c508a61a446478d6110be22340dd82ed1cda03941c68e81099e18d479789e30d5a3bc431d839506a20ba43148f270c723be41418617096234042a4877d054104667828ef1023106ee02e807715da0adc56c818310ee0b643408aef066a18d4579848f1b1a35343b08c7b0c6234543908d551ac235ac647885f07462234709855f1c36267c22a80cb0e9e2cc473289231cf21cac5158ef108d220043e284530d220d5c1bf81af08560a243d284151e0e11143f6897d17ce0b6c1678f2f0376152c2a983d510750dfe576848f088a267c4be8be705b60b3c5158f2f0852104c2c981bb95e60c847328e13020e0d9c736837501ca06ea1bac3ed06ea18844ca42f794d6))) (q (ReplayFast.packedGroup 6 0xe3474081f703ea16fc57781f909ee1a04647897d03f60c842f9841d06ce00e439b896300b623e4189888b060620d44a6819f122e183c6808ae90772185c1418163140e1fc42dc8961036104ae5798f05099e281c3f88665126624d45458a87024e3404258861705062504793833706b20ba42ba82091de23be2093c5b90c3a04640a6805b1482061438340e380ba115473c8e131c5231ec3188d4d01962bb468a87210e9e36345988ac11cca355400b8d611ad60f9439584690c7e1f1422986530246041c73680e5071a3a040fb81f50b7e2bbc0fc84f710be074430b8283024e2bac0678d15002e2bbc42f8d6103a22bb40fb81f50b7e07e427b805d088a0524190841d06ce00e402d811901c5049e09383f70149048e68a8aed10be19da08ec55f0ec20e1a08ac0e10ec212c2073c761107d038673c8a14813317cc4b1405d802e07ec0fc8aef155a24ac53e402f95d22cbc0b0886b0c29005e0178017091e05c4576401795e2017401780171456100c2cb89d7091e1a344be836311ae2b640c186350a022bb4070805901322bbc4538be915e615dc44a835b04361122070c05d005e005c51584030b2e275c2478c7b0c6235340658aed1a2a1c843a78d550ec21f4c680811b093a323c42f83311c2611a431f87c50d1a25f41b189711c522b041cb86911c3638c473c842311ae2b640c18f2f17ce1154577899f114e2fa432f8e6515e63c1c2bb892317e21cac6b082bb1cda03941c6832115da28ac77887d70cd20e541ac82e90c523c9c78e83f91376236206dc951071a3bc401b406395da05f416c8059088a0c8450c87a713e620ac223404d9cde39e4491872b01b500a6329812a802f00bc02e804d15de2aac3e38a81002e229c49a8a87003725f4346803f0012189435d80290d9d005e578804d15da00bc02e80170f76143c0b8401795da0134017805d15de1f1c55588a7150224cc49a80e701c22bb4017805d009a2bbc55587c71502229c499893501ce21a4549896103261a3442e873b056e1e8400b82c7088a0d0c27b83210d8e0da401c8baf05ca25e43fe83f10cde0e7c24d84890ade050400d817904e2048a00bc44515561f1c5408a87114e258449a893300ee0d0c27b868d12fa0024515862500c6290400b88390e12279c08a8ac308f60bec3c1852106ed039e575832d0c0e210451d89bf1371036e5c386170c320e340cd404d95da00bc026848f02e10136578805d005e2bb45798aef03260134073805908a221a45b9839315da13c42ae84d709a613241cf817b03e63162048caed09e20c841a1844c809b00bc02e8aef10d239e4048804d08aa384c63d863115da345439087990c5635343a7863f1aaa039c3b083a3093a1f1473284530ca638a44be868d007e3a8c42f8c8f0f8e01dc783885b0d761a1424189a10da6189470d8923107238c439580db12a23bc41c687d7041a3c3c77c876b164a0e4458683dd187d0246017805d15de21a422283430d1a039c15b885d15e60c8457684f106d20d7c2f9803900b61e941be8af306421f1c4be8a2b012224cc43e8a890da2232c5c0889081230df42228af306421f1c4be8a2b0d120244131873d1856236c44288d881232bcc135893508da258c33a86d1012222845f640e78b2e00ba070c0e105b20adc4f34085935605741974077951628dc3ab40379df2196416682bd099e0e547838084805f01740178aeb12fa033c0468077006e2bc203bc63515b21874128877d0eee152434389710496097c5778555154615f201bc037168e25f4576807708a2055416c805902be2bbc0738af31556135c2b682fb010d01de0178cff18f6345457684f7006e169c751805d091e39e46c68e130c6201dc6a684691002032c19d874f16621f145758c8f10be10b47148e1b1582193471886910a26188c4a8838d15de35840268677097239943b5861708aa186c77d865906da0fdc26b80a506420472073caed168e06642798866806f00bc57580e7006e0874345403781ce00bc57580cf15da030c0c986810cfa00da073c02f15d6017434080e70c6a1874128808d0a922a2444789a10afa2a1c32f8aee81cf2bc403b80e715e6133c7828aed1a2a123c6c68c7b0c623534065802f19fe0cec3a78b31191e10b47098e1b0fda11a440087c50c9a1a4442f8e7900ba2bbc6b0813d16d2188c0a48ea312a207441c6895d0cca250479383370a4a0d6473282e908aa185c2ba861b02c9066e14182a482cb3bec104414989ee0d0c22280a595e62aac3408aeb019e25f451d86070c3a24342dc8649023202343ca85550cfe05243be8613135a029411c82fb1226212c2be8521087a2a1c58f81ed03de0a1a01bc0370149039e578805d00ee00bc7098d8d191e33fc63d842d1c36123c3188d4d01960cec3a78b310fda217c68a813d16d2188c6b08aef08d220043e2864d0d2239e40b28e1300ee00bc6c68c8f19fe31ec2168e1b091e18c46a680cb06761d3c59887ed10be345409e8b690c4611a440087c50c9a1a4473c8d6115de2bac57681d1170e0e347378e81068613c4073805b0642111401c8369019e017408c80e282cb3a8c0e8895d024f0c8408e84551d4625441c68f07128214947328372823b2bbc3408aeb019e25f451d86070c3a216c1fb85b9023202343ca803700b619fc37386ed014a05345b1884b13ca) (q (ReplayFast.packedGroup 6 0x1154395401b8012006c57981e315dd006e00d8009002e25f454881fb14fe24d4032844506fa0c8452e83df00c226145778c0f09de2bb454881fb14ba0c8416380990b4e2bb41d5818b07e20fb452581a7059e077200dc009002e07ec5dc400995e2002400b81fb03f22b82004c01b0012017400b81fb005e005c577801b051e07dc14c81f5001216fc01b801b002e07dc0fa85bf051e002414c815502be2bbc014403782aa057c57684f700b211444be8749151a2dcc3c38086805f2b64515859708061dfc1b18c77140e0df40318af280532bb402c845112fa02445798aab010e0bec2b6401b95da002402c805d08a211547328e1318f618c46a6846901963454390874f0c7e355473c80171b1a07e40fa81f705b22cc46b087c51ad6114c329801b1e5e18d451585010fca0e74478802915d634043b0855d03aa19bc08d855f161e248c395802f006e14041be87390826164c2cf899511162eb43208265119e23ea01bcea3020e1dac06d402f80ba2bb4004801703ea07dc00d802915d60b6402c8a2b0fca18d4280839d0cde0bcc0af845112fa07ec20d85150d06037449d8969131e0c6437980a8805328ac3f280590d161ce43cb87db083a2bca00dcaed002e2bbc00481f703ea07ec061886715e62aac0b44009802e002414e8009002e14bc02e84551cca384c63d86311a9a11a40658aed1a2a1c843a7863f1aaa39e46c68b311ac21f146b5812308a61ea43298e1b12461fb4395801b0ec200a4797802f00ba00244be802917ce18d42808f2f15da345422a8e791cca384c63d86311a9a11a406587210e9e18fc6c68b310f8a114c3298d55002e35846b581230f52386c491872b00361d84577852f020e00dc2098445051a0a5c5a68aef0a5e2bb40fd83210be6158c39b839f044e26543888301133900de5798f05099e1f6c11e804c805f1a2c68082b3099e06ea014c05d08aa39e463d86311a9a032c5768d150e421d3c6c68b311c2639946aa80171ac235ac09187a912461cac234863f0f8a114c32980090b4e3a8c4a8838d020e1dac4be8681007e07dc0fa85bf1c36006c3b08aef052e0a3429781fb12d20fdc2418149134225f45f38aed09ee2d340fb81f50b7e2bbc34081fb06420c742b1836700b6015c1cf898b0e6e089c17288f915162a1c4d987830605006e6c6885f191e399402e8e1318f62bac09e8b271cda03941c6801b15d6023406780171ac22bbc0fb81f51b1a14bc42f805d1cf207ec2d385bf1d4607443b580e11df619641b68aab10da2a0449a8a87024d006e00d868a8013005c0fc80090052165c57780171456100c4eb8c770d0225f41b1897115b2060c5f386350a0207ec4538a7d15e615dc4398061145607d439c815c805300247978e2900ba11547328e1318f618c46a6846901962bb468a87210e9e18fc6aa8e79002e36340fc8b3115de35843e28ac11ad6048c22983e5020e194c3958e6d01ca0e3403b805d08aa39e46a68aed18f618c468a87211aaa005c6b08d6b1c5236347328e1301961d3c5988ac107ca1cac09181071cda0394234863f0f8a114c32987a915de07dc0fa81f9001218d4797801b0ec2029439c844508aa35345768c7b0c6234543908d551ad638a473280cb0e9e2cc456083e50e5611a431f87c508a6194c1c68123020e39b47408501064217cc144803904c2000477880370506185c258802f1a0200a408c8f06814b2bcc78284cf140e01342a4823c80ef3a8c345876b15d6340408a82b48037005c0fa81f70e72111457781f90c6a140434081fb15d6029406787270c3a02342a482890cb6094453e888f13660f72004c01703f2038c004801703f62bbc00d8aef001204ac00b80e3064221744be868115da07ec0c984f714561d241fb8be7051e07d40fb8b4d0ac616fc1cf898b0ff613943d982e500b608443d283c880372bcc55588a7150224d4543801a8013005c0fc801715de04ac0718a2b10ba0d0c2228aed03f6064c03b84f70d0225f4147815d15e62aac45380090fe224cc49a8961150e0b743d082390e121be402d8a5f19160d7c33c8bce82bb0a3c5a6885d06fa11143408aed12fa0c842f9841d0ac60d9c39b805b073e000434487a50f660f2439e85548257165c071c05d1cf236347098d4d15da31ec3188d150e42355400b8d611ad6048c083812b1d461dac071876103ee07d42df84551c52032c3a78b31158239941f2872b08d218fc3e284530ca639b4072838d15de07e4340897d03f60fdc241803f029201744be8be71cf2384c6a68aed18f618c468a87211aaa005c6b08d6b0246041c3b5876108aa38a4065874f16622b0473283e50e5611a431f87c508a6194c73680e5071a13dc0fb81f50b7e28ac57781f906420c7401c87d91de21cdc77c88f90cb2222c4a6819f1a022ba4258820d01c2187a0a4caf31e0a133c3f8866512823c9c5458a87066e049c1ac8d0105d212c42ba80e102c904ae0718a2b15da1d8402e84551cf2384c7148c7b0c6235340658d150e421d3c6c68b31158239946aa80171ac235ac1f2872b08d218fc3e284530ca6048c0838e6d01ca0e3474081f703ea16fc57781f903f604ac02e837d088a2bb43b084551cf2384c7148c7b0c6235340658d150e421d3c6c68b31158239946aa80171ac235ac1f2872b08d218fc3e284530ca6048c0838e6d01ca) (ReplayFast.packedGroup 6 0x1d9c194802f006d018668a80111a9a0cac00582f906ba36343a787d305c1013e19580a50e9e2cc46c687d315d634043b080c2806f2bc42288c8f1a0205b46a6842300aa00ac0048ba51a2a2de40868681121e36344b48a690f6e2174360883280632bb42bb8aad15562bcc578832100d21ecc02a802b133e2aa422a8e651d4638a473c8f07010a00c402a8aab001200440478af115e613ec2bb8aad064201a43d983ef03c22aa45d28b2f00a20d84027837b15b228ac0438037191e04443f288228063038c004801115e613ec1908e1305722b045ba8e3d14ce210c1a78a4902a20aac08980ad0162268c0e580610061021e67f8d010f1e152433a85b4806f34540528d4d16f204346c6868d006d021622a8e7917a619747148a270052038c4a88b2f011a299c09e881f161501f673c808700520d5c22a80e312a202140468167027901565768aad15562bcc2f98af109f6002415c80d5088a0c842bb837d0f6601a402a8a2d013e15dc5568aab15e62bc4222837d0be6002400882b9003a00940d580ad016601f419f8737134501f603e8011057203543e78297134501f62bb8aab155a0df4578801d004a06ac058844515e60c843d9812f095a05440048367023e01f40e7409f838e0cfc50487e50e6e06bc62885930b3e0b3c1f683f1073e2bfc028823a80fb035416782db08f210c202ac577155a2aac5798af1064211141be85f309f6002400882b901aa2bac0be8055003a009452481ab034607dc03e87cf051a027a02acaeb02fa15dc5568aab15e62bc4190844506fa13ec0e88aab00122ab45798af1064211141be87b30aee01a427d81c707be055c39c805503ae2bac15c80ff00de099402284351285075e02e8051073d0746155821b1139071e1b380391229070e39c87ce83772bcc0a884fb00b20aac05881c6813304f4046c9410cd2023404c8358836f29a45558af30e22103c3d941b1864e283c22b875083572bcc5f88c610555069e02281d700c9068e0a080b31345066e00881f50b99020639b8080833302bc116418f8b220b2a013c02714620e7c60588c283172bcc27884671199061e57984f10012033406884eb12c623320c1ca97061d030e5bc80c282f7038409e41798bee18ac2d88d4d019505c60c18ad880572bc45558af3005613ec576402b94ee05ec015842316c2243a015c57715562bcc1908009002205e40bd802b14ee05c40048aeb011e061c215868e830f002402282c50316020a0b8caab02f22bac0b88aad14da15dc0c78265001200441628af30642129c18b84b50a6a146c0c3418b92fe10442f74083820a012401a83608057002457582c515e629240a080830a3214cc25d866d006202bc01581b2830f27b4047856a82f705c45558aad0aee061c0c5819915562bcc0bc8aeb0aee061c0c5800900220b14190808302f62bb20ccc18f07020c5a0c7c171155a15dc298823483172bcc1908038830f11141fb4185811e0e042a68700810707fc004808314921464450417b82f22bac2bb8aab001205f41628af3064205ec5248705008619b20bdc57715562ab40b88af3064209940bd85310cda1ecc02b81de82f70e0418b4179870205e43548aab06462bca0bcc009002229b453b8ba5173a05ec0bc8a77147d05ee33a87e30012023c15c81f9112e0ea41db4179801216940bc8a09114905e6004880515d905de21a889682e300240088089155a15dc1c08b1d03f2153449e40e397a6038a008c01115d905a607280dc82cf384c070411985f6017204cc2e9023202620b2c7c30279058e5bc810c82c31a7447e415d92fa25320aaca351c262c2c3b38e2882932bcc2778584827b39e422a8b04827705b4387409387e6024a095c08f0d4a15441dd4127923e2c6a091c2b70316218c2c1411d961603d4307411b9e0a03ba08ccef10ebd03be4a08ef1099e03ba005c32b00150456791820a819f05f4067410f8cda079a086ca1d020f20243d440f594d6299c41a40e7879e0242071c72b0cba254406e40919de2133c31d883d012103864d38a6081b73bc426780da81bb1f5c31d8091811a024407a40db8c7620f4046809110f5033e0ca8beb15d5030e50e83488153063c2b48e1d05f90296576869b11a90266794892081233c9c490408d9e5e0e52043c4530c6d01de2398e6e809b013408e40658c1a2baa031c88d15d9006e4e7801a80bb2444578404d89560b44576403795b228ac4be84030efe235a016c467005900be3568812805b055c0fa8186803709741278a54802f2bb468a80e680132bc45778009002e07e44cf4009803600245768171091d006e00b81f900122a4400d8aeb0c0e21343a5817704f9006e00d801703f600245488a8117723bc4577810f0f0d006e00b81f9003600b4576800902ce2a4400b81fb005e0b645778399006e2bb40b382d9073207ec5778a9108a20c843378226806f2bac3038a3b0e9621342e4860503b614e4442859b0c8d00be004897d02762bb40c0801b09ee123c7328e1318f618c45768d150e421e6431583a3191e217c25589010c7e00243e487c508a62bbc0f18f070d02304408687611de23a8c73c817108aa363432988b50cba386c15f8a2f0d76216c29e872b13422a8c4a887d7041a3c3c77c876b005e11c41c8857d1a0100be5928e311c5100b65798681001228ac01640299cf2)))) (q (q (ReplayFast.packedGroup 6 0x9b40fa87c701d2306400487790c020ae411788410b8902be00d86ae810b00dc00586f709ee399415c8085015e002c00886f709ee0ae40478225003607ec04f8a8100ea00e405882cf05b6072c02d80550efa1aca058c00b09ee0732057c1af00220ae4049808f010e072c02d809d098e03aa04ec77d0d65024e04e80971345021e0518ad680ab004415c808f15d603ac0a084df09ba08b40b5827700a902166b0800b09ee004415c808f044a006c04281fb013e0a2c03a80390399021601b84551cf22f4c6c68011132e3534647869b0196122c59889230052002c14f8ea312a20e3401b80110572002c13480cd010a023c45085530aa20a7c7518d8d132e3534647869b0196122c598892300522544112801b010e004415c84ed011e228454980cd0dee09a41128f051e0e05444b1889f09d616fc18f888b0f162afc0a18c57046e288c057817302de073c48688c7066a21d435c408781de04f400882b913020b3c16d887916161d9c714408589ee2bcc0a8832112c6129426a80ad1345002e01b80110572023c11289971a9a36346248021003a006c5768d1506562cbc00588a115263bc404280c701aa323c75180a51502267c541892b00f21f347328933009e39e4393845515d634040be8b791c2626046b0810d0f8a248c1488b0f17a600a4071860f0cba254478380e1027a036a042c011011e0ae400588a115262bb4112801b150602140be8aeb145a3192042c0371b1a00446a68d15065631240058aed11ca1cd43a78b310572023c112801b11422a4c5418079010e3bc42a9855100420074597899709da0ab41e082cf05b6323c6b0875310f22adc321899f125631947328e791a0211545bc8e1317a62c3c491860f005203841ab80e51d02037478380911c5213fa005c0110572023c112801b03f6021c0088aed0016064402b82b9011e00e404281cb0a0218d2043ca931501002e01b80111a9a345419589971ac2122c0058d8d16620d740fd8021003a2cbc57682b9011e0894140801b1de2027c01c8983010a024c04381cf066a0b6464780a5140e143c4cf870f1cf2399455b80f71c2611544918bd30a9218d43958aeb06ae241c4ec85ed0caa27940aa8f0502d1024e576809302fa06543548aea812700dc008873715da2bcc27d81510636023c15c89830946031405e8f071de2353468a832b132e3584245800b1b1a2cc41ae81fb0042007459782250036162c6478a81014a267c53e84970e1e39944958435156e384c4918e791d46190c049409f83f62a4c540409388aa038a043c17d15d628b46328a06806f00dc5764085813a025c1164075812e01a404e8c19045901a60088008806f00243e38011011e0ae400d8037183200e4450806915d605040be822d013a0a3c0e740698f8e217415c80391142006c14c8a07051e24cc49a86b700ea1bbc3ad806880eb2fcc02d824280d3050c2e04037806e1f1c00d806915e60c843e3800900220ae401b808f02a213ec63c8983094600dc3e38c7915e624d449980090022023c0a882b905ba228414781f715b2258c02b891880d32bcc2b28a7c80ab1f9c38840398146066201bcaf3064200240088af302a213ec24f808f0f8e006c60c82b91305006e01c8037003624cc49a82dd15b1006e01b805500722aac579801b15da1a6457884fb0012023c1908ba50aee19d403489650e7e00bc0cd8aea80d3002400882b915e6260c0a882aa806f2bb45558af30012006c01c80690aee2bc4190818b011e00dc02a84fb005e1d22034caab00122bcc01c807500aa006c5788321154e2a8c5d289cb10ba01a434c86bb145609a439f877b02fe0674192883704a6094457688d90076015c43e804700861fec1e5848508b101a60688aeb0086253c57640399556002455680550056267c008857715e63c1c00d8d4d1b1a00e473280691de20e1422a8ea315e20c847148e790c6a15245768d150a022bac68082e114660cac3b0874f00f2323c59880f716f2043451380e31e363c7425b83f7074901a602a897d0bdd00e601c8aec80c325f4151885a807315dc5558af315e20c8402a801b09de062c01c84d1181200bc42d403980aa2aac004808f15e6006c2bb8af10642062c0c984ef05722a8c01c805100ae263c01b802f073e19840db8b9108ca07f42c381490382222c1538abf0d3a280c35d8baf0296101a01ccaf307ee0c7201bc00905722bcc604803703ee258a018c3ab026613d2017c423182a1fec3ec8039131e224200dcaed155615dc578801b006200bc1a08af30642061c0c585bf0012135c5ed403189a60522017c0550aee2ab45788aab15e60c8400d818b0b7e0024047803106820d1c39b8037030e064c4c7809300c215dc5788aab15e60c84015801b031616fc017865f126609ac39d406195d6063c4748c030fbe1a4c1f683f1098a04841b882ae806f00240088af302a20aac05680b3046d00c615c8008805f0154534897d0bdd006e00d897d17cd006e004801b15562bcc5568af1064200242bb8aed1a2a004427d8d4d009e323c22885f100b22aa41b08111145606ec59687e51045006e00d806101ed006e7788aad00aa00ac4cf84551cf239945e98ea31c522bc455580091e0e19740188423069a38f443f80111c2618d45608b750052038c4a88f1b1e3a132c0468a0b003604f452d8b0b0a46) (q (ReplayFast.packedGroup 6 0x22e004808f073e09941db8273025101265158033126a24cc7518069123e00244d784551cf238a45788d4d1cca0e140188a1914421f9419c82dd1a2a34041708d8d06561d3c03c8b3101ee2f4c024886b15de358400d870f156e289c0148951071a022c1f98aeb0fca002404782b900d207ec0fa8c19184608b41da897f087610e4139827b00ce2c744458b1500ca07644f5812706e204c41f381090835022e0648c8f16f22c3c307816701150126019893512660b746c680691a9a0cac03c874f166203dc004833915d6069c6808ea3123e26bc22a8e791c522bc47328385028e07ec5778d610036002c3878c1904ca22a42028e13111603f4778873715823c6c13483e50aaa038c1008048828f39e448f84551cca36340348d4d065601e43a78b3101ee2f4c0198ea3001226bc7148af1006203247788c8f165e19745bc8a1d020e289c01480e312a23c1c048813d15de002c4218b0b1c261d9a0a2c00900162bba045c13d011302340488f068093315c4e3403380122bc414f80d5145601240048af1053e28ac50c80330efa1ddc1b1403380122bc414f803315d6069c0444049943222944998935067e0d1439b8a1a807b00f4024810481132bc42228009086a10a4577800b04ca0e7c18a8a0d183d00ce004891f088a03541c2843500d226bc04782b900460fcc2048c2501162bbc549801b150200cc0fd81af134602242cf8067163a0f9c2bd83190afe0c2c1ff4137866a217462840898012022411b807300ce151a099c01b07b62a0206dc0db1e0e0232018c03115d903e638880f9092d04be32a85e6822707e4089412d9456166c55f412984f6019c3f38547089e2bc2089c1fb023e29f2079c0f9112d00c60188ad90ec22bac079877d0eee1ac2079c02b0012035403482b90ec22bac094808f086a04b43be877706c62bbc00d81c5022629f4549859f0b2610940fd80f3076d04b601887610d522baa094c03100561d845758a2d14321df43bb886f12d62bba08fc01b15dd03ce03680f282171dec16080c881d7232c12389c680671f1c05780330e2103762a68381076d032615c894680631d84575891d023e0e143b08aeb1a52349c0f281eb1892312c499893500120ce41cf808f146220a428081290062037408f8009126a1d845758933067220a428080eb070a312c624839f032634a469381e503d625fc21c843b021604ac46e82db0192053c1368af106660d041a383eb172103263b08aeb146224d4499833906c61bdc12086b30c0225a4169805b118a108c3398a0116c500c606e811f001224d43b08aeb12660ce441483851462064c6948d2703ca07ac064897f087210ec085812b05b604b4097856f00622bc2097caf30c922bba096c3630dee090435989690e2a016c2118c32819300241c2876115d628c40478c4b18920e7c49a8933067234a44ca87111116270c55f86b50e82166c46383630dee0b4c50082d50192016c1fd4129932a0edc388888b0aa2154c17188d10d6a1d042cd83630dee0b4c359805b17522bc4093c4431181042e280876115d628c449a8933067234a469381e503d6222c46183650e621e4435a8363138e29bc123841905a6057c4e98bc715e615bc08540dd823e00ac1c280eb00120354577801b123e3124625808f073e10d41db8a9301ba306208fc00915de2bc414f876115d634a469381270d3a047c32f896512ce09244d0825b150e1182093c0eb0ec22bac6248c4b02262474047839f0a9a0e043f183b6823f1a746248c4b12ee259c4bf81848227006c53e802d17b103fe541811081d703ac07f84230b4e243a07fc0eb08462bc42d384d10b3a16443b08aeb1a52349c0f281eb1892312c1c2891f126624d407f80090672110c047839f15fe154457783b712fe31bc3e58741142219242ad8af281d72bc407585a70b461d8457582fb01fe0c8418a8af305a627ec0888a7d1506177c2f08a8b150e081452385e512521bdc124411180362bba07fc59d0b221d845758d291a4e07940f58c4918960e1448f800906420c54047812b073e2bcc169888b158a27ec5168711138e25fc3c8890c81d7169c09384cd09ae13442ce85910ec22bac5188d291a4e07940f5835f06d2016c0dc80eb070a24cc49a800906722bbc0958bf30c92222c06f8741094a0b4c50589c681d7169c4be85ee81d32bc4228856c81bb02bc5ec408189d6263c04040c5828e051409540c389ce173a05ec7a9156e060c2fe400d801a00545c840b5866a217447f40b38d3a1a64430402b816e02d40598a8f15b220b4577802b13b902de004880515d902d6004801103f20ae41c4854d135e10d40478c5d02ee050c1db888b00da03e413280b7001202f45768af10012004406a85a5057202d42ed81f918ba15341c48435011e0edc036817701f2099401a806f088a070c5de87f5078e0d8205ec80515d902de4a1804515d60efc31e82c1075a1b044a640b5801200444d78143077d02ce578829f001102c61108aee80f702d4096813715fd00b600d8be8801f003c5758d8d001207d403d80af15dd003e57681f51b1a2bbc3e3801b031a003c009826d147602c453e800915e624d449986a106c600dc0ab84fb0d6e220c60986010612258c01685bd00b6156c2b783cd0286172c0c481cb016e07a4094839f138a1f9c3058c1e8163363461783bd1476) (ReplayFast.packedGroup 6 0x1ee0d4850b049e095c3ff89cf03610196575866b00c901d600480cf019100ae01580750012050c4d7402b80562a3c5b2406d91422e8a015caf1070201d400489af028600ac53d8a73011500ae03d800900ea26bc0a1854d011e24fc15c81f9070200ac4bf8aed1456033c3fa87e314e229dc2a489c30fa22bac4458acd00062d3410d80b1013d00ae03a80090572023c112854d127e26bc01581f90702225c1db808100da0994340808700f600ac3458aea811728ac3f188bf1385021e445814300f601d431a8a2b02e21c6c28083a9078a09645a6821b15de29c45368a8b049e0cd40af89650bda26844068b0080f70024034854d15de01ec42e87c70036023c34c802b064626bc49f8af302861b0c4be80870dde28ac414896711ae29c42fd83af08d62722043c07b0d3225f4015803f09020b72042caef0caa1a9c2f4407b95da01a42d180b703f2064c00488610166034406684e9135e050c03d891f15e213dc2d484db147a246c2f7407b95da01a4042800908aa07e415c8233011e15340438f0515e6168c430819311fe0b6c03d80b7016639e41588ea3006236346478d4d1ac22bbc7328ef1099e022c4da826d03362bac67f8a2d02da1c3c049897f08762f840768e1305e202f47148ca3060e1d9c06b8b0b06c604f43be85fb0ebe34543b7811481272bb403481f90012168c2a6819315de022c4da819b15d628b40438af305723174119808f135e02d400d80dd11320ea41cf888b14e6000c1e286790caa20542f4408b95da168c03481f9001202dc059854d07022bc427b89af02860ae462e834107360c643c58a710bde1f8c61088e7184a071a043c5a315da07e40048861019a0344087408595da02dc0fc85a300120584430408181e60eda03dcaed110e002203ac01100110156004829f15e100e6385810480670b140c084f916a5009e08d8af2804b028c04b81ca801f24ac0074021834e2baa007caf100aa01240078aef0036247c00482b9011e07ec03a8027006600dc6c68997004a008427b8193126a24cc7518069135e399403d8a93045a00e44c182791e363bc47098ab100d235346b0862f00362bc427b819308aa39e47148031066a0b644ec85ed191e1954284869b14ea032c2458b3106ba03dc5e9865d15822dd401489511a2a1cd43878ab70ece2c2c09e883d041a0ce43af874d17e501ee02a8aef003600240fd8069135e2a0202ac00f15de2bc40348009057201240c989af0036023c1178a93038a009c27b80090d2e01a404782b9010e024c0e5805b0139009e0078aef123e2bc401b8d8d0036265c0248193126601a400489af057235341c28d011126384c6b080cb02f2122c4008b3101ee01ec00482b915de2bc40348aeb03a60194021801b09ee064c4d7808f03f607dc0788075063230641168271004e2bcc3f881cd05b6015203dc13901920714647814f02da1c3c55b8084804f09c404782b900d2260c577801b00ea258c522856f00aa2972007c0690012023c15c80ab004e340444980691a9a032c315891f00122bac0d3839f0092384c0c78193006624cc75189af011e0ae422a8e791c522bc47328385001e247c57581a7073e063c57884f70326023c1c281f503ee085407885bf076e0c64202808b08722f041398067018602fa007c22f02723bc42a8807b0026003c2de880115e63c14050826f10d609cc033811115de358407e80af09160f9c0648b3105f6323c07b8ac102da2f4c387865d156e0f94014852112a203bc0aa813c80f7002415c8069011e08bc2a8813915d6069c1cf819315e20204132807b059e0754161827502462bbc03284c50982006c02182ff04c213ac09b85d318a20b943e385e880f72bc40048aeb034e099418a82b900d2023c117855102720e7c0c784f7032626bc07e83e915de15dc0e2810906820c041b780c5025602bc03d859d0b0504260048aef15e2064c575818f057201a4047822f0aa203f40d38265027226bc13480af001213ac0c98aeb18a22d0c57884f7098e135c1c785ce815708dc11681fb15de006c60c40a180120ae4034808f045e154409c8aeb034e0e7c0c78193135e099418a810901fa0f9c1f48aef18f202bc06480a1015616042bd859d05b61242084caeb03260b3c16184c7024502060048aeb031e064c03489af04e6019c57780fd07ce0c640998269010103f657584430187113c4f580c2813f0cd43b8408b811e2bc41cf8265076a10142c78bba80d700641b58820804f01a400489af011e0ae404f8033004e00245158af1123e023c49a804912660ce427b838515de006c0358aef003609a40a78a2b032601a44d7808f0572135c1a084d30dee1cdc1178139183202bc24889b5066a16f42eb85f915e6057c183884f044204ba035c08b0c3a0dac34b83390d66016c0a7821f0c02006413783f300ce01ac4bf8c6f0dc6262c07e406b84de01ac388888b0a1604b4133408b86722bc427b88fb0d2e022a04fc237045a047c04f40fd951a1482045c05b0d65009e004806915e2247c49a804912660ce44d7838506c6009c549813315dd009e3a0826d001228ac27b8193011e0ae4034822f045a07ec0fb841915de16fc0af87550eb6006c579808b011e0344025894f073e011c47380268117258c39b84a50a6e0bfc44589c7141612bc045800300a208841338bc308e9))) (q (ReplayFast.packedGroup 6 0xd416f400380b2002c0028143027e0024515863502e200040098141008224ac22a8e791cca02040088d4d0a920b843a78ad9001201640058a2b0c6a05c40028001126a0b746c68b3100f200c46808d1515da01d46478b79021a190c5e98143027e004c77882c515de358402180111a9a00c42a48d011a2a2bb456c800900b2002c515863502e20014000893505ba01d46478b791ac22c3c577892b08aa39e4732808105c21d3c6c68b3100f204343218bd3028605042808ef1011e000c06a8ea30cba005c00480d51d460a440108e28802f2bc47148b4d144e0e7c0148951004625fc0768be11c26005c65189ed173e315c070809880070b94577801b15da2b6449a82dd00ea05c45158009058a0ab419a8003048a27b40518bb302ea065c28386c48087010c0088d4d006215246808d15191e2de4587892b08aa39e4732808105c21d3c56c800900b2002c515863502e20014000893505ba36345988079021a190c5e98143027e004c0a08ef1011e0354751865d009e3a8c34e80811a9a1524170874f166201e43218d011a2a2de449586351de239944bf8be112d2384c00b8af10846248c4f68319017e315c03e404f80460e7c00480d51d4614040b88e2915e200841488b4c80870ab416782db008625fc21a843b1d46384c17b865d124600a40298951111604ac0ec85d102423c6c0718f07012238a40b24043828218d42808a2b00120b140478059020a008c037839f006a2bc447d8319067e0fdc1b040418fc60104004897d01ad0106578897d0c6a140400482c5011e22f418c8aef0cbe1c44041839e807320c400a40238e22027455e40219cca289c014895101b604f40b3860f01ea207c585401395da05c456c8a2b00120b14047873704c213ac135807f05ba0b9403a82ad15de0cd400d8013000609144f680a3176605d40cb85070d89004e00d80090fc629f401c83db036a065c362400395de006c16d82cf066a0b9400882c5011e2a4c5438a8b046229bc4ec8589101a09fc1018b5f0dee1b1437a8039049a268414287e6800304fc0a0814315da140400882c5011e056c0ac8153000221f435689330f7e1cdc13084eb078a08fc4e88a93046201fc57982e5126e1f8c05a81050cd6099401a80030082072c058833502be0f5a002cad9145600440058009058a004c39b813900860044004800b00261cdc6008553058a04e4576817115b218d4515888b138608043c682e7004206cc0ec84e109c60c341ff8023000a01ec05e81c906c5010e021815b02b2054c43e80a30f7e1dcc285878d105a1f54281832680272bb40b88ad900120b1402c800100860c0405c801315de00b40d981d903aa013c549865f12560122027c01900220b14047822d18022f04039806702260edc05f892b0fce04d41f1404395da2b640088009058a0164021801300be013c577405f98022f54089404f95262bb432f892b0091010e0088009011e2bbc0218a930cbe24ac024404397ea08b2016c01b0e4e15243e68a7c80272bb403287770efa02dc577400b84d2017c56c8aed1a2a01a43b08d4d005a323c05280131b1a2bbc340897d007e259c05b8549040234045bc810d1de2017c68a8aed00d235340168c8f009e39947098923010202943a7808706ba190c3408269002605c40048aef01462a4c6b08d8d091e18d42808ea31456010c047805912ce15243ec8af11a02002c5bc805311160ecc46e8117087603ec33783f1073e01c40d2839c802f384c68a8aed00d235340278e65124600a422a8e79010202943a7808706ba1f145e98951071a005c5bc8a930ec228ac02c800900a6222c44289bb11523c745c785bb01c62d5c054860f1e0e01dc07340538052115473c8e6517a625441c68e13033e271c62b80e3011a0cbc0bd402d95de017c57680530012123c22a8e7900d2353404086350a0205c456c8ea3145609a404780591cca028c0168a9306c615243bf820105c236343a7855d05b22cc403c8d6101361c3c1cf83b511ce384c44587c5033e2ba45838ab71246029a009c6990025029e4e38ef118ae038a016c01b005a29f40fd807480bf2bb400480d315e101664be8be6802b004c00a877f0f020d8c0168aee806f0e7c38880fe802b015463f401395de004c575877b1729004e00987c715dd004e45b8933126a0b741c2882f00122bb4577801b183228ac41480af150e2a2c009826f18460fcc4bf88a311ba097c44588cb033e09441258b0110ae20cc114800f0bda050c1e2821701d6099a009caed116e24cc49a82dd00122bbc56c818115e21fd401b801b070a003c0a1813f00262bb400488b715de2bc43fa8933126a0b7456c800f003630640578a8b150e20a4515892b070a023c5ea831507de27bc44589691196067c1e2842304be09541258ba907ce2c0402c82e510ae0844577800501be099c32a80850bd224140f8401384ca0144035872f04d2029c00a805f0025029e13089f5014d017e02f81370b2901ae0af821a803b00740354013819a005406c400d8026003205eca9b183500ce0198aea816f006c2aa40b5811e03e2059c0d502c101360268aec81570ae400440a38036071204ec3850139002e004800a8143004449e409f82f22bba04ec88b12722652049c74f00f22112045c723086d021e68a80690ae1020668a80691a9a0caa008c0110011) (q (ReplayFast.packedGroup 6 0x2bbc00d8935123e24cc1ed8c1914760e1419c815d0c3a222c46e8c3511520fcc1cf810101f60dac17789c0801719245794005801e002448f8001032600140058219001a0324647400d9a2a02944be8003003e24cc49a83391c52384c0028d8d1ac200446a6870f044635dc55b876702862a4c4f68ea3123e24ac7328af1010226f45988ac107ca00a44a88ef11cf211540498bd30cba053428080010326053c5f9805b004a1a5c3008aef003625a446484230dce1bb45d98b930dc62c2c137813d06d6009c1908b628017000c00f893512660534280891f0002053c19c8bf300b62bc434b8007001607d40fb87370b7e18cc451400b8012000c00f8933126a0ce4578814d0a02053c5f988ed02861a5c3008a3b123e00040c98011011e0e1415c8aef003602840058009003e24d40018933029a0e143008011123e023c51d85b504a200040c980050192053c47681430d2e1c6c15c8aef003625644bd88af11ce22ec1d48259078a29bc20382470dca0052005c79512d20d9411086e70dda222c2f38acd0a1201ac0f485ca800f000c57782690036247c49983db18320e1451d800f15e2002400080d10326023c27b834700ae012c01d8025008e0e7c47188dd1116230a001caf100060044575800d0282001c48f80011a0200146c68d4d09ae131c00c800b062a03a46478016801700240028d8d002235346b08265106a004c55b8c8f0275000e0048e1300222bac00681411a02007c48f8e65125600146c68ea31a9a00c46b08af11c521d9c001813d1616038407a88430c1e004c5878c8f1a2a2de2001c009003e247c0478aeb000228ac006892b070a001c2638019000610e40a0839f1d46384c73280051b1a064c680801d1662248c01489511de23584449809f10021f1422a800b0cba2bc42ce818f004e0c8403085ad0205007600480111a9a224c0658d610e9e122c0b68d77191e084c064400d8012247c00080070b3a2bac0c78193070a28ac26388710b9e0b0c0ec812b11160d2a003c00f0012008c7098143123e0004002854115d6063c0c9808f070a2bbc00d8a2b001a12fc26e81a100560024575801f123e000425f8a2b027e023c1c2869d09d600b4004801115d6050400f891f0002130c495813f09d60c44092869d097e28ac7788ea31cf2399422a80051b1a353468088930196323c0b68079137a2cc43e28bd30cba050c1c280311ac225fc21c8be112d20d4c5788e2913420a4c00e802106322be409e80e5005e222c3c58303004e15bc2ad82591516001c3c1402d800625f44b48af100a218ca015c86117b21e24316808b0432084c01682db0d4a2a2c0b5888b078a1c44471819f01d61b9421c87e704ce0f0c0df86550ab614242f48af30a3e202c2dc88ee801b0024778801f1d4624ac73c891f1cca11540028d8d002235346808893019600042a08c8f02da01e44de8b311c261f145e9865d03260034575808f070a00c46b08019000625fc01b869d17c203b44b48ca315e238a421183530af2008400e87b1005500de0048aeb0282247c0008019073e04fc0a18005032600341c28aef003621845ec87890116086446e888b078a067c0758b150dca099c0d6826f037a19ac18088f68057254409e80268047002448f800500022bac09f8193001a16fc578401f80aa247c00040198012006400f8022800b00ac00240278056009a01ac02b14f900ce015899e805b2a04015402395d619ac01940219582353450e83e50051005e68a80a515d6340400b401d9a9a018c0268767023a059a00bcaed1a2a1d840b14015810a099a009c0c70129002e49184b2800b1a6400a40018012023c0008aeb000a005c1d88aed0012023c00280ab0026002c1be800115d628b450c87770efa1ac2009c069045e003c089400b911600045758017145a050c77889c30056000457589e90a0228b450c877d0eee2bb403480ab000a2bc4004808f076e02d400580b307b2044c577806d0a2e0c14028803d02321a52005c00915da01a40478005076e004c7838af300022bac01587d31b1a02046a68d1519fe224c01887350e9e2cc404989e90a0228b450c8e2915e239940a2800b064230941cf811300a2042c6478b79143a041c5138d6100fa3a8c00e805c802f00242a487e280272bbc0008aeb145a00ac03480ab13d20014004808f002621f400581130d2a27441e2822e802700b4575400b8a922baa002c02b00022bac5498a2d14321df4002887d02662bba002caed15260b8c0a1800f0cbe2bba000c02b0001000e0a0839f0e2230c44ca40018002000c004804502820e7c515808f00b200140808008800b008c01b400395da000c549800f0cbe2bba001caed000600240088c0102260122001c059000600240478005086a1c4454982c50022000402280b500da24ac089400592560d52001c92b0cbe2bba000ca2b00160164004863502e214040028143028204fc0008013000608641098405002e157406040179de2000c089892b08aa39e473280811ac200141098d770916021c02c800b028604fc0048a2b0c6a2b640b880010026384c31f80391b1a2cc43e28bd3002235342a482e10e1e2adc491802906ae3404577801b03f634540188c8f16f22c3c30780e101ca022409e8ea3086a03540a086350a0228ac00482c5011e01640118c35020a0e7c03780bb0172) (ReplayFast.packedGroup 2 0x225f4340800315de006c01a844b007e0f6a000caef00aa00cc000400395da0024007800315de00141b1801b123e24cc1ed80111832001c000808f0572003404b80ad114207dc00589630c921292006c00515e2002400183630e82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808240800640000004000a00000000000001000a010000860000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808240800640000004000a00000000000001000a010000860000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808240800640000004000a00000000000001000a010000860000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 59, 76, 85, 87, 100, 157, 159, 174, 202, 205, 206, 219, 226, 229, 235, 243, 250] 0x40808240800640000004000a00000000000001000a010000860000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j18.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
    exact (j7.mp hpred)
