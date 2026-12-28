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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f440c4433792620cda1a5caa716010d263e687cb03110cee34386c4867308141514337925e06220e7c1cf15d90cd642a831c82c305840cd432b90820caa199c889151e270a198c93303110cbe1b38af0865b0b64156432995d621043bd8328865725f434686c486532bac3038a310f310c9e576815b09e2090a192c15b09390c8e54a8a7e863b07b41564313855a2d54153430f87e60fbc0cc430b83922bb2184c847109e2c02183c39d07360612182cf991f5109161228dd885fb09146eb42fb848a375217cc2451ba50bde1228dd08387070c67742f5838633b2179c1c319d50bc60e18ce885df070c673421184223382175c21119bd0ba61088cdc85cf084466d42e584223362109c21319850b8e1098cc085bb084c65f42d5842632f2166c21319750b0e0058cb2856b089463042b1844a317a14ec22518b90a661128c5a852b083c61f4217842e30ba147c2171859086e10d8c208453086c60f420b982208a41058c02851708a45ff428595d22282141cae50e9d0a06571830484ff1a644194275872e0612128caf109de0936190835e849722144fd89c680d301a40c242499bd637b4123c32315e109166e680011b9d090e0e28aec847b2bb402c8af0843b30dc0488c38842732dc0d18cb88423335466b815d95da0572106ccc51672331a104ccf119e607f60ca8aec8387338c0d38ce4821332946518b3318f5041e0838c8e8017002c64f8c8f037e002c10f8225193e04246288c6118e6002c112820f193e04246508c87191231ec6378c5f047a313a0dfcc65165e319a084cc8f188e2c94624400b848604241128c63043e315410e8c45042e30d40fe81c30412083410881bf00163e9c7d28bc48017002c5e941bf837e2f82108c21117d508361068bf88413082460441c3838630620fec213184d0426112821f041e085c10d8c7718f2319c6308c5118a631246208c2f1842091410581fd1802300c5fe8bf102122fba122cc110dc23032121c225043e083c6458c8d18f608e46398c6118a608f661f8c37163e30e211ccc7b18ca2cac633422984522fb40cf8bee845307f45f8422598ae069462c421f841e0874621420f843e0894107820b03fa304c60a8c0d1802300c5fe8bf102062fba112c21b1845087e10b8c30843b087410d82131849087610b8c328437306c0018c1c842f30a40d08c2a8427070c1078c16838708240e18c06841308341048bf6841b08441068be8842308441098fa51f462f0a109c00b17a108460df8bde841f070c1058c04838708240e18bf4841308341048be6841b08341078fa31f422f02107c00b179d08360df8bdc8417070c0fe8bf2838708240e18be4841308241058fa11f3e2efa105c00b179908260df8bda83fb070c5f181fd04123e747cd8bba8413002c5e441fd837e2f5a0e1c1c303fa3e7c7ce8bbc83fb002c5e541c397b206fe5738bd480172b8c5e3400980122dec00541bd80122de400541bb80122ddc00541b780122dd400541b580122db4005400780122d640054005800a2c4400341a7800a2c3c00341a5800a2c340034003800a2c2c003400180022c2400141a380022c1c00141a180022c14001419f80022c0c001419b95d22b9457e419995ce2b8c57d418995ca2ba457c418595c62b9c57b417795b6002a0bacad9001505ce56b800a82e32b0c005416f94c2002a0b6ca5f001505ae52e800a82d326c40054167935e002a0b2c8b5000d058e458800682c322bc003415f915a001a0a6c8a9000d052e438800282931dbc00341478ed6001a0a2c767000d04f63b2800682771cd400141378e66000a09ac72f000504ce3398006826319c4003412f8cde001a096c66d000d04ae31c8002825318cc00141278c62000a092c62f000d047e3168006823b18ac003411b8c52001a08cc627000d045e31280068227188c003410f8be6000a086c5f10005042e2f78002821317ac00141038bd2000a07fc0070bc6001207ec0070bc2001207dc0070bbe001207cc0070bba001207ac0070bb60012079c0070bb20012077c0030baa0002075c0030ba60002074c0030ba20002073c0030b9e000206fc0030b96000206ec5b90011036e2d7800881b3161400440cf8a0e0022064c5050011031622f80088187117400440bf88b6002205ec33b000902ee19c800481730cdc00240b7866a001205ac333000902ce198800481630cbc00240af865a0012056c32b000902ae194800481530bf400040a785f60002052c2f90001028e17b800081430bcc000408182ee001203ec175000901ee0b9800480f305c4002407782de001203ac16d000901ce0b5800480e305a4002406f82ce0012036c165000901ae09b800080d304d4000406782660002032c1310001018e05f800480c302f4002405f8176001202ec0b90009015605b800480a702d4002404f81660012025c0b1000901260568004808301f4000403f80f2000201ec077000100e603a8000806f01cc000403580de0012019c06d000900c60318004805f0184002402d80be0012015c039000100a601b8000804f00cc000402580620002011c02d000100860028029000d007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0xb9e17382e9049237c2174c4ab1bfd0b9e7038e0a848b091417384bf1b790b9e2578dca85ab0bf416a84bf1b750b562578dc885330bec14c84bf1b710a662578dc6851f0be414784bf1b6d0a3e2578dc485170a2c17980cb199a0ba2145c20919f108a611482f105ce0b546654229841233da10ec299090608741478229051612c22a3c7430f7e0bb209cc1a3031e055409c41bd837a2b522a2c1a1010601fa23dc00108f511061338141088210f223bc19f08ed0f1e0d183c6881b068404d807e880f053c206440593ee27e420384048717068c0c6815702710026004838a8a830ae418e453f82c60594463453d87ca2d7c1f3453b87d22c8c1f1453992ce2e4c4b74537854a2d0c15440c1834a030224ec49d15e514be00088748a5727cc579452393da2bca0ddc1bb159914864f48af28a3f27c4579451d837a16d217fc00105fd14560d181388a23068403f403b833e00ea0e5c1cb15d90cf6002833c8a1f127c57944a7894e2bca251c4a315e505e60d38178836f06dc28741c7838e2bb20d9c1b315d506b60d68aea835306a457541af835e2baa0d8c1b115d50bb60d18736800f001c176436186c22bc2286c79d15d5142e3cb8aea8a131e7c57545078f322baa26dc1bd15a90da61b48af086bf0d7c57842dd80122b7214ec1a10c79086e00485c2808f011c3058aea81970b740658cad19461c2c65241bf98ca1a7463340cb89b60a7464781bf053a323c26d80cb04363204634829909060874147822909620a2c5fd8b1517f906fe63d8c7f037e086a065cc650196319a282c3e5061e0fc41f681e303ce2bfa0d5c1ab15d5140e1a083470309084e579857515e6056c10944f9907a193c36444f395da063c0aa8242871b181c1c644ed95da053c0e981ce89d300242ce85c286c72bc41af8363062a00cc0cc44b18962303a14ec29d192d123e2478f6c89cf123c7b544db853a326210ec21d1875120e2418c4a89ab3d1c5258f48899f35dc4038d78899b25f44b344c78c122322260c34312cd12fe6d982d71b6112f66c28d871aee35e46b58b571ac512ee000837f08f512e619084a6894b056c25241cd839a2bb222dca8d15122c021b2c57504ad0b0e27b818109b50ac630088c2852b1ddc3be818884732bac0a182c5035508961b28af0843f1dfc3c08188842713ec22d4211833e17d20a1c1430e9a2baa035c06b014e0612107c921123a0622106c3f107da2bfa0e1ce3d06f638fa083c96917662592005c20d0972070c108821719a6084c15882950016083c10f82251966328c65a8c650472041c6338ca50d4630e2083cc3f18a6041c6338ca50da23122083cc61189e317c63a8c87020e326a14ac29518de0b0c0848c8285630b0c08482b1190e32740058cb48973082467e420d9a22343c25c8cff041a340225cc217199e0bac17a82e3841233ea10bc2e309720a7464e82170562322225cccb1053a325c6478caf194a2cd4651429d842e321464182390437082c635421784160a54638420b853a12e425d8217043612c410544bb843a30f225cc483189912c65788aed181a016c60544af9b7e001c6e044ab9bf200146fd44a19d8e0e8c76444919e7e28f479e448f9ed22a4c7b3448d9f1206f47c542b59f2200247c942b1852a31d415a8483043e314214ac2b1091a087414a448d8906313a245c15103a60732243caed03ae0134185448586920cc453e4483988e027c62441c992fa17fc46141c595022a0c499834880df2bb40e2806f039112064be8607118511fe54887b5150111ee18c834105fd11e648f844c88ef19f42fe85f488eb26b445244718cf619f40c4446f9e3612bc78e41538aea054c236c40b08c3025c0cc415382a6103213ac39304e9117e5548a7c88bb0f7c05783e488b70c8424e44598f362baa22ac7050335114e0f781f1030911365478a8288832c8411a443f95d60604575814103a606c221ec267028208da211c55104d608ca210c0cd01a2061220fc46f08da061220ec4dd09be2bfa20ccaf107460da220bc90f1232066a206c26704bd102e12b825d00e210261348198880f1c8c3928b00880b27f44fc89f713f6066c38e871f1601100e78d89ff1e3910065158a1887ff08c458d8234862705f418943fd894e2cf425043fb94fa0e041db8a930a9a2a021abc56906ad0fe649a869f12c90fde3d487ad16010ebe5768af1075e13dc1ac835f038a02b41fac06f03310cc649a833087d724cc4b343dd9ede15e47b843db8d0225c21ecc687126a259a1ebcb3b03950f561b18af087a734b46a1426d9aee09b46bc43cd8e0e1c241cf434b95460d2a1e5caed039e2cf418543c98eea0f1e3a08736878b3d440db8f5287872d4415243c18e82062219cc2d306710efe74683f51d1d0cd642082d306690e6e2aa874703360e6c44289ca877b398473a41b59daa06d476b43ad9ee60eb21d7caf109ee0d8a1aac3551ef90eb61aa8f7a874b27e44fb8b008747114c57843a18d021b1a1cfcaa515422c021cec9ef15e50e6e0b1816511810e464998350871f0a9c5a682a2871b210433f86c687172a944308adc828b2bac3cd81450f310d761ae8aea870f27bc57943678b4a0d4a1aec149028e1e5a1adc88b050105863a3819a826304c40b0435995da13dc185435783e6150a1aacf7703763de21a9c97d0d02268c4b443518fa6)) (q (ReplayFast.packedGroup 6 0x81e3dd82070d730b4c15646b79c62384c70d46a586aa15ec1d686a48d6b28c431546b381aa0ae42d285368d5f27fc25b8af28d5b11141be83de8d570e8c1af46a989ee1404351ca2b1441160e20c8246801713542c186a91a2618a4351800a8d530a2c00546298c8e33fa26accc50286331a182c4d515e618a4576421d843a182418246a79d72263c75b46a59f0e0ad2351c2170195196e349865b05391a5657983210d2313bc24e4687941a282c0cd467d887210ec57f467b8326065450c467992fe10d429c4661813e19841f1467795562a1233ac3a313360fa227ec4fd09e22882339c31707de14ea338c877111e14ba337c05715e119b621a842c8cd721f44e140d781ae03544b346698d261a5c0c44667808600ea2bbcaad0aee0fa2312c7050c061894332cb850d8d198e38387091601195638186550dfd197e38186550df519760c982d9071d196651781bc8caf23140af88c28ca70c0c51589c28c6318c4465465186e20662316c2d30c59193e7878f2283d3349c0f48d28845339b4105ce811d2d042610581090451193670d8e308c93349c3d38d288c8f349c0ed8d288c873be4787464185c60bd231fcd4d1aa918f65188a188c770d1419f81848c73080410181848c6f07d40fb81848c6b376c4458ddc8c67027c1ef463197022322317ce851d3518b60c982a281a7015c06941198a0e0464284462b852a2862314cf4709fa3d22313c2db15fd187e6aa8d6a8c0b28c4462445994622baa08fc603118a187c08f8b850d95051e4e181471395049630288c5024a11622fdc5fb0421046e461811b1195189630187050d95188e515861a8c43181c51d88c28c3f047c08d86c68c3b1c0c32586c88c37174c2ee46198bde0f7a30bc83b0c2b17ac419461192ea26041d241179392174c08b811d0a15096e12d8b3b04b9183e0bf81cc8c1715942bb8a7c8baf08142eb45f58fa617ac2f483508be717fc10845f184ce053c2e645ef813e027437a45ed85a60aba2f5c7790eea06222f4c6010421179e09f85e582ae14522f1c13f02f614522f0c269012e096a2efc699107a1c0c325897d0d910f1e3ba83c68bbb272c4e488850e92066a0b1c9c902c6270a2edc87d0a5d17663bd88328baf03542df41e38ad215e453e41dd83ba078c18745d5857203540f682ae8273061422981388ba727ec4fe819a8ba3118c2e7ca9114fd173612f8b2704c10f5e57683d70615172e2a68a9314fd17263bd8a2d144505fe16882e115fd034e02180d302fe00ea2e3c1d303ae0c3a2e2c1550a29170e2358469030906a60d48b3f035517060e981d7033116fe16982bd02fa0aba1fec3fd15e516f65478a7e8b770efc74d458195e615d40ac849c8ad73bd478542f99dce3af417c45639d263a9a2afce691cf915667218e588aaf385c71644af9c2e38ca255c4af095515566be8d908a9f35f46cb454b9aa2359a2a4cd511ad90b961728d42810b021468f44bf9a0a347a17bc0851a310b9e6828d18851f0a3c2b58e6a851f09242b18e5a849309242af8e448493092425f8e2e8493092414782e705ee378a124c2491c310a3e248828f0ab236a2248c48f0aae364a247c2ef0aaa35fa177c2ef0a9e35a2177c2ef0a96354a177c2e50a923512172c20905de34ba104c08505ca346a042c2cd0412341a03fc1a1019a0214101807e8793068c3e883c8891b29643a94457959e2842186c4570619082e10585808453082c6498229092232aa166c20b059a123464a43c5878a123a2bec3c50af915b62b6857c8b733c5c79645b79e323caa2dacf171e5516ce7778f028b633bbc78045af9d660bf22d6ce8b1d3d16ae7448e9e8b53398473b45a19c72393a2ccce3b1ca116561798e22848b3674122458b9b3e09122c4cd751b11161e6ba8d8a8b0b352c6ae400b801634ea2c1c00b1a71160664982cc841716041058c6c8b0331a464042b59f020ad217acf7f05690bae7c08f8485c73dfc7c240cb8196348a145c0cb1a41002e065800b1a49085e1458d088197160417182f505d6032c10b8cd08b030a2c686457f8516342a15acf8305690d567ba8354891f3d94247457d9ec6123a273cf6109cd15ee7af84e6878b3cec1e2456d9e720f12258cf370961128679a84b089073cc424142fd9d8a0bf217dcec305f506d676081b509423b3a0dac1b51db915ae72b85639c82157e71584bf84923852179cde905e50bc66f382f085d3379417444ab9bc20b9a124c2f7097e12ac6ef82491bdd12ae2558dfc897f381c70442459b5e091216acdad05a90a666d58298895f369c14742f78ab20bdc2578da5097e36d2257c4af1b8515666c785579af615566b2854f9a9e152e6a085499a560bbe68b82e58412340a166cca904510826248820905de0b946648ca7059908261048cf489233244246cc6918f908765fe821c860b2fec10e42b5860a0ad42468f8e856b0ad47cb4305860a12442468f8c89230ad47ca43c5878a3d3c2488f44878b0f147ac44b189623d342488f4289630f147ab448389063d2c2488f4089070f147aa42fd85fa128476942fd836a3b8217dc2fb09423b4217dc1b51dbd0be617c84a11d990be60da8eda85e70bcc17c82491bed0be62558e0485e7381c70842f185e20bcc1248df485e712ac70142f19c0e383a174c2e905e209246f942f189563802174ce071c19) (ReplayFast.packedGroup 6 0x20dc4218b0090372bcc34884ef103301cc25346198c320b9a40bc4ef09511e663cc86c701220b2438946918d222bca3afcaf302b61d7a135c26b04ca2bfa40ac9770a71204e3df87c10311204671e84171c7d203e57884fb00b20d7a406c75b05d9202e1c28a7c90132bb41698193064d201e2e6826708d920166d182c91b41032e0658d151a39200e72a83851ca514062808af08d131a242f9413b95262a3c1db412b825604ec0c4480186e22bc2379ca930a262a020f7c1ef08ce1bca3a2c08f058a08bc5a5822c886f231c5bf88ca886310d43a2442d885a10dc2188afe815f02ac05783b8816f02f405b83b88eaf25dc4bf8757016a0eca192caf30ace0c923ffc9c5175627223fec1d903aa2bfa3fdc19908120234029c05300ba012406047f994422e7450b47f78b4e064c15743c381aa0af41e182a685bb2ac416e452f95561ed45488a84841f21ec107852e8feb1a7419889648bdb07b42f645d990ba19fc2ec47f3843e21743f8c67f10650a9615c8421054908f611e82428fdf023c117447781ce11da309c61306bd1fae30983d48f4b04b43d247e788ca119c3d3465d846a2c8411b462b923e18aa0f3c0e10cb9077e0ef81e7061d1f96495899b12c911de14a84768fc30ee459083ba8fbf154c28e47dd854a2cb4155462b951e1ae22c4ca2d0c55161e2c485871aee35e46b78d6316ad1f6e54889c28fb30e141be8964825b1b1c09686c48e030ae40fc82ae802b003c00a8275063211141ef46b994fe2e94541463583261ae230ccc8f037e0422307ce3d122e38fa2d9caed07e20fb42e3860e8b6315a430c42fd85fa16ca174c2fd0b610a6614c82e885170a2c69a40cb819634da2d9c7010b650bce3808efe836b06d47498eac85e30bc431a82f31c491f3e1788e208e1b0bc470f41b5836a1c3217dceb105f51e9e07187a68a03140457642c985922154575470f81ea1c3a3c9c88f0f251b8e072868e8bcf063c3714303860628ac46545e58cfe216438386f88baf16942eb44e982f6179a252caf30ace1292259c9330bb511be78d8f1d08de12ca206c4670bc90e5e10180e3072e103224fc4f505b613a2056caf3015a02ec24f44bf8afe12fa3e4c37d088a0c841f347c595522a0a3dec8891456230a3dcc46508ce06123dbc7bb14fd1ece30188c88f63118c57947af9d5e0bea0c8c1910f5b015c01d47a99462181c46147a781ca06123d2c65703351e8e06a81048e1f174c3a489c48bfb2bac2fe870e8f3f0ae411947538f6a1d4a3cac8890c41120e24185b08ac7158c3ca8afe80b7016c57640498092012c119428191160a023cece970f371c3475581b487ef280c78e41eb9a4e0fdc694405f9a4e07ac694405d80ba018c119405380a6017c11947998d922df4365479790ba20ca0a4c14903351e5671e83791c7d1e4e43c852e8f17220429745639c7e38f41ba8af086f30de457842f98ac60be23b1caed03261d8a3c4c74b145a270a394c0b903310156117805504691b0e57586070d85122e2458aec8d1f1a3c394478792de2e3c4b2440984ce10223c2c54d0a851e0e494892d03111dce1558b290545147e2e9851e8ee324ac4cd89648edf07b4211476d95e208945ad83d48ed721343b446bf923e1afa259c4b315fd1da64be86070d8d06b657582bd03591d9e18a833c8ecb1c0477e476389ee090a3b0c83f146e136a3afcaf309e212723aec4b513fe2bca34fc6a10d3e06222f2c18f0bc91d5e4bf8977076d1d4e5568a848e9f0f945ad83e28e9b0eec58e83b48e8b25fc4b343af95da0ebc39dcaf115da014427b83d5006a0d6239cc841027e2baa39bc9c5172a272a39ac7c715562a12399c15709391cc65488a848e5f2bb40e58b1703991cb609f82c5045d1cae346872992fa259a1d7c059075d1c9e06280cf15fd19ae33581888e4b25fc4bb83b28e470b7c121432b8c0e0caa390caa915091c7e22e81988e3b159c2bc8a808e372aac53e471986fa0354222866c88ab1c0c22a47178df22e2437e471592fa25a2389c22f00ee08ca388c0bd03311c3e575874b145a141a02dc05b15e11a9e5558a7c87630ec45b383b28b5f15341d944d592fe0e8c207896e842f135468a8aed15d6340432382171a3a34c2241c6a70b5d0be677186a705f10c161828482836b1a9c0da457f89aa15fa255c63509550ba631a82e885e318d417845958c6a1652145c4d50515087626a8216810b087426a808481971354065428f843a18d426a828f1cf90bbe26a821d05dd092610e84d50c6a092472c42f7843a135417b449189aa0874248448f843a13542478d908413135410e8208859b135410e82cc8213135410e81088b0b002c2c2456d860a15b21e2c305078915f6182857c89630c1425844a1860a12822d9cee30b6516c677185b085f71a9c17d42fd8d4e3ad417e470d9dc63baa380cee31dd91a16342868903111bde4c684da8de7056428a46938d2624d44b2418d831a06440c2425f82b6097a377c2ab16620ab2375c26d1b091ba64ac8a828dcf0e8c4cd8af106420f7a372c925124e0622371c4f102ae090a370c7c7155a29f236ec2b90a6d1b56652870b194508a673283bf04511b4e2e989c88da3064c367c2d305551b0e426850685cb087426a8d1505c91afe4bb89668bf318342fc82108d7b022413482368d772bb4169815b0399))) (q (q (ReplayFast.packedGroup 6 0x38d20c3c1870a29176e2ed81889207069c20b4901951e1cd20f7c18703dd0d5e2a6838106ad23b670e8e130d490bd60c4874313850b8e17182f488930b7c04e8449116d1f0e2ff81888eab0424173473d9c96209a367c17d0d9d15ae2a6808f04650f1644984ae875b1f0c39e875505d90c1677d8f0f1e5212841e282eb056a0eb41828f251de215aa451ce130d4921566a68d550a9223b2352c4af115e38a42ab45d99a9a0bbc449826c841f03bc107458b90821762178c58b05e1091612282f08b2b162c2ca4355848a1652175c35505d50b8e1aa82e28b0b1a942c248498d4a39ca413c6a51ce10a2e14588a28197032c45142d59b360b5240bcd33102d1f564cd88488dc7067c19886e28c1b1834579447781be11da387c0fb0e1d1d6e0fd87d4878f0c0442a42858f861d6c1e34283848e0a12095c143050502f603180bc821f043c09544ab82fa209a247c48f095523fe04680c091fb211441c83a491f736042a748f9828608ba47bca2b1112270a434c2b710d123d61e9854887b7266c1ed45a989420c142d4420b84160bea479c1b1162606ba10bc217102d22be72488ae91cb23941f4447188aa11c436545558aaa12aa478c2f31e25155646a855491df2bb468a864705dd23b61368d8091d70df410683e8863b0b4c18e48e99b320b52473cf1b0d5e3c72472c04f11c700d439448e19a62205a43bc27510ed237e18783e891bb391c45748db8d3a1afa46cc04b00c61d3a12ccb4b04b108c61188b370465235e1e98d5691ab0f4c2a548d386fa2346187846089cf38f471f860f12262c021d6c4e70759233e72388af1cd9005600a87a686e338f41b88e3e919b3a043ce446187d20f9418a84608533365414c471187d2013c38842ff86320bfa248c4910955232630188c487173c6c1c58f1c918339bc74083bf1d2d22f64bb89709177384c12445598aae156245cc5f108d917663e385d8828b2bac3038a31028922de22e840a89fb12c427e48b583da1b422d4c3c509ce16a23a4c0f501f61d24369489f8af215a4226480584d617320f7c13f03dd09e66bb82791af1200e3ac819a8a2b04fc28a46c5834a066a320c68b0bfe1b12159c2b3059e0aaa2d4c355075a19022bdc57b07590b96340899b12d906fe44f81bf05c9156640185588b0b200c2d443bd90060ef2042c1bf01090a3e40181bf113e201414742ef837e227c17742f7837e0bda248c1bf113e1242247c1bf113e123a104c1bf041104260df810887a7227c1e943dd913e1612005c89f0016352c6af435587ba0d521d6c3dd075922be4018e5c9147227c6a44817913e351a352c8031cbd17ce10f8a228bcf1a344194249913e200c0df8e29049113f61ee857d0d490e2e35781a50d0d0c1e0a189c48607023c3d540a18aea035434d87e515e20c1c27780a106420334149829f0e560d4c4be8385126a24cc4b48675009e087c1f7838b03320c0c0d1833109fa17ca181c4210a0611ec20c837b060513f6576805b0bcd0e2e2778aed02a2205c03e81cc860f0284578829b05260a7c1c58421060e159404784fc860f0a6c050829f05262bc41c5842111460a6c06882a101420e2c183854d0a85228e04784fd945616f45758a1909fa2bb441687810efe0cc453f837f0cf204ec18785c700a20f2a2deca2d0ef628621c5c38b0b7a1dec09f8aea8b7b2864516813f15d50e2e1c58aec81430344066829b0512170c45780d1019a170c34d80a90142228c49a87d314fe16f4549808f08620eca451c0011146087c45548af8842019404787ab00ca22bc57648b38d5e143a3afc91f0b7918362ba875e8bf718342fd454f8a9e0a62458ca3d14311ede54887b6915f068c20688ab105a1e041988a7e87c30e8c4cd83e0915b0e1448f83b8915728ac50c40bd817a02040cc406180c200cc39448a9889e086a453c15b0b99229603d82369147119c232842089fb2bb427e848a8d9b01f403c81b2897b35c425e41df882e2bc42778343064211141b441dd83ba077c106427d8d922dfc366427984fa09e40cc48a183062bb244fcd3d03f634fa375cd631ade1baa44ec3190309226e2d28a828faf1d94789448d891a1f5a44cc30f0769225e4fd89ca912b198c425876891271554255407f81360e0c03f4891881206640468236911f27ec39b488d87ce2c9c1f4488781aa05f415e82069107169c28448818812173243fcaf109ee0d0c1af487b837e323c36a820884c3102413042cd837e0b3243cc70d1c6921de0c2809b07bd21d651589ca859b1b541664873832617b2176c77f05d921c60a189c290df011c46445f38d1617ca436c2991b023652435c37f0309219e03d81988f370f7c5b383e0863b0adc18e467390ce29f2114c2290f350256187867307ca02540cc41ab828606aa434c1ed0ddd0a6640282988957201425542d5900a0b522c5c8050b150916402824484932014124486797422a0a431ca870cc5217e340897d12e1215e5498a8290ab0dfc18882fe90a30b4c151484f8b461422424c3a30cea013c39444a982b612a2423c03d00820f7a41fc071033120de02d8242809f0fa402783de904f0adc2f64323923e0c8a31fcd85097a133c31f47ab95262a4411746af8eba1abc0cc45098da22ca431641499a4e1eac694411982320524284481f9c7a38fc0e186508d3f259c3e8869e903b) (ReplayFast.packedGroup 6 0xaba524c935126617aa285cb9b0a151f7e21d87de948b2bb42e38a4290df21bc4658a3d03510ebe1d78af094872bb40e68b19039d1b163bd8a188c93192436281e08d6707e435947978f8e1e5a51fc933126a0a5450c4a398ef607f44288aec946b07f43bd8aed05a60ab21cec39d15e528be4338a2582a2066244cc713113128761c08a7e94372a444f74a1594761f6a272c4e509ea2bfa161c5030585145e54985171501203e57884510642203a3a3c8a10a0221520b1c74b145a058a0afc86302bd05863a3819a82bf174c39b86d302be0582509c37d1359096612c825694230ae431b82ac941b2a1c540466d86fa19b2502c08f045e0c0c2a68a8293eb1de42f448ff812e23fa417c69d105e0ab2060c70b0181166e57585eb0a0d111e2cd84469373191413e49b5936a232a0f1c1e30661111e223821a88bf0cdc22f458195e60c842c0420f848e083a4cfc9b9133d25460f682b90d79138600e8017070a0c3c3a7428b8516349c065821d1a0233fc5a48d28875328f427043a787520e9a476c8ed15d9063e0c78aec8fe71f1c3f9400f801e254249fc91f127d04960928aea8387070c57849c1908227022c7c0ef0b1d1a2606f868888bb2aa422e485590aa2bb24adc95b15d927ce1a188aa8cb3263432c44a989f612a2498c93115e127c62808a5493df2a045dc8a7e932b24d44ca4929874624a2069c34501a5083e073820e93db006c00b81e093cf008400e81e093cb2bb40be86ba88b30b5c42e825688a7114c5768429085611644f284290856279a22cc8510cf605f422c49eb8d32177c4c8862293d30c5444649e78c7a2bac2558aec80132684523800888a7114c1a28af088a7114c19f8af086f30de40db49e586862bc24f1c5730aba1ff2034c30f111900ae053802b00d100c61b4803106bd27865558484835306a457549d99522186a429ca391516214a431ca8b10c5274e1af82430146019c3d3483f90ce1cec41f4867839a26bc433432f95e20cbc58c836890a7214c26d43a791160e9c47c89c2939b0b2442082a889fb3c8c7ad84fc8787169c1e147df89be1f7a4e2c08f13320eca4e0c2c91169163e57582951462163a4dec26703a605e23a3c7470da526ee3dd8a91150126e61a18af0936f0144185448795da0b64243473f95d6163e39f86c28a3b163c28e49b596fe231a344c21f0d11105e0cd8417119126ce576819309ee0b4c476c3d7039a014447649b183ba0f5a4d7c1cd005e090a364cb3f038d180e41e86c70d92180c32585d2935b02344d5c3f3076d10f60fd87bb087926a61d1844512c9269e3a58a9102c51b8649586e092972a3c4a549a5870a247c3f049a38e962a444e4499f95e21114128499d811a08c231ec77b0c792666549854d150120660f682b70881106657883a308322c64197449d903212723f7c2b90a9a07e43f7499783f2153438949958f9a196a4c8c97d0c49262e0fd8205150126263da8aab1501261e579832110352616048808f0655260e0a781cd00f61732398c7bb0e6125de44587e092eb222c51d89c287eb00d41fa496d86da09aa4b5c3ef062a19d24b1c2c50fdd1cbe57685c10332054439747db8e961f6a4afc77f0f020cc20e8c14f03a1256e0e9895a92bb07243ed8743066114be198852e92b7053c0e6495995da13dc0c0895715da2564187472195221c824acc14f0b651c86495872092af2bb40c084f710a9255644489539456230a189c2bd062525460c687ac81870edc06180c091272bb40be88928c7f35543758d710c7d253e0c486690bd125362228321009d0ff638883fc863f2bcc18f84650c19252e48f8a7e929328b450c448f9ac6123a479c8f315d51446578836116c60cba0f4c33114fd021e043851083c3349c6948aed03d2078238dc7c70e3511762bc809d08b9251e3e38a7c928b0e141be8538928724ac22f43db92fa24ac1ed4941926a087a49fc38507de1d3249ec30f0e9924ee14a8a22926f07dc36e485583ae01441eb4659908a2a2c32c454f8b26167c57f43d3859a15fc68e88e105ce0f4c42a8d4d05de09b42a7478b8f160622498c45104a10d960ad8364922f244c48b465186f61942497c8d904b924b605c836a9253091c1af427b85ae09ea1c9c85d0f8e1fc217fc39305fd240648f890092130ef42d548ed829e0662449c7fd0399189e204837304d507460c085c103a1158604d890886e30b842b04279859e189a0e1c8dd11da0dc40e1827911251e564c48794924f016c37f49258ae622a2029c40900a60662254c575064212a2491ca8f0d711fc642087f0866728ec3a08332831f063c0c28057064d07860f08198924328b44e1419780f208b20c7c197031d09ee0ae824284ef09ec13b8198923b10241314917922e2c021fbc3f71e35246e3a38454923302ac059822480a7022402945f98bf2062248acaf30aca1a52319c633122115862b088a89223016c02c86f4921f088c2e6490d8ace056c12b425f8ace097a485c0ab016610620c7c18f03092426204825a8be728ac2f942d59b020b52483c21f142d0e762958b9907391c1630187050d8d241602e81988a7b1f1c5558a80899f224c26785d885ff0cfc17f42eb903e069440842a58c6e0a9204cc0990a790ad617582b48bcf20f42f348c188aa09f2434c2d310d10bee46082fa8787062c1e145158f9e)) (q (ReplayFast.packedGroup 6 0x2c020a2c37706c104964be8607028a04943d247ab95d60ca44c287aa80c7012c03183e48feb009c1af47e795e2119c3dc8503004e09423bccaf106422bb419784fb017200c40cc871795da0084245815115d6162c52e46fd88860fb4446465994be0eda324c38110150c1e0cc883f060d16c610f88aa872b17ac1c941498292192200ac41f06ad000e1ca801515da000c12383db053e0a6c149869b15e21964222842708561bcc19780b90b7a13dc43f873b00b60c3c1f9814f10ce173442e85b105091bee1be80688cb31a6c5334395800619641ca869b0e291bd65768af1121a0c3c35489b6872b2bb457883db05260a7c575890d048e11141ca888d061e1aa44db465985262bc41ed8aed0cb22bac4ab829f121a000c1238af10d360c3c38a86f3888a109c446465991560054001882d0f021dfc1988a7d13b61a8a248cd4d04da124200ac69b0e2a2bb457980150006091c3f3860c802b0f6c579869b0cb200542c58aeb10ba2bb414f829315e213ec4db848b061e1f2404f8a28802b1a6c14d865901c20a7c14980148cb31a6c38a401595e62bb41b2815b013e1a8c4558a7b10561bd2001c01515e6000c34d86590fce25f425988ab128225c232cc69b0e2918ce41e87f30c8a26522f2c8450ded13ce4d7888087a734545768aeb1a020f4a24bc5df13b112560d38199061e0c54446449388aa295a230c7c715010ece549808f0765116604b84e0873b2bb457884f7053e0a4c02889af09e629641cccaed15e213dc00b801b00a226cc1fa876c850b1c6c14283930ef20cc21c3caed15e2114402c835f152a296213ac15d092e148a11ec5d30739005611e8aab070e273c2bc800315e21a6c00a80e10e2900564fd89fd05360a4c34d845504ea019c1cc83db0d3620ac3bf8014873328ac511427584ae116404f805b0df61d8c13a40158f021bec3fa809f002909d64158a16847b000c1c3823d096617cc49a885e847b27ec4fe869b0a0208f403382750e290e4654986f307222a0a13acaf115da0f6c14f829b05260394071844504ea1e9c31d89d30146115402883990be229821cccaf1053e0a4c34d80e301c2111431d8a630e2d08f64fb829f052629ec11e849305260a7c11e8501039a2a245768a7b148e0f6c14d869b05121184293839911c5124e34d8a470bca18444b443878d361c54001849315da0f6c071863300ce125c3d38a59070e148c05185010af22bc4222814f092918ce32c80e107b61a6c00187d909262bb414f829b05260a2431985011482291c53d8a89039a1bf429388e28dfb038414d869b08c20f3422c4633870e1f9c35144958062234a249caed00060f6c14f829b05261a6c0ae84930dfa1c5424a84cb0d4512564d78af1092a17c44694495888a2bb41be839d10ba12543198a968f0b28ac51146fd82ba0a7c149869b0a022904523823d13ba29ec544871508c31a6c14d8af105260a7c0e68aed07b60e6437e8af1088a0734415885d13e61c0c2e6807b10ce118418a88968dfb1bd404f82570e9e162c2e38aea88b31be437e809f08b10e6629883990f09124e0ae8aed00060f6c14f829b05261a6c14485790a4e124c29585011482291c11e8a7b151207344e287850732238a4e2c69b0e29238e57884450af226ec47186f31502218c38b85f10ff60c3c4f448e395e21114414882d0f8e1bd44f987030b9a17c404f8409062a0f9c44bc8e306d11e165418a7d10c620a437c400380062bb22b2c5650f0920d60a189c68497221412588970f57050c3d5474994fe0d5a001c0030d361c520afc77b02be20cc40e8aa1150e27e44e2888b10e9057e42c839f16020d5c5438a8081f320d4526400395e2057c5758a2b042628f417f874907b6084c51580d50d360bfc3dd80f913961154527837d088a25f4001862510322342527ca57145d28f614d844501c60a245498a911032178c3d3863b06320f1c3fd80510d520d7a17fc3db06fa111414d82890bc61e9c17f8319074e2232517c5d30336221443a47598eb22bca514c15b12222a5a4e5c5790ad22a02486c14f03a6290a0afc0d515e20f6c14f829b05261a6c109837d0c0e21043bd84450b1627cc4be838d025a1c142f8863d0ba6181c516890d1482291c0af88c4921b1cec46885790aea14aa381c5cd04d1097e4ec870314ad06c60ad89af04be24340258a2e80ef01dc03d81b08e6f0c645144307949e08d20d4c3070e6e272c51e81a894af20f452b416582ca26d254bca9715d9188e44289b48a0f141c57540f981fa03e431147598eb22a6e57989fd0a452a665768157152f13ec12145e382aa178a02ac05510ce08d2458c5c115d5130e26188b0952b019c1214a898a0226ba514c7d306a217cc34485010c252606527823700e201ec52144db945221144c08a8b09b529ee02d8501048529e64b48bb712cd29ce3a587a094cf25f44b44a6594562862531c05b13a508f6280823c87a7191c1e948d3888a234a530c445061e223252fc5790de5297643385cc8fe31dec3f84a59814e00a40c24a578c9609f252acaeb0bd61b0e51d874b0d851b1651886c494a707744764a518652050c2e24a4f80ea01b4521407380fa01cc52149b795da075c4db473f95d61dd439f45078c0e141a526c85904fd26ae280876c8117022c4d541ad8332170402281ac94972eac46242c18582) (ReplayFast.packedGroup 6 0x50403b8234805f005c00f87fa8047189412f400d95da029457986a9145600bc00183a307b60a7c14d82890526136c0068825104621045328a2315d605dc52089b70046222c031803915d626dc576801d0042260421f8b2109920c1a01cc03911120df420a87e080731a6c35f868f070a00e41c2808d03320c544464039876a297c4684023907228ac4da816911fa2c045438874801b00341ed82a109b62bb44be80a515e6000c1d1829b0d36008c06a80cd01ae1afc1f583d9070a26844c9821f0be62994520803d0bc600e4161403d81ee033400682a1014a2bcc00183a3053e0a6c34d8aeb14a2057c21085030e6d008e5768a2b005e1a6c011804115d61dec092402385260a6c14f83db15da029457986a9007a01544be800307460a2434d83eb0d1e0f641c2821f024a26dc18788d1111a15e45938247062a09840cc815d0046069454d8705145d018e4db830f030e2c844c04041801a28f417f403d807a03a407787f2807b25f457682a1005e0f6c01e8289053e0a4c44080a515e62aac4cc864912021aa4515800307460a6c34d8041082a258450987350f2e1eac3c089b7030e12541fd87e10122222c13e865b136a11540a685da808325f434d83eb0d1e0f64198821f03921904092888b0122061c1da403d8d3603541f583d90fe500be576800307460f6c14f8293152200f453286c50d5220b43c0877f15d626dc0f4802e807b2a440528af3145625f434d8041053e28ac01e888b10fa2bb44be84f70526035407880f701ae0f644568a5507e6171c1f788ec8083047c24b403d801a0a840e489c30e861eec1988748807310841bf831909be13744ac888c805f2434009c5690025009e04b806304b9004e1c088d080232434576400d801a140426586a2801b0a7c1498027001a26dc2c58aea801b00340528af3004e24041ed8003074600440098039007a0104144829f05420a4c440802f05360c3c555803913021cc44998632805f0f941f3852714be11cc1da847d061a0c541404027800600340668041007a00e40d080a515e60e8c1ed829f05360a241498aed00aa009c00b801b135e26dc02888ed15d60fd44208361048e28b44be84b3049617ac01740278746019c29380270e3d019e1d180670f76238c46840679342264c1d188b70af20c3c1f38247062a066405487fb034a09d40118a5f0ba627f44fd88fd0dd22a0c3e883a10bee0cc202acaed130500a641c88451601009e04b85270a6224ba011ca931522102405d87fa801b00a418a80a3048e029c01180a515e600a40518315014e0a7c14d82890526068c033800d04220152006c067001a015454881b909e5008e14f828905261e9c0c28023004e12cc4be824307b21b8c0ae821f07920bb426181aa84230294579829f05360a4c06f852f015106e6555847f0cee107c49985b080ab019403389af00aa2a4c52f85190a7a201a053c29f05360a4c3e887c70dc6029c0c240a98e062972017caeb0a0e246c1c6402981520a2414f82a1052600bc44080290a4e15e40528af3053626ec52f828515d6061e4db8a45061e01c405dc06d046902a6144829f05420a4c01788810052000c1d183db0a522232053c06709e500be01483db164e149c2bc800307460a6c1448293137600bc379845307de029c054402f805215e429389bb07b62c9c00183a3053e0a6c1448293005e0e14395402f911a0fcc1f780a7061e02ec1f783f3061e00bc47640bb86c200d447640a980621bea053c01904ce029c1304029853e0a4c1c3869b014a2bcc05d80290152061c001829307460a6c57681b909a60e741b484070faa0e1434741b9817622ac3c0877f06621a3a0c3c79712be1c6a054c02900060e8c1ed829f05360a4c34d853107d202a4001853112d502a605487970ef62bac37a4029904a000c0c383a30052107c455418787b6000c1d1818707d20fbc0528af3053e0a6c14981b9064a000c1ed83a3030e0f7c04f8821104a0a7c149869b14b2068c0338331106e1bfc3588210864b00c418780a9155611fc4208aeb103106e61f483ef0e3602a20c3c0bb0d360e1426640bb80060e8c1ed829f05360a4c1be879b07d20fbc054858b15d6291412940a9809e2bb452e88ed00ce06e40a788e514b20daa053c06d046a0eac11b40a5814a13ec57640a595da15d40c383db06420a7c14d80030526029c19083a3014a10342c58aeb136e0dfc46f40a586420d94453815b0952025c43383250176029419740a785360f6c00183a3053e0a4c05480a7009e1de41f4440d803a1c5a192c04f0e2e26bc388418795da13ec1ed832100060e8c2528aed00060e8c14d801102ae0c943f3818701422bb414d8325081a1ce434d8aeb0ef60492252c029030a211c2ba402980521fd2192c293053e0f6c0018aed153201440ab84fb064216f4575848b064a291425283850d1d12961d1888c864b0e8c215842706d215d43ea41b18e22129a058caed15e6129419280b1036116662cc8e291c69250602c84f706bd24f6180893c85cf0b34173472395da056c391493d8042006c49e44c79496131a42bcd1d11c115ae106874c8467023c119856b10ad238e54889ca8a5315e4294880a912f0c545784597840a1b3a1b8c59706e10e8622a83a0910307ec3e382aa824b2bac5188124907f35bc6c2482b80621c423d2ca01140e)))) (q (q (q (ReplayFast.packedGroup 6 0x1eda055c05b05ae05f418585010d460b5c02d835915e1022e2a6883d0d1a022c2e383b701221b5c047827c8117022c28086a305ae016c1ac8af0811705f434682d7107a016c185854d0b8e016c1db83bb0116170405980ab0eda0d8420d85b187461c52045c09101161b5c13e45af8efe16c21acc18106b116662cc85c70b5e1f822ccc5e30b32060c16b805b0616140435145e38bc6171c2d787e08bc716640c182d700b60d6457845b186621eda2d7c97d1116254a2ccca6500b605f416b8af106b2171c3f0897d111628ac461458f81ea03ec07f837e88db00346c644078af2101c23645559ac609b42aa451d8d6e14722c6cd6b0b0b09b443640779a9a01da2bfc08f0b5d15c63bf8a188acf20f44dc456589f62bb22abc6810ee10b062c682c08a97387425744a395e6143c5b884a28a930e0c4354541868625a20cbc081032d01be27d806e85bb291c16e4525855a2d1c15445119e36282478e450b903e2bc2283c45b0a151296134899c88bf147422dce291c6108961128b6106c1113616980cd0a8110a61d180b0810f026c1c1808687370c5428843378d0225f44b442e592fa0b92166c3a3088a25ba151caeb1476141a150c9d71165096e16688171a2a0b9a126c0e105b20a8a0bbc17715d9069e46a88fa831b2214447412987362bb2013ca3114420fec3bb877d0662009c28083fb0b26167c2d2877d03fa2bb457881ed034e0b4c09485791552101c469844506fa116c0c6412987f61dec2d2802715da2cc40f681fd05a6150451a82c9052a291c5208a7d1136043c094886304f9069e555824c80ef23d4436826c804f10a42268337004e29bc33881fb152601dc0d382a10c0e11544be8681094901de578850114622bb422f8337004e29ac54983fb0a0216943be825b00ed01be576805905b201ba150c2b90541117e028876d06f6181c4be88c480ef0c3c1be8af1088a01dc18a8369100202cc3f0898f0c0e181203bc37d0332104c4d6402786fa2bc4222850107f6164c2cf85a50eee1df40fe8aed08be009c1fd87770efa0cc2013c0770d4e07b401342f7991e0bda19bc3fb0b4a1ddc3be833703d207ec1fd87770efa07f41988524866f0cdc3e242f78daa0bda2a1c8e10c520422292c37d15e2111428085930b3e16945768a830d7215e4013c45b05a606342f8802703711416222801b062a1bea22dcaed05a6009c22d444d9462141422687f88a0b0fec2d287770efa0cc4339445b8a020df42228aed05a60d1419f863900aa234c00d8a8911da0554282809b0c7511364e789a287370fcc1f78a5286e7264c4b9897086c7116c1cf8a808667235431484c2850f0a1c57842ff95260e6c3694287862a0bfa12dc3330dca11320c6c1ed15da0b4c2f88af1088a164c2cf801700360144018876d06c60c641bb803506e614944768287031a001c04d854f0aba096a29ec17d10d114be28084f7143d14a60eb81d311a50c6e232831b0d21061e57682d9030d149e2928377081114964b6862685db133c37541f38ace07cc17641cd95da07341858151009a0c3a28fc60712fa23121eecd6304da35ac16a41098212205c68a875486d712fc46b836b19fd02961ee80a4881b132c26785870dd61032042c3e70109147672688268a1b3934424450b9c9a1612279c7cf0b3113863e78e3689bb1c342cc42999b060a62145c28b1ab1136e1458d5a80170a2c00540cb81963562267c0cb1ab5132e065800a837f06fc2a444c3837e152a25fc1bf1aad0b3616684be89530b342bf4109821212fa0d6c17d0359129611a8798815324ac054423d868608f2058c92b016100be00e802e86e313fc1b84459925611621d9ca8f0765125e3468714892b2a743b042cb85961f7a247c1fb105d11fe49584e088fb1f2c406411580b60b5c08a86f885030a04576447381ce1a22074c0e90b1d118e4cd878312e1114e15c85a310e60034578443f92e625a2211c00d15e1107e4be83310a7102962c380a4881b23a412240a5814a09121fdca3114310f9e084857e8537358c136883e839f0a6c575417b82f605540e742ef85de0f9a1fac97d0d1a29e21f4c94115e10f9e267848e87c7023c39643ab8c6221ba1d0c8c7118a222c392421b89ea086a1cec57104350e1e4bd8968853f2bb427d815b053e0b7c02c86c886ff2a444ec819b17561c3a096c60702590dbe78d8f1d14161d740a48aeb06d7191c576432584d20fcc47f43078a3e2bca17fcaf106de0da2176c54d0b46118c2a142c7915e38a42ab42a1811e1c4a14fcaed00b213ec3914029948200a214dc50b0a190a4e43e81888127024c1f142898aa60b1c219851c8357118c2d181aa850b192c19542818302008400e801909e21cba13ac7b1122906ae0fc81aa84c32bcc3dc869484bb023c211424d869229f211ec5a70e3108d633286ca84232bac07380df147618042cd41e79482289c51141b9861e066444b83e883570e042b2418795da01643b141778d92090a0b4c5991c261c32007c1f703ea10840c285030086003a0afc5cd081203de1b7896c81e32bc4222824c81af05f419640bb8b4e079a058c38507de2232054c38507e60f9a053caf106320d041af40a58c7e23a2051caed02fa2432046ca2b10fa230a03bc5790a4a29f2033c18d10a1018e11e8af280832bcc23180b0807b25f41ec403995d6) (ReplayFast.packedGroup 6 0x1b72170c2db11510836106867d07710b5e57882128583031c196427d84fa096a151cf2f09410a1614a82848543204c390429d8d021c52149c85b10ca2c02144cf231de2190a142c6690bf109ee241827a849f0804127427d8c52215a042c1090c52021213dc62f04f5084677c821084f716d43d782010fae093e15a8f27049d097e2da87d704023c9c171824f894207c20dace970369090e17985b6846b0bcc78a421b8eca16da108c7651e29080e26585868017002c2c342019eb615b20f9cf5b0af907c67ad857a82cf25940b3896683b7024414e41b183622bca0dfc681048506b62bc82a0831f15e4289839082f706b4575413d8ae6111a099c2e1043504760bd8aec81ef03dc293411980421412037c06f15d9043618d8af2810f07c404340a3814606fa07dc4df051103e635089f48147096c25f40078246001a042c08511c100ee011840f014600ec2eb40a381462bac3bd89488147028c01182a2814700ec011840f15e60e240f9403b87ea008e051803b004603e407d846508ce047416b807f031e2bc207dc0f9147609ec50a887d15221d2c3ff860701f619fc3b5899102320434384870710c21e9208ec83b0f7609fc52485d082331eec19586450c2d03e60518aeb0076108c26884aa8047008c08c808f0f7600ec548842f01f22bcc051819315e213dc0068795145a268c3ed888b05a6249408e85190a660b0409483b4823b2a044e785c882332a44011827d023a2bca07cc0a309a200ea011caf101462bcc08c802307ca1edc499893513762a9434c823d01f1008e08c8af30d3225f42ef899100462a444dd87b707ca174c51983cd126a24cc3ff82350e861f0a08cc1190146168c57584aa82330034578403b8076084c578403b8232080c099811900760284051846303260b4c38041339376277c2e4411984062bcc08c846306ad04664dd8a2d1346273c2e4403b8232080c548868d0e9628ec303828512fa00ec08f83c9021a04f43ff411d8d1a0a4c51d8607050a1dac30d8775023a093a08cc0a30232118c0c982d30ba9046608c81330406181c05184f104060d640ed89e48267080c51d8a910f761d2c41d8af3138621f4099820115e504ce39f82110d0a19142b381330fc508061008af08407080c1098af084072bac578820187761edc499893513762a941f28a9101461a64231825f0406080428180f90e3227aa1ddc20515e2097e34c8463077628ac4c8825e88c7118c1098af088c7028c34c85a70b461edc499893513762a941f280f9843e03e218bc1550a9103e607c831686531a343bd8124807720ec3dd897d065209bc01d89f4888f0b8422343638f021dfc0f443178f76087c07f81e706c506c60cc831703610bd617a87a088bf15d4578899f0642111402b887684231d2c548883d1476084439f866a88b70df422289570022234210dc573043504ce099811685271a34195897d13ea191414986208647264c4b9896881f719fc07d8322887f39e421f445395e6054436684a2887f16ec1fb8e84886739e41df85aa87ef116c28643cb87ee1444580404d809a0f2a051c0a315d61dec4554183812e0fcc3a740a39156060c3c0877f15e21a6419889a905a6028c21980130f6d10ce3548854885f0e1450e40f98f7603e207fc993087d03d6010801f0a1503ce07980f5102103f607e80ff1021106e00b80190a15103e3dd8a1a880b384c45184af0a190f964bd849486b328b41ac43bb801a16fa127c83b147629ca0bbc24f04aa05da1d5c699135104360cd853f0bb9042e086810b10650d6641d877b14e50c4634385dc84df0cc44b3400784de001a13ec68d06221eec41e827d106604343bf83588737278c294435986621eda194c97d007a0fac30a43118f760ca42d18af106520d64579411386222eac08943598326081400682d3055e046454882bd13d50ca61ac85a515e209f41fa84970bce06543628aeb0746016c19486a286b32bc400684ab02310ca61c0856905a61d1c27688d0858f0b1c73643279a3a150a191c0fd0925044e08987b28623044c46442f580b6076c1eb41d39ac6074a151c7bb0e4107460e8819884fb00ec3dd427b907a2a3437b424392fa118a115c5150a3902ae70d80aa844f126424d824283a7235c2c6416391ae23d208ccaeb0e960ca2081c3430c7902ae270845e807700ec57585bd007602ac02d819315d61dec41e85fd0f6e1724198850104f6151a055c03b015620f401d8aeb0d1a1dec02d874b10c221644048af3145a2a440b189c902321844229861c815716f4575408b95d61d2c151403b80761a344bc86d70dda13e419189790d1a175c4b4403b80760e041c287b68077022c4c7803b0d1a24ac37689708077022c1138435131e10cc20a842f0822103c05585c7167e074c0eb868d107a016c36b86ed10be159c36389330206182437d89e3031200ec1f281a3012e026c2e083110309089e34686ed0e2905d61d1805b073502ae16b805b015605f418585010d4502ae02d82d706b22bc2045c5990206022c05585af115502ae02d817d05ae0c9c02d85990206022c055827d0b8e2a4c4be868d14fe0cc44998935150205d424a87430fc21ffc44584050c060bd445f822704560eaa193caf3064d09f6549817d05ae0c2c2808a7f126624d4483835915e102ae04580ab0b8e0eec4458a2b12ba)) (q (ReplayFast.packedGroup 6 0x23aa127c6a3115615a4169801103061d1c1a981b883b7057429141bf8d862baa071c01501c6008c57640e388021dfc3c081be802b2bc451580e303b6168c50c86a30702153400a8367094a15a43a38819037108863c08a1883b7076c17642058c46105a0edc5a501c505360a089bc81c72bc4071411b88da12aa031caf3145617cc43e89b50236018c183814d1005074e6a68c7b049d038e071801515da00342554003800621ca072caed03ae01440e540858daa323c63d8d55010a2bb2071c015056e2bb436740a395d625f4310401595d600542d185a50579005618d801480cf2bcc78284030c9d00565788357071a0054234846b00ce2bb200ace1318f612a46a6825f019633fc12d863f0b2a363447484dd0daa038c64780a31c36138428383bf15d6039411083f70b5a09b46b1838d0ad2005479783891de22bcc782840307b639e408c8183087e07841748aed0722142c68a81d31cde0bec7408205051e38a2093c01704c5039657580150f2a0e342a68a3b0c0e2bb4072868312fa0fec4a982f7082a02343be829511160d244ca812703b60ec2072c67b0671038e126838c802b0e34576862d01ca038c00a424d95da2bac16c80e1139a28c4194867b04990e36575897d057a181c046803d052a1a0409289c115d90c5e3a0838c857b181c4be83fb011a00f414a42a9859221043ee4263803e178459d88b8844309b46b18d4d18f6323c43d84c3078a0c5a104c26d1ac6353410484c3078a0af2033c7a702b615d416981ed00ce0aa41cb809b0442098a033c7a700cd04f627a813c862f353446e88a301ea03f418b439185a607b42f840e585a603921c7c45d080d0e363bb847c86cb31ec36a80a286b315d42f04345911626d2196ca310a3d0cae15b817d036503c657884fb00ae0d14078431b95d62104194431782921552184c97d05e50be634088951601028e6a68cff01460be2182c0570c6d0be6436826c85ef28c451f42f58a52290a179c67f07d60a741c686db0db217d43f842ef8d021afa13dc68104f50bb64cd829c85d7266c495885e857b353446e88a301ea07842aa429991ba228c07a80fd029217620e1ce29053219340e1428f851e0efc0da42899a9a0a2206bc2b701ad0a2647a823481630c54058427b92fa0fac01e86b484bf032c101424f9c26386c12742578d161332097c455033604bc365424f91461b5417741d398f6323c0e9414b8b5a1e74241814a849331ec17b42438f360c54205423585aa09b2072c5a7033a03941c7414b9df2052a102c5b511e23c9c10242079e4e09ea102c2890b5100ee31787af05fa157c17c8e810f3a00ea0e9c6d5049100ee77d8235018e100c7788f0700760c120a5c235018f090c127403b843616e42018f0680272bcc783846f04bd001e003801302960af40be875f110e236c10340079a2a00ec6c6801315220b4c578835906120bcc579898902960af40be809704ae11fc4e58207018e323c1f3864710ae0bb4474840d0ae6001c2ae82050af2262c36785910ac613dc2018f05065a3a8c1df8e791cca3bc417a8d010eaa074c27983bd0b56120c70980ab1c3618bc3d787d71e4e09ec7878ef90f3a3a0473688dd1c5238c212bc01315220b4c578835906120bcc5798989012e052c15e817d0b9e2a0c0fd82070af2095c06883170305081668a8f2f002600ec1698af106b20c241798af308062a444c48f05065a3a8c00e80971cca3bc40a582bd02fa191c6c6858f0d520bd417583651a02085c714847f043a0bb420685a1139623a41de8207035a031c102822a85e7025c2ba82f308b2173a184c39100760b4c578814b02fa00444ab8199062a0f0c184835301610c2601d814b07220f0c4be853885eb28ac54882d302fa1e24195874b134621f43e087bf091e204c4fb89f906360a541918601148e253c18482f4873b136c375439195e20d64169814b02fa1a8c45587470022066418a811906ca0d4c058436592fa14e21acc01315220b4c0a582bd02fa27bc443848f0fc90cb601d814b02fa21a218dca2d12750b8e7938ef91e1e09ea003c1d5000d09ee10d84fc809b075c16c804c835b39e41df827a829706b40a58aeb002600ec17184d10a1207ec18d42e380262bac0d682e312660cb2195ca31142a268c548832a86371d2c5488a2d13920cac49041ad80262a44575874b124221f4579815b00760b4c0a58a2d13922bc427d867b063627bc2e78a810e3a0e141908183135e06b218dc1fb0f821dcc26885888627112c2cf839c85c70c4c4a4877d152225243bb81e882972bac00982e30e962a4451689c91242222c18d82d315e20cac3e087bf065a0e140a58331147e11ec14a819f00fe288c0c2815514f6253a196c013152228b43a589c912420cac3e087bf0ce6273c511877d0cd50cae53f8a81029624d44e7829514450c6e1098af086271f042c442f383f61ed41b242e3832a064c455427b8b5609ea148c1f10569081630c81d280270814575817d05c6168c2d286a30a022bc4179869d05221dc44db801100260e8c38a42f380760814575831305a50b8e01d820515d60af42cb42e1927a066216bc4ff05c1081601d8205109e1a8c16b8a2d00760814427874b152224844d189cf152228b41fd887d0efa204c51f8a8485bb21944d082dc85af07e4579803b05ae11ac23484210a5a) (ReplayFast.packedGroup 6 0x2bcc19087c712fa28ac239804d03120eb420b81df110a10da026caf3034224d44ca87b90b96182c048871307f900ee18d8012802b2bc4579804d03de384c63d84a915da345413e84cf0406353431f85951aaa0f7426e8d631ad609b40ad80130022255c14f8c8f04921b5419988fb1c361384283803b15e60134576895700261a344be892b0aae13042ba8af302b613c419083ab01e200541b4403b88660d6477888e700de3a8c24180771296399405582130022004c579815b00ee252c75183591cf21b547098c7b077e18bc3d7803b09a20c24114811b1a02082203bc97d0d1a0fac57985750d3e0d445338385033e1b9c04d826080df2bb418f8af308bd013618d80128083038416c82b70fed00f65458a370bc9009e07d8aed09e206044ab802680773c1c037402786fa1114576832102b6223437d85b3095a053200ac4f704c202b42b0401380762bac303897d0026009c00a8af0804f1a8c15e8027115625544a9850115da1094209859f0b262bcc0fe888b0fc2077435d401580762bac00985a70b2216745a3801515da00f4425833500262d1c2ce83db15da0b4c27b859102522bcc34085a7002200ec575807712fa0a741a980ff09ae1a3c4a289a10e76022c058888d074a101c204824703b6173201ecaeb0d02021401e401595da0b4c34084f712fa0c842ba81290249004e01d8aeb0026005412682bc802b004c01d8aeb010a2bb405d81930d020aa401e401387b639e4026803b15d602144be8d8d1c2631ec2548d4d04be0d540658cff04b618fc47484dd1aaa181c0088c8f10f61b5434083651c3613842838433012a3cbc35182bd065a25540b68aed1a2a01dc35a82f71cca0684714885f06e60efc0208e31134218bc14c82f91cda2a1c00a8a830d720bf45508012812b2bc457684f7032600ec3408aeb010a18b436889c1057600f457682d3124a25f45758415084e1e54310812912ed022e5798aab0d022bac042897d1476181c196895305ba0c5c04580770cae121408980df0efa184c3f580e303ce091c489884b05f21d641d28a8708e204bc09881ba807b00f4071408b88ee0c5c4f04085947621f42404077931a214a009c2d306fa2bc408c844515e6084c27d88a706260c840a98ef104ca1bf4018801300560aec155404181561cf403b80f501fa052201dcaf1007601042ab403b80762bb202ac91f124500ee01d84f70082062c4be82b700aa11443ee80d705b2016426b86830d1e1c541c2892912622bcc0c3848702ba0254555838e80ab00443238e7900823a8c0268d8d1c2631ec2548d4d04be0d54065808505de12f473288e9077e13741de85ab00aa100c68a824900ee386c055862f0f5e0bf40458f05017e25f40208681009a015429c838506a600ec27b82b715561b3c22080b112ae0c3c3fd819911a210245908517012e05dc06087e90fda249a05fc555114608a4037409595e628ac54d85230a4227ec4d583af034a105a045c97d008201541778539070a0d4c19b8a2b007613dc0c58321017e16442ce84d7083200c404582d3091602543ea40bf856e1b3a04ac49b0ab6224a02ac041007602542688054812b0adc367408b817e022a037c8f11de20b8a020caed0a7900ee1ed8af1009a36340088aed0c8e353463d84a91a2a09f46aa8095057a34041738077019618fc4748e131c36138412f835509ba141c7518f2f0076100c03780d711b61a3c7328385015601047828ef1035900ee0268d8d0022025415e8d011e5e2bcc01d829e80df39e47098e1b1d46323c17781d31cca10fc1fb8e6d077e1ebc7408ef1029500ee7838aed0c8e353463d84a91a2a09f46aa82e700ee032c31f88e91c26386c270825f06aa137428384331cf223d47518c8f0daa0bbc47785d91c52070c7328229080a10fc73683bf0f5e00ec17e855900de106c079838a812b2bb429e408b87da0dd41a287e080df23c4063404195da016416c845102fa01bc020822701290156579857515e20c8440d84ef12fa14e419b894508b20e8c37381b1013600c42ba83470a060564130404d87b62bc40458af315221a0408b801101162bcc2c78aed01d22a444c482d30d520154340885512fa2a44515811f009a06940cc8119062a25a42148966822f2bac426897d15d61d2c51d876b025a045a045caf10aea2bb40ad897d15221a044c8816515da1a0407482d3064215d40ad897d01162914092416595d621343a58a3b025a1b4c188808c824b25a408ec9450ce902661c1809881d306540be81be811b2bcc19084fb0a1d022e576815b0aea0bd2026c5dd033622140b2401180222bc2020c17d0099005673c83bf04150046008808b002a168c57680410d061a34316404195da13dc54885a312fa0fac020808d15d9010636882d303260b2408e892b01d2095c1508040823b0e042b481831322187408e837f000a063445889b2823b2bcc0ad827481d32a44495875281c72bac14a8124811b0fd4011408b95da004400a83db0ad2022c169819308b5022e2d28aeb1462181c42680e901161d2c5488a390efa1a0c4d1866b134e0d7432288c0802300445758607002a21344be80e315d6181c426808b011a0a52071c64506750046576817d07b60e0412780e315da05f41ed85a5088a0acc2b4837105a60044469852910a21b3c0288855023a0afc27587a70632))) (q (q (ReplayFast.packedGroup 6 0xc3a067c08d01ca1c42063c32f00621ca2060caf302a213ec02c808d00fa071a01ec1ed146900e647885b9007200f415a40bf94d22aac579813b09aa15da05dc12b141e115c3a840ad95e62534512808c805301140eb802881570504040865c8117001c0fa83e281131644165408395e613c4233873280f72bcc2788009019a034421087b90e6501360f6863480671d54026402d914222aa012caf115562bcc01284fb15d9009653b80ab004a0e8c5b08786804b15e45558af306420024003808b0156009453b807b00122bac047802d08561a3a016c009008a0b14019802c80f72aac0458aeb01122ab45368579017e06640048007058a2bcc19084a7036212d429a851b015900ce4bf84110a7100b60828033005a0d82012c00915d60b14579849d0282020c28c853307fe170c015807b004a06ca056c7ff011e23e2055c08915562ab42bc80ad017603045558af301162bac2bc80ad0176002400382c50642020c0558aec818302fc1c081b0817f022455685790a6206e205dcaf3064200c2056c44506a5020e0ff80090106127428c87128157022c5758579155600240be82c515e60c84055849d08a6010c2e140ab8af22aac556808915e60c840cc80ab0a62170c2bb8057125902ae1c081b081170e0404583fb155606ac579408b8012001c5368a77174a2e74055808b14ee2052055c5cb0cf2002404782b903f215fc1d383b6811700242d2808b02061c62045c0090d662bb2044c009000e02245568579070223640fc854d0f3d018e4848062800f001c57640679c26019a01ec1f1011600f2051c69d0ee1027e12a82530e9d02764be87a881372bcc27784b8813339e41df88cc81270fcc0494095811e15ac2a8820c812307b440240859e0a0212045cef10c8502164788ef108060b8a005c28b001501560be805480ef058c2c2406f862a1062031c62f09061ebc031403b9de2100c10d82110075019e2a582c680c71f5c10d803b807200ec1484055832a2524575404d82c608d2020caed07ce0c9a01ecf29054500ee79382a280733cbc100402986562baa009c9cf0025009e1128af0804722ac515897d04421dfc137401589661ad2009c17302d627c2008ce79077e18ba004c1ed002600241ed802315d900265788013001228ac110831b0ae20f6c4be86a30d1a09bc4558747105a20640f188d28013004c008801500722aac3e38a81004e1c6c49a8a8712fa1a341f580090fe603fc01485f280732bc4009802712fa1a3401d8aed004600e416f809d007a255c228824300b2114427b82df12fa0a7429c86f1016211cc0e8818f094900f601c801312fa1a3457588410ed22bc42288af115da0b7c38586df064a064c2a083ae807724ac4b340399c2631ec2548aed1a2a09f42678203073a16546b1801312fa1a340138015007239942018ea3191e092401e86d50aae191c1b58e7900460f746b583bf1a9a13741368333077a23ec2d58e1b015618bc3d782fd00763c142da804105e63402020cf051ac600447098c7b09221a9411488f11e4e07cc15a81f10962019c7788ef8807b0c6c009403b804e004c5768af103020c842ba815b15da2bc44be868d024a0b4c5224039923e259a013caf1002a2bb40098011004e1eec4a18022804f2bb400a80130022009c3e38aab0e362a044998935007601045768013002200540138aab0f8e2a0438d8933126a00ec3708a9312c2064c346885d072a0adc32f803d01f611141a184f70642267c1b480311222027c3e486ad07e2171c187849b091215bc0a0803902f209c4393403d888a2aac3e38a81150e1c6c4b08935126600f41a184f70d1a25f40048a2b0fe6018c520800d1072198c3fb811510fe0f5412389170eb2081201dcaeb0146181c4208a3b137e166a013c34315da13dc00a80110076060442a802708a2016416f83d7009a24ac3e2806f075d01360ec81d506fa04f4224855d01f6046457f85c102420c92013cc7b09522bb468a827d099e353431f8d5507ba09b46b18d6b0daa0924647833311f6384c70d84e1002a004400982eb007601540e1843f004e3c14101859509ba141c219813d1cf2060427b88550c8e100c1a180fb023210240268d01117639bc17d8e8105fa16d403b8e65123e252c23c889f080e0b4457685290fa21f4c4448a8f123e1114346897d145602142228aed0bfe11cc462805b0fd60dd41cd83d6810b1ef445e835110e218243c5820f035e160c06788ea80ef0efc782855f036a23c479381f3056a07c425880671de23be2037ca93094901562d3811a809b004c346897d0c0e210451d812d130a1c1417f823080770c6c009401595da004c00a83db00450056578801100262bb457980150326013401d805908a21b84498828115da13c424384d709a6132418784e901320b0a026c013002200543708e79009a01541df8e1318f612a45768d1504fa133c1018d4d0c7e16546aa803b0c8e092414484dd1cca0ef42d58e2912fa1a341f58ea30daa323c3e3803d1e0e0a7407f858b07b226841e987f31c3602ac41c8e310c5e0f2c3d78ef105fa1f5c1038f0f1df208a446e860f09ce0d2c506404d8026004400a86e1088a0d0c346803b056e2174579832115da13c41b4835f01e200c402d865506fa2bcc19087c712fa28ac026893310fa217c30588cb12061f52026c37d088a) (ReplayFast.packedGroup 6 0xa468081ed1cf2247c1df8e651b1a00646a6828b014a18fc4748169121201dc75180090fde38a402f806b1de2323c47384830eaa058c2c2822b0022018c3d78f070076026403385550042142c4678e130c9901e60048021072101de0048af1047a28ac50c80770efa1ddc198407780122bc411e8a2b14322bac4998935043e14f202fc05f15d901d609d80b5076501ce05a857e80bf017c455864715d601cc3be8777083d01ce02f864715d628b400480d50572286401e40718c921962036caf1062a0db420c406b85720b0202fc00900be064c15c88b5084617b2030ca8314fe07ec036405f80c22bc42ce8591003234a469381e500be002422182b9011e2bfc3b7406195e201842d385a30c8e2bac123806b06420c5457981e1029207b44fd806d14fa2a0c291852b15162a1c09b8a470f2607ac334816680db15e4005812680d716742c8864715d634a469381e500be279c4f68385123e00241908315011e02541878af30292222c44789fb145a04ec4e3897f0f22254a030c9ed13ce0c3c030838512562232030c5a712fa14e202ccaf108a20fa2027c4310761010e20e88f280070ae400185088083010c575804100120ae406a85a5005a2bb42f640438082010c3bd8948808700243598aec80832bc411e8008807f002c4a34039926a1f4c53e40378d3a1a64292403380161182018c91f102900ae3be85e8804b01c4036865c804701d44524021800e0ae40478997001607b43898a9315022a0c3e689330b122bac40c4019800e0022005c0230042002c4998935043e22aa005c0210032008c5558af300162bb434c8af109f600240478321174a15e42e5802512ca18f4009808b15d50096004800705722bcc0cb8151011900865768aab15e600240058023004a15e457883210106023c010801909f6004c24b4025955600245798023014200640058af106422a9c5518ba50aca2174012869901fe28ac0cf863d0ef617240ce827f103a05bc0b68aed086e1eb402b887d008e010c35581cf07f20f02012c0d115d6010c0c88aec80472aac0048aad0032009431580070af22bcc783800b1a9a36340118e6500563bc41c283bf1d462bc41908e291cf21a8c17b8aed1a2a14045758d01042e203c14586470c7e029464788e902d21d5403b822b00c63c6c78e84b706a620aa015c01912fa14e2011c02315d9009e4be811d0539008e2bc8aab15e62bc41908019001613bc041802309a2261c009829c804700645558009011e2bcc005857915e20c84041819309de0ae4551802300a2015c2a4802100260c3c33080bf054a119408684bb0136070444582a710ea1a7450180ff12220e1c149402395e60d4c128402180120ae45798987004207dc3dc401585ae037424f401387461064355866f006215243ea400b95da2aac2bc8af100160054009834115e60c8403d80830a06002426b8936802b134c04d4013803215e45568af115562bcc190800b0106140c004808f002a0d041a38637004201ec0c985490126008c2bc8af115562bcc19080250016020c28180130d7224cc0d0839480472bac044833712d619d40bd83ed07e213140648279055d0086004800715e605440468079010208da00ac2b90011004e00c8a6912fa14e2005c00b12fa2512005c00900162aac5798aad15e20c84004857915da345400384fb1a9a009c64784510a7601643cd8361022228ac06088e50cf60732005c013001605a2009cef1155a0064012862b077e39e473289091d4638a45788aab00123c1c241802107460d3471e8693000e384c35188790e7a004403187af1e363c741b780391416004c04c8a5b119e11d43268283002a008a005cd15000e3534145800b048a0bc46c6863f0b7a085a013c28b008218fc4748d8d0b7a2bac68086470065008e5788451191e34040848d4d074600640128009174a34543aa80770d021e1c6c6896914d20d8c42e86c1106500865768579155a2aac5798af10642013c2bb8019004a18ac3cd83bf1cca3a8c7148e791e0e0084015801915560024003808f15e22bcc27d8579155a0c84027857707de07843cd8ba511ce01441b0803506f622ac51580270046323c088867b039900ae0318009000e2bcc27d83211c260ae443c873d1c7a106c285834f093a054404680bd00f201f432e81cb007e00aa013ccff1a021e3c17b85cb0741008e68a80411a9a1d5403b8d8d0d1a008a010c3bf1cf224242418e290456004403187af11ce00e420d80990d6e233a00ccaed155a2aac57980f115e213ec00482b901aa1114190857906fa15dc0278027145a01842bc8aad15562bcc578844506fa03c400480070572006401080ad00f2020401b833f0c6e197201bc037000e0ae406a866d052e197201bc57915562ab41be8af100320084056807d088a2bcc190857701b212b40a88009065e031401b8a4280c3031c19f81030cf618dc29b8a110b26167c16783ed07e20c3c57f8051028900de06a82cf05b6153c21640278af22ab45558af315e20c84222837d01e213ec004800705720354575817d004e0064010849d015a02ac0fb806b0cda0a34039402795d605f42bc8aad15562bcc5788321088a0df427d80cf155600245568af315e20c84222837d0aee15e402784fb018e0f7c0ab863b006e009c57582b9017201840cc8045086a1e8a013c02700a2)) (q (ReplayFast.packedGroup 6 0xa42bc8aed00120b140478011125629d417b81b906c606cc36781d901ba0832014c5cb105a043c29e831d12ca019c1d181b880432a4c5768a8312560082013c96303d900760048052803306643a38af08007002400c802d15da000c068831c80071a64001401995da00240698af0802325f44a2400d87b600345788aed00222bac3bd8103145a14bc08c801d00a2006200ec00d00222bac5788aed0012023c21a837d003a24d4499823d0b11007601f8013029e099c0f682d30b9900663b6837b065900460158af115da0024003808f086a0df4008877f0f020cc400e811900261d1c3514013861e066409d8060802300ac532400d95da000e001801915d61dec455400380120064575877b006600bc5498a2d06461e1401a803900322bac3ca8ea3004e1dc47328cff0066001c1c8850b00060064003802719fe00cc1c8826d1ac6353400681551a2a08747148af100be01fc42b85030c3e0e640cc83151c2601643268c8f0eaa069a006caf10022135c26c82b9001a17b2008c01915d6009c019802f15e20e4427b8011031e03e402d876d0ca20cb2008c01915d600bc01380330ef61e142a980128007233c04c80031a2a39e4778826d1a9a0874065829b1ac60efc1018e2900be215c30f82d51c260bc40b4887912121cf424180110f5e00a201cc9990b9605cc49a8933007205740ad83c915e607a44a781e715420e7c40e8859021500e62e582d303da243c007401383f62bc427b882903260b4c0128259135e29ec52e815f00de17ba001c03315e20e4427b85750642000c00c8aeb005e1dec3c28a2d1526277c4ea8a831392050c00740038106084c26984d10026000a01ac84312f606f2017c03307220064575802f11160272017caf1004e00bc0cc805100322bac3ca808f09ee0ec44bf8439087625a44a283a30e9a0fc401a84f709ae136409989b0806b1db41bb803502fe064c185402f80322bac5788795011e13dc017834709a60d04027801915d628c43bd8af1062a183451183ef111600e42bc89cf024a20d43ab8383027100e6578801915d602cc4458a310ef60c543068a230072015c3e880710eae0e141c187d9027205d441a89f513a2176a02bca7d101602c43ab8056809f24fc0274071856209ba02bc3a312d100ce00c8aeb0ef60e4a017c02f070a24fc3ab890b12d100be4b2843112160ec2013c019011e09a40198aeb011e0ae45788459126624d40038027152607b4017403380c22a4c0f68054804f15d45798a31034a272c0fd87d104960a140b0401995e22bb400c80090d7e0b14047872b126a24cc1c2821f004e07ec537843d06a209743548a2b115617ec4ab830f00f600cc0d284590d7a15d40a186d315e500ce1c286bf0032066418780b10746110c22789690ffa25fc05b8043115a21c4059865d04ca09ac20e81b6804f2bc40068af115da1afc3958019001228ac4998935043e22ac03881810f0a1aa41698385010e009c51586bf0286015c54989990446086401989c9114e273c579405795e204fc28181410302015c3338076804f1d1452f895b136e06641878315004d01ee04782cb01b610ec1db405780ae0144170818480e30064004808f058a1aa41c28459012e0fcc13483250aea15742b98a5f00e21d3411680c302462bcc33e841d0876222c41a89e3086e27fc1bc40718af201c203bc1850b62029a03ac673140901ce005840680d7023c03a406781aa028a001c1ed0005018e15c800880bb002c0e24043870a010a02ac0070f3d014e00389508097001c40c4043911624e43f04007800e002201dc1a9028e05ac0b886af139e02ea01bc03b006e00240a187ee807700ec54788f6803b023c00e40418e26241201dcaf10076002401b87ef0286153404782b903f20e040208aed14560154354867914e20bdc4e18aeb1116226442a4041806e002415c808f132e15340fc8381076e010c02e8199009600ec02082bd15d5012e01d86a311561d1a021c073076d00ee00485a300760ae44398aec807700ec0fc884f15d900ee0068af0806f001c004402b801208f4578401d858a050421e85cb0e89005e00b801d003e014a014c08515e500960f6859d02660e8c0014023832606540be894915d5003e495800e802b00a4575400f83da003c1c88af10032002415c802103261fbc005808f045e2a4c0e2801509ee002434b8019011e0ae401180250396016c0154015801e00645758818801f0064004808f0572019c00a800900420e14021891f15d600a4187808915e213dc0c9808f070a07d40fb8215001e140c1db8319127a00dc21c827704e6012c01d80a88087018c1328af100122bac0148199062a0ae400c808f045e154418780890326010c4464067846e07b2031c00900322542021caeb088600ee22787fd008500de0478af1061e06641da893d060a246200ac0190012023c15c80670076002449a802112660a5457884f70326023c15c801903da0b4c03f8015045e00dc2a980f700c61db428184d30b89019e11b81ec80c7016c2f4403b801228ac00c8af10572008427b833103461d0401d8a930aa624844e4888b03da254403f865d0a06005407b876d00a20c3c0cc86af0ecd00ee004808f0572006411781ec802b15cc00a4021945624d449980190012286433d82951a2a085c4a889351266087c004829515d6) (q (ReplayFast.packedGroup 5 0x22d42c8800d01a215240aa819309ee26bc00981ed062a0f441e7891c80270094094800b03da0f8411f8232801b004c00640158012000c00280110d3a03543f280cd01a2001c04781ed05720e14499893515e22bb416988b50326009400784f70b2226040a18129013e26bc00a8aeb002e10840d180650b0200640048af100062bb40078011000a13dc34e80d50fca03440668385004a0ae445a859105a6064c094809f002a2bac0a183a312d228b44bf80130086270a00cc0b103321fec0d28a93145a0a1436940178012000c00880d1019a001434e80d50fca0e145788aed004a003c27b82b9116a164416981930252027c00a8aeb02860c6444683a312d225fc0098975134900560048aed05a60ae400381ed04ba224c09f889d0df9004e0048aed03260b4c15c800703da09740478a9300d604ec00b805507da099411d84e510cd00460048003000a0ae40268aec800b00140004003806e000a006c0370d71001601b862a80071a64006400180022bac51680091432018c13d80d50079000601b8af10002000c004804502820c3c0a18aed1456023c008800500260c641878047003e0c0449e83b9152625fc3ff84c70d5e194419e40138026040400440138032004a002c00911560074001813f15da00b4210831c800722ac00e8aed0d461404016800300120004022808f00222bc403c800f000a19e4057801b063a1a744d44005801201e400786790025000e00880030012023c002843502762a4c162800700020114035804103d9001649582e4800700140048067058a27bc0fd8003055a2bb4169400582fa2bb2001c82d080100060088003000a04fc0048a2b0d46000400a8141004200440018005027e002451586a3115600b4000801502822bb4280808f125624d410f853d063a1a74013897f12d22bc41d18855063201a2013c019061e1d1c578402187b62bc44be86a30a0200b4166831900350076418800c8037215403440198276010c438401595da00b44558009030a068410f844c800304fc0a18aed0a02001c16280ef01d6039c000887d096624cc3358637030a108441a89d11526151457980490cf201ac2e089e4800b22ac51580070006002416280190c6e0c0c00d80070012000c00c863712c6154c162830315da00b445586a31456222c4e181350f1a08e400a81b303b20ea4271830d06b6007c002803b00ea0724198401b803603bc07580e710fa017433581e9028e1e34416875b091a04aa00cc8ab0d460024000804b00360c0400c80528037001c00480270d4622ac016804b002200241628aed003a006400d8007011e2a4c2a8855303da08dc13280210af2) (ReplayFast.packedGroup 3 0xaf10012000c0008aed03da220c15c804d0d3a0b4c45a85910b3a064c002808f09ee04a4003800b020e25a41c2800f12fe1f8409d8143076e088c2e681550ca61082003c009000600041d18aed0572013427b88b50b3a16441698193025200141c884d109ae1cec5158007078e01b4143842102aa0242003c00905a6001c0f682b90812066444887fb00e60c940a18a93046603b402189c280030024000800315da0b4c0f682b900461bbc018400b80121a7406a8964800b00540028009001607b415c8007048208ca002c00900060014008869d01aa00544b28af115da0b4c33c80070572))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808240800640000004000a00000000000001000a0100008a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808240800640000004000a00000000000001000a0100008a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808240800640000004000a00000000000001000a0100008a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 59, 76, 85, 87, 100, 157, 159, 174, 202, 205, 206, 219, 226, 229, 235, 243, 250] 0x40808240800640000004000a00000000000001000a0100008a0000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j18.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
