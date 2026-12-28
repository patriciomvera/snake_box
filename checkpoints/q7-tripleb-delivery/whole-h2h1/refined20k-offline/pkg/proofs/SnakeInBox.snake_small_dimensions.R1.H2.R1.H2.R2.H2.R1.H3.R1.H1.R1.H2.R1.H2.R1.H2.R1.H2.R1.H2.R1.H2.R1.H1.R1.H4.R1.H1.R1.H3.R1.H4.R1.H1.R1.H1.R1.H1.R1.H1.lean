import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11b806))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1ea3746a895)) (.fork (leaf 0xde1ac2782f) (leaf 0x12b826))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1181c7)) (.fork (leaf 0xf21a433865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4d897) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622b454831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c31843) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xda14426845) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x16e2cc4b837) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1021842c851) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1d439863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x79072)) (.fork (leaf 0x1da2f4568a5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c668cb)) (.fork (leaf 0x2d03a03c0700d219832048) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1d6394718c3)) (.fork (leaf 0x104a07) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1bc34867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1722dc5a899) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 52 [51, 50, 56, 60, 36, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2602c0380400620b816028) (leaf 0x1d239c72869)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c437851) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x107147) (leaf 0x4e01c)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d236464889)) (.fork (leaf 0xf21a433829) (leaf 0x12581a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021e434839) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1d239434865)) (.fork (leaf 0x1762d4598a3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ca1b434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x130830))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b435865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1be35c678c7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 56, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd619431843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1d632c5586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x12620c09803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b627c4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d42a835) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc56831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2444688b) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xb355f2bc)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c2781f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x5)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b232462889)) (.fork (leaf 0xe21a433849) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x20238440861)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe61ac31823) (leaf 0x120890))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14622c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe619c32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16626c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214426811) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce324638c3)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1b42682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1722a452889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xb155b2b4)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1021842f859) (leaf 0x11d80a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1d239464869)) (.fork (leaf 0x14224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c434831) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa212423809) (leaf 0x5d03a)) (.fork (leaf 0x1d62ec5582b) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a432829) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844f899) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca31461845)) (.fork (leaf 0x1ca1d432845) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da394668ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea39462865)) (.fork (leaf 0x15226444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be36c678cb)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe61ac33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23646b859)) (.fork (leaf 0xee1cc29833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c45788f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da374688cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e63ac71863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13583a))) (.fork (.fork (leaf 0x101153) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf21dc39837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x1822c457891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ea3646a895)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ee39c53867)) (.fork (leaf 0x15e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x109159) (leaf 0xb5563234)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742681d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3384f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b232463889)) (.fork (leaf 0xd219c32829) (leaf 0x124898))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc33837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c456891) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19631461883)) (.fork (leaf 0x1c61cc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5588f) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1161a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3a472865)) (.fork (leaf 0x20220430841) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d63346588b)) (.fork (leaf 0x10a169) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f43d86d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19e324638c3)) (.fork (leaf 0x1ce1a433847) (leaf 0x122894))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x10815f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a472869)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10c147) (leaf 0x5602c)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a433849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0x121812))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da39462865)) (.fork (leaf 0x15224444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1ba36c668cb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619431843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a899)) (.fork (leaf 0xee1cc31853) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x18620c21803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61b43582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1de39c578a7)) (.fork (leaf 0x17a2d452835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xea1942a835) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3384f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xb4561234)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c728c9)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x101147) (leaf 0x7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434867) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43b839) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d459893) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc578a7) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x128820))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14624c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xce19431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61d439853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214426811) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2cc52835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc56891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1722c454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1021842f821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6a054)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x102a03) (leaf 0x10de14426))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xce595242))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x118629450))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1d239c728e3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045f8bd)) (.fork (leaf 0xd619c31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x10e195) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61dc39833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xba13425845) (leaf 0x19222424809)) (.fork (leaf 0x17e2c45782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x2022043e879) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x108153) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc48831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1ba35462895)) (.fork (leaf 0x1de1bc35867) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6565234)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1742a81d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45582b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a232463889)) (.fork (leaf 0xd219c32849) (leaf 0x124818))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778ed)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c456891) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619c31823) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646a859)) (.fork (leaf 0xf61cc29833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda1341680d)) (.fork (leaf 0x1de2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x20220438841) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2dc59837) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1021842c821) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b45282d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1b63346588b)) (.fork (leaf 0x104169) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1d6394718a3)) (.fork (leaf 0x10817b) (leaf 0x134838))) (.fork (.fork (leaf 0xc214426849) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc59833) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca35462845)) (.fork (leaf 0xd219c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b22644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1a233c66851)) (.fork (leaf 0xe21b42682d) (leaf 0x129822))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722a453889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x10415f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x10a131) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437831) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x109147) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5582b) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434867) (leaf 0x12589a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023c440871)) (.fork (leaf 0x1762d459893) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x1da394628a5)) (.fork (leaf 0x13224444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619431823) (leaf 0xc4581300))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa25449815) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e31c61847)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x123816))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac678af)) (.fork (leaf 0x17627c4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822c4578a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2b44688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x11a804)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xe21a433829) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4768d1)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x116a2b)) (.fork (leaf 0x1021e43b859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xda1ac32863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0x1ca1b432863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x18622c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e29c4b837) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xce19431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61d439863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x105603262))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0x1da1b42682d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19626c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xb1d5c2b6)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842f851) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x16224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c428831) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6704e)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x19e3346588b)) (.fork (leaf 0xf21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718a3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1ea39452865)) (.fork (leaf 0x19226444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x118a2f)) (.fork (leaf 0xd619c31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39853) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1de2fc588af) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61bc3582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x2022043f879) (leaf 0x1358ba))) (.fork (.fork (leaf 0x103153) (leaf 0x17a2ec568ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1822c457831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x10c145) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1762b4558a3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d64234)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ba1742681d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x20238460881)) (.fork (leaf 0x1762bc558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d232463889)) (.fork (leaf 0x1d21a433865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622b448831) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xe61ac31843) (leaf 0x120810))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646a859)) (.fork (leaf 0x1e61ec39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1de33c6584f)) (.fork (leaf 0xf61ac2582b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x12622c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd619c32863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c629c51883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021f43d83d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c31827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x131832))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1622a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x10aa13) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23a472869)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c434851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5588b) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a433829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844f899) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d459833) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0x121892))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea394628a5)) (.fork (leaf 0x19224444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619431823) (leaf 0x11f80e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2644a815) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61dc39863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12222408809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61bc35863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ea2f45a835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae31c61847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1622bc54831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235462855)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x2023f46e8bd)) (.fork (leaf 0x15e2b45588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x104159) (leaf 0xb4d62234)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1822f45d8ad)) (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d18f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c43786d) (leaf 0x12c828))) (.fork (.fork (leaf 0x104147) (leaf 0x87)) (.fork (leaf 0x1762bc5582b) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d234464889)) (.fork (leaf 0xf21a433849) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4748b1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021e434859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xea1541a815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1288a0))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18624c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43582b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3d85f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ea1d439835) (leaf 0x105e04406))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c4578ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x10716d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22c454889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xb2d5e2ba)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10e1bd)) (.fork (leaf 0x1021842e859) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3b47586b)) (.fork (leaf 0x1a228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be35c63897)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa212422809) (leaf 0x73066)) (.fork (leaf 0x17a2c45682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10317b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762dc59893) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1a433827) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0x1da1b43584d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1171a7) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(bitC h 29 1 0 (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61ac33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x115195) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc31853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2c45788f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x10413f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x109153) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16e2cc53837) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xe21a433865) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c457831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ba35462855)) (.fork (leaf 0xfe1bc3584f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762b45588b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x28f2127c55516410936589882d0d11092e5908ad513522a7211dc9a11346036211cc72b162908de3818b18842f2adc2b78b2081ab09b4137827301b60e8c06a8b2a842b085410b80d684632acc4cb8aa4845b206414f8b148457134c26c8b2a84532d3c122422584de054412342238ae209cc12140d589a60e941b140d18906121406d40c981a2032406a8b2c8443112422380d684272c6c1c489891625084658e890b179e243205acb130d1a02d4344420f82c60d72105c26f04cd012e12f82650096082613880da840f0a8c40042039ea628447aa420184822d2c12241ff962e153429d825e83fb3a644798e9a83f71e143c18b2c83f324fc49d80e083ef26b44d580d8817b02f406c41f39aae35b20f7cda304ea36920f3c92b174a24920d2c42f034907967c480f11f15078e4bb818483bf195458941dd9d2a3aaa077cf0b01de3c320eacfab03a907665c3855681e703cc7da41d581e63eca0e9ca0b14122cb20e8c4290361073e2ac8b6f0a9d06f65008b1e83771a3c5ce869083732b3c4198b0281872c5439580c30e5106de35d80e0836b2c6c2808384836715b410c855483632c842c081a4835f1dac3b78b2c835b3d4c2438f5481e73ebc0798fb0814b1eac3d480d88033006405241a790fa2c7a0d2cb2104320692067c0cf01c106962b58556834720b440141a19636067c5be8382833f0e1c58d41978aa62c820cac331065a035a0c9c17308e1062658b816704d1061e369875c830b24a45e98926830710e40c0c5810a9d05fe4b68975165905f62c18b1682f324c40bc417b92ce25845964179926a03820bbc765176a1d7a0bacb171642153c015825e82d32c5c1348b6504c905961da83b301ad058e1c6839301b505867e88fe0821b0434705415f821a38220aec10d1c0d056e0868e0481ef03dc68d415381ee34620a6c0f71a2d052e07b8d14828f03dc6894101820234320a2c1011a15050e0808d08827f0404683413d82023412082c10519dd04ee0828cec827304146754137820a33a2096c10519cd043e0878c8c824b043c6454123821e3222090c10f190d026e04d8c6a8213042462d411f82123162085c10b189903fe0858c4a81f730f407d80ff185d047607d8c2a82372c2417940a3961a028a08cc95517b2256208bc97312a50456367876282271a7434f8b2c8223387c43e8e20821b37fc0008e00820f26d44db80d8820b338c0748ce48203340468180fd8db62c5c0ba8b1e81f333c45ae8cf281ef343c0768d108017002c6648cb680170444089810f191e040c640810d18e20424630810701f203f4080810501ee002c7ef8fdd17e1002e0058bfe81ef03dc6064105820a305a080c101184903f607e8c3481f303e46224107820e314a089cca3192504466538cb481f703ec60c80e5183503ee07d8c1c821f320c0758c848207026c0868c6e8137043c088810301fe03ec61f8c41187230b46178c29183a026c60d41118216313a087c10918b90436086810b020e3142086c10918bd042e62380031891042662a80e718ad041e07c8103188503e607e80f9186503f608080fd1845040608281011829041608281071fba3f6c5f7410780162ff2082c0f71815040e07c80ff186103e607e80f9184103f608080fd1825040608081031fb63f645f6410380162fea080c0f7181103fe07c80fb183d03e607e80f9182103f607e80ff1fb23f5c5f540ff80162fe207ec0f7180d03ee07c8c0f01f603f47ea8fd317cd03f60058bf481f703dc60140f981f203ec7eb8fd517d103ee0058bf681f3301407bcb0d1801002e5848bf2801300245cc800a81eb00245cb800a81e700245ca800a81e300245c9800a81df00245c4800a800f00245bb800a800b001459e800681db001459d800681d7001459c80068007001459b80068003000459a800281d30004599800281cf0004598800281cb0004597800281c32c3c5858b2881b72c345848b2681b32c2c5878b2481af2c245868b2281ab2bdc00540d395da002a068c9930015033e4488006819b221c00340cb9096000a064c8410015031e3778006818b1bac00340c38dce001a060c6e1000d02f6354800281771a9400140b98d46000a05bc66b000d02d632f80068167189c00140b18c4a000a057c61f000d02b630e80068157186c00340a98c32001a053c615000d02863098006813f1844003409d8bd2000a04dc5df0005025e00385dd0009025600385db0009022600385d90009021e00385d70009020e00385d50009020600385d3000901fe00185cf000101f600185cb000101ee00185c9000101e600185c7000101de2d7800880eb16ac00440738b4a0022037c50f001101b620e800880d70ca40024069864e0012033c32500090196191800480c70c840024061863e001202fc31d0009017618d800480b70c5c002405985a6000202bc2cf0001014e0c2800480a30604002404d82fe0012025c17b0009012605e8004808f02e4002403b816e001201bc0b5000900d60598004806702bc0024031815a0012017c0ab000900b603e8000805701e4000402980ea0002013c06d0009009603480048047019c002402180c2001200fc02d000100760028025000d006e0028023000d005e0028021000d0056002801f000d004e002801d000d0046002801b000d003e000801300050036000800f0005) (q (ReplayFast.packedGroup 6 0x32fa0f2c1e504fd0a0e141827e87073d447b243819e9e3d921bfcf511ec50df67a78f6286f73c9c79d43799e4e3ce21bbcee902b90dd675f8ed686e73b0476a43719d7e3b521b7ce951d590db67378e8486cb39c474243579ce23a1a1a9c1111cb104366e5810c86a3373408642cf9b3e36d215fcda11b6d0a666ba8d888017002c6b242958016358a07dc29501f6326214acc951959043e7dc810e82a73edc08741459f723ef209dcfb71f7904260848d4c823b04246a5400b8212002c6a7410b823a34d2084c2950276054c0a2810b021233f214ac11d1a710a2e08e8d36821f3eec08740f39f5a03ca13fcf9b04fd0a167cb82ce83cb3dcc0f242839ee207920afcf6f02bd0a067b6815e82bb3bec0ae415b9df2056a077cef701de0a0c78240ef81de3c4a088ce1b0221052e70c814a8287385c0a1413f9c2604fa086cddf021904de6ed813682433764090411f9baa047a13ecd41028f04b4697413d99a603fa096c26b04fa051c09e8cf519a204b213ec27d1a4109ae65d8161992a32a2049cc29012504966138092821f058408781251f8d043e0878fce82c3058413581251f8909ae0878fcc83cb07947c382811ef907960f28f9082bf057c7c282811ef5057e0f28f8e82bb05741418f0882bb03bc78b415b82b60a0c783415b81de3c520a6c14d05063c0a0a6c0ef1e2104460a6815b022238aa0adc28b1c7105361428e468297052c0a681111c5105361458e3682970a1472241438286052c0888e2682970a2c71a4143850a390a09fc13f028604447124143851638ca09fc2851c810436086813f057e37ba09fc2951bf904de0af8137057e37b209bc2951bf504860ae8121057e37aa090c2951bf1047e0ad811f057e37a208fc2951bed047608e814d021633e40a1411d84fa349207fc0ff029604fc09b8cf681ff09f46914093824209ac049811f01fe047414c4045808a2c420d5ceef1dda06ac77684011ddd06ae4b48b1c835326245894053835206ac029820e8097012c58b414181d206640b6814081eb03d457c425d963220b43ff423184ba28ec2848b1a845309bc0a882290449082e1188b20838f2c5c0b3820a83732b5458f8adb03262c5a004c0090371060e0c18b20838b2c540e28b5b038d0d3e4018b18817f03ac05f434d8aae2c821a5c54f16410d262ac8b20868f11c458f43458e622c521a0c3db16390006000884c867f27ec58f433d94062c7a19dc8d316350ce607a85a8866f038c5884333900a2c62196c80116310cae4848b1c8147077c051432991aa2c6a193c0e902810c961ec8b1c86470f7c58e432181da1bc206ec0dd1621037e06f8b10863f0014195431d88e62c7a18dc47b163d0c6623c8b1e862f11dc58f418b81da062a18ac0f10a39072e0e58b148627071458a4071800601c20e0c1c1162907260e48b14862303a4355426384c62c5a132c265162d09861308b1684cf099c58b430f87022c6a186c72f16290c2e3948b1486130e2458d430586fe2c6a17fc00916050bf65508b2085f72a7c59042f78aa22c82179c68f16250ba6073862a85cb1a4c58942e38d122c4a16fc69116250b763458b1285b71a34589413990062c62091c7ff1631042e09c812319b2329c65b8cbd1956042c64941238246329c655810b19250b6676181f91d89070e0e18b1481872c5411c80c30f0e05e216bc95317aa256216acd510ee2354a169c43301ad04563b48114818305dc060876d01c10b465358a3b17ae28ca14cc299187509fe13f8fa4859f09fc7d141238246330a049c09318cd09ae1358c7681ab09c413780db05da03541b142cb9efe3e041658509163d0b361218b5f048d0b2e7bf8a6d1f010b2673983951ce90b1e76189371d890b164bb8b1285870d6c030835c85831df410680e1000a036a15fcde5054a378a15ece7311c639d215dc96912ca0cbc1ad42b9905a1ffa15bc81110010ace0b9847885630d8c5a0835e855f05ec4ac42ab926624bc596418183022c82154cb1704da099a153c5010322133a152c8311631073e0e78b20853f29ac0c3429d81ee08020accb1501ee0a6c0e1410587d624dc58e4103870a2c6a080c475163d03e6388870901b103de0ac86c11629026e73983a11ce9002e07c829d01ee04040848cff020a002c649809b1936329c657400b994e040c6588cc70016338214ec27d1a5103e669e8d3b053a34ac07c8d2c853b042467d814502a604ee13e8d26821304ec14e8123198e04240818cb2853b33740918cc1196d048e0848ca7195d042e07d8c96821303ec04d8c9c81f7048c14e829f0212042c14c80fa853f024c634429d84d631e214ccb131872182461b42959be2001c6f9428b9c5a001471742859c7622d471e42839dfe25e477e428185023dd452d8f7685032c547ba84eb1eed09fe7d082171f3d04967e080f51f85043e7e480091f95040e04d8ca1021e09ac0818c7c8137049413f8093013509fe1358c7a8127318c588809318c909f668e8b190e32347a088c27d1c42387c0888307163d09f658d8e1f10f6388213dc271048609e60458b1084bf097c58b427781b2229c4a9426b98e6077c63a42699cda3a047418e731cea399c5c28e5c84bb28ec5ed8a3484b73d4c2468f5484b3278c5e789e481831d74060875e84af0ec41d380da84ab2a74590425384d22c5a128ca351782) (ReplayFast.packedGroup 6 0x124e2c38b16892314245408b1a85470a8c58844798c620bc2223cb1715aa0fcc223442185361082174c7930c620ba20b7c18d02dd0f1e1e38b1885672c7c2c082b284b73d4c7aa825b08f108461088b1886231e4435986fb0621046e132811a85830a2c160448f916622c406c415b9dca056a246c64f0309120e022830a835706ac1bc41a383462564162427984062c7a0a3c13d028e07cc0fa8d3e8347150c293848303462c545ad8035074a09e41a343f187e20b1c58e402f805e00cc1214455932a29a41e544199e520e7c7b081e501e610640ea828502be3d6c7ae82031e7e0e72116cecd01df115477080ee8347150c293848d16262c5c58c827b045a068a246c701163104d650a8f54809304d458b403b807601241214035806a011c121440b8eda102a245c8ff1206277a063c0c701c10fc676183f11d89122600d801707da2c42219cf291e623d341c1812501e610640ea828508660a02243c8ab12fa254a241cb170a4e150c00d801104120804588448187fe0c921ccce73170a39d20a6c3990299072e589897d05c5072658a81cb1686072223fcb1f090a05ac200441f81b222c44a94037847e00dc12242699b2e36b2083c269083d000608388b1000108261378208868f2c44021829b01b90c661a3805f063111f601c835a88f725dc16b41bb83762c4a105cad5041511e62498b2a88ef0a8c183c1a31631069e18381a688eb0d7c5bc835c804f13541074025804a009c06e4473889a3cd2238c171080111be24a8a11163d11b607b89dc88cf229c15b40f184da09cc1d2896502f603c426a8b2b01aa0ea4233446b9566265c23141c3962a13740e144698826000c06d446787a200fc06a411992b2046410944658f2a2ae4553446393c22ebc4f341c38086070a107c32f041d09de08b8973115a09da0a4c149053608fa230c953074e22c4052445f854608fa22bc81901ba00fc58844498dea068a189c99715aa2a9a106ce5d163639f473f82bd1c920e22102cd511aa6081410680da809b070c026831280a308fc028824288370bac1b143c18c0e0b6a1bbc8ab056d0d26590834908920ddc1104349964215b41a68349043a05921bbc16507810c1e43d830716350d4e07d8cb686830d645c08360859715b41a042b792fa254a0d5c1ab06ed053620d81ab029903be0d580ee85170b2c145411f87ce047a0a1c3e70285052e1f3814a825b0f9c1a9411d85960472085c2cb0215024e04982cb0259042616581088533024c16582b6828f0b2c0498146827b0b2c049813c81f70b2c04980fa8507002c14c4125824a0a0a0f2c12503c9057e092815e85030494140437b88360dea1bcc41b06f1056e0d5815a82bb06ac775815c88ab106c791444d88363c9215cc2b91631111e58f844582e6099a1a2c1ef1b6108e658a8345175e08e21d7cb1500860a6c1d7443f9636181c53c833a887b368c1498da488770e4c01f8360846308c451d8a6b163d10de07b86bf048d10d6416876488673d7c7b082031e7e3d1a218cf5308263d52216c093059604f416a81f288570d74212c38f07222caa211c16306020c22210c15708410fde2ba83f68843010c27281cc883f2c6c1648e80882f03cc14281d508310a565088497163d002e1658295083e34fc20e84170015107e08e800a883b07d4695441b9e320c9c78d42cb99e203dc679412585962c6c5398f808127024c022812488333efc08744178216042219bc031005e0cda20ac2d51a59104e50d8a1901c10336066833c85bb029c05682dc85e70bcc05082e2882321e4503433f963629cc303833a819b033419f440f8d321a5c596439b8736036a206c5810ab5102e3b480e087ef02441fb40fb994e03ea204ce511ccd101e7a98a1b1ea9008e19b802301bd07d66a881f51aa5100e0bc81e7030a21b432480e088032c7c0808b7d06310fe67988f4687ef055c11f43f58ad6156a1f9cad50b0e2c7a1f7c60716250fb66678ccd025704ac09880da87d73aec76843e79c1a099470740ab861602ac18643e1820a036a1efcd811b2d03164ef80c513cd0f761728ba505b50cce2b682f685e3193c174426590c60bc458e426389ba010c1ad413584c62d841324133826a04cc595421182462eec19940b7816e08421edc70b0e0e03621ecc6ff0df603621ebc0d7042a0f5a193c9b9164211144d78b1e82df05240b7832687af05240c6832687ab1c345398a3287a30d745bd8360879f26644cd80d8879b035c10a814083e3283450780e0838b2c540f8804103890f2e3808a4b147d0b4e21882d2878f2094407834e87832c842b6821f049d06ce0d98b20877f0a9409143b18886110406b43af962a13940ab83ad83822d9c0e143ab83da07c406d42fb96422acc4cf82fa874f22cc4a943a592d2100458e43a192d2259458884dd00860d721cfcf2d1e910e767968f42829b3c7c779814c87333b2476e43979d3e3ae21cace9f1d650e2e73c8e8c87133934731413f9c9a39a208fc11f027d0e1e6d48dbe870b36a46e242f99afa364a17acd7d1b31051e0a38d6c825b04b46a442c19a62352215bc12d1a8509f66988d42828f04f413e8d58827b04b40a38d44825b04f40968d32833b2c640c8819d056e2c5213fc777040a0b02135c50d09dd058628682f881ff167417a40fb81f632f407f826b19a904f607d813d02c2))) (q (q (ReplayFast.packedGroup 6 0x11cc21980ef1d9a3abc75b43678ada024412140f989221c342a888b111660b741868479074a03e427583668267333c0998ccc875312441b3870d0a9d0e5e1cb849a86a33af4768430d92ee2562143c2870a7a09ca144c93512510a1e13983a9074501061448287084900de2728041006d09fe13f8d5081a30f9c7ad407d9ea60c347aa403782ae15ac01b80d0800301f403f800082230d44088410d821a0442096c35102590516086812c81e703cc0a2413b81e604ea1b7c51306dd15de2898ea88a2f144c753411d823a145a084c1090a2d04de6e481368a2b357428a44d189a22c6a0d7c701035d038e15180e28a3b147458c451b8a362c822bac97716250cee19d8b1a837b06f458f44a3893e128a2b9c0ef072e3b322b4c5550ad115c62fe82da834b15b40d2455b999e33342ad83ec81732c7c0de80b904b1063e7688eaf1d7506360c7818d01ad15be10482668067097c019826688332b7420c45698ad22c4458a8b1f16321c342ae804306ce25a44ac8977162515a608b8b1a870b36b41c243a3874608222b2ceaf1d6d0c4e05283128ac703dc11f455f92ca25dc4ac452392ee148a0f9c1f305e9139e04484e6867f2c6c455833e8abb127c4ca84a2867f2c6c43c833e83eb07d428a45199cfe1462274c163080510164ca89de870f010c20284e906cd047e1c3811e8ab7001411e4559915615421ccc14b1e950e1e29a83868717392458d8e5f05920e2a106c519073208322abce670a8515564b288a112a90aa658b82ad055114466e38136852b3d4c14a8f5481a310a406885108aa7356c28a436786ce0d6a2a8ca3717be28ca07cc23b01f228ea2a7c49f133e28ea20dc38d083509fe13f8d528a93068c0b145439cfa14621b3c36706b1150608981f087470e8c139453f84fa07ca29ec3fd08050c7e1c6831e84c32db4130424184822d6c121453983e6360a29ac1f305f114c67298e668a5f03bc7288ecd1cce3adc292ce7d0a323a8a257ceb7045904866e1812086bf036c0b1831e808301041c9835e883f127c51d440386c62d0c1b043399ea603ac7aa4115822a13e458d8116822b2c4425f81150a022c6c4558b19163e124419c8263068a2c5219ec1f706790ce64b988ab12b90a86150840506710a7e1c58394835f086c091411596321c3458f8b11097e1244589882d12ee25644a9896112ce098c45988b1162a0a7c08a840302f22b2c56e848d035e12bc20f452392ca22844af42e98c9e0ba228ec82d05722f1409c446593522b54232451b8af215841a6438b87120e2a273c08102f219240f14419905e0bfa20acb190e021e54196416982d20f2e0ef89228183045407085fd01810d164ca83ca851f34fc14c81f3082a051a142c85f09cd02b66d1828f1b49028605080ad0ebd075614281d4828f0d14649814685270a4c20c4433852610ca216c345192610b21c5ce8907150dbe744836e83bb3a240ee40939926024a14ccc93053104f6649813c81f7324c07d41f3868a07ca141c3450505002e1a2800b1aea362a079c29301e5075614981d48a333a247484517868a35ca28ac3451ae1144e7448e928a23055c2b5845c867f260c19f44178526079420b450f84322c5a075c29501d6104a1c2c3850241143603283248a17127c51a450996fe0d62281ce5d0732397a149c293163e3e9c5718fa885273e9c2498fa8851f0a4c14780da868b359c10d8d6886572c5c6c78d9b0689086e10d8b16816302c419543e79e8e3b341f344fd854604e227dc041072611d227bc041041d13c62398f4a88fb0ffc23e44ef8f5a1322168c70d05a1139e50689e689b70e1c08f44d784f6009e06d803f004d13461978425165613cc18444cd872a0532264cd7903de360413441cd875605440e644c79636140419783048283053c0a0435386a6324a261c96512a912ee24a8e6a85bb1e443c980d88513058c1448424837b06f45e9833c853f2c4c2fe829f02ee036432782dc897303dc0ab89de84af39cc12b8e74896b04846d68dc287cf03bc798412187ce048208fc3e7023d04de1f3813686a30f9c1a8410d87ce0432237c70d105a1d7a169c2d309aa133a083ce6d020d11a62ba823e852b11bc14a80da8737093c2618196861b0a5423440c78156031c18643398ace0ce219dc8ad0c0a0cea04dce731cea026c1cd431395660c4a259c80f102e2cb2131c3a512ca098a03dc07b00f209da234c46f08d112be3698762895b193c17144a7814a0c4a0dacb1b02c606d2139c27304da2caa252c8b306f108c627c82308943128458f44a3892212a451d41179156045a250c5070325127e2758a4b16290f9e6e882a31b9d04261f381090666351a084c1091abd0cce6a88d5316d634fa11ec69b0d4203820d2c091053608fc5b6823c83272c7c2c08192817f2c840b28332801f0694590400d801e003458f83b10b0205c4080403581b60824047802f806a00ec01780be893b28f45de8a3283eb34b41608b151ab635740fa8d3f04f9126e07782c71d9907ee0fd8238889b1824589442b812208fa1bdc17901c221b4495437992ee254a15fc2bf1b36363a069c9df01a6278a115c22b085505760ae837a828705741bc41218242050a08ec11d1abd0f9e0848d6086f711341bd414b889a3cda088c14b07ce044472d44998296395a24ac14b1ca912462488a6b163d) (ReplayFast.packedGroup 6 0x2428082090096082406180a90432146c280800f0ad605045bd82e70afe133c51288b11166066c06a80d7053a021416680cd0546120c1e8404b81be012c58f857f02fa139c178896712c209940f1892311de069c43c8103084a001c5148a2d08c605b616981d2824f0f4c1e482f680970d340e7804b07a6016401580ff82360edc053c0ff077100a64bb82d712b20e944a98b17043209942808029000600440098015072600fc013835d09be049c58f82b3094203d40d381df125224d40b64029962e0864280817912ee0b5c4ac8953001200041328377014e007400d8028814f22c445980d5145a28a451284e712c22c5c10c820901be029c10485970b320e9410c856b053a08040ab815501b6068c13d839b05460a5c2bc830b084a01141e840a7813e147c0be829d0402278c4ef80d3141207c4477848d03ce02ac0d3829b02a2029a0bccb1f056610fc06f416d8826038a093c003162e086413284e703e2038c24681e303be087c07acb170b0205cc12f40e391de05e435d89dc814f09ec0da409f962e082427383a512ce25840e3804b04ce036c0ef803101fa022c0f18347037a23bc0f889df01ea10dc053809f054608e2066c343084a0a5c06e8249024e033206fcb170b02111206ac81105ba0cb2066c15501b5002638080088133086458b400980122c5a030c05b00c2084a036cd8104d20482004c04f0a020864066844d000200244bb84e7043209944a9895900da25841d280990b0205f406182f1040d033658f82b30b0205cc032856e8187137415340a989b20a8204cc05504ca14040e7834d00b2085c04c834d039e0214016802b02ea01240f0822f0152133a04cc3cd14960262054c35501bd026607b840480db0864000856b05ee050402a805901ae00ac04280e7001e05f42bf81b1009e254c4ac82d7074a2dec17682a101aa0332004c219089a099400485810a3e139c4bb817d12a6256416b896100da0bb403083a105e2081a036c967089a25dc273804f04ca082403680ed02ce06241bd81df03c60b8c16f81fb104a20cc054845308b60aac100818b14a620440f680c280db013c104844d09ce099406d808b00da022c027820900aa116c1738201079a0ba404c80cc80db07ec0ef864f04a603f4525848f116607dc0cc86b5062207c412081ff04f500262cb859904320154027844d00020994280897712a625644b08967074a071c004821708b2149c07a82e100da085c4a980e71496123c4ca819c80db035c1e6816d044e099a004c4e7032e01641e4833d032e0e940738085001200b4015800500ca016c030804904be0e8407e81d702e60ddc2588a4b091e28a445981f706120c5435a81bd04e6031c03680e2867b035c1db816d0776097c133801904e2028a178c64f12ee087c5048a0b03e202ae525848f14521ad405584b305a720cc17f42af85820b542a9421f9496123c51488b303ee02e2103c96712c225dc0f182e311de209441981d3132a118a0ffc2a3015507ee4b3896112ee078c17188ef104a20cc15581d314a611b44ee86bf040103360668252833b1ad44ef40f58412036c025808b0062077c1a381e305c60b7c499882510660aac0e98a5313ba1aec21b8179054602a40fd40cd81fa07840eb81990842123c5148a25116607dc0668311053a03d415180c6833303f451488b3067900260cb802b009500065898701000210e458f85370a9614ac1e3800881e309bc23c400180022c4a014c05b0369000638080010a5a14ec2a683c900b215141978501162e00a41e380010a5a14ec2a6800880532c7c159817300ca11ec4bb8b1112b20e94014895900ca1404227846101e2133a014c11b01fe0ee41db802b005a00a402481ff04120a9427e80228013002458840f5874a09ec028802681e30e9458b83bf040e067407a400184ca1c0407885330a52151c1e38b171622002425081a700021294052825c81e32c5c280832f01e2267c1328a4b1566277c35a819915660de425288b1094d066625081a700020de42528977061a123c05282f10c9e23c449440098e02099400482ed02f50026004846a82f72c5c2aa837908ca129418688b1014a0e941df820701eb071c26b40099412282c5258ab3001225c44bf81d3096605ec07a400992a60abc514800881e31c042b58b7b099e066c0cc83c7043e2c5c1fa840d0afe0fcc58f837908ca25dc18689a9162228a423082a1010a00245538207155603c4166419985ce0b4c0cc80d688f30554100443f80ca0822119cdad026d089e1138233032d0f9e1a983e6886700ec06d43ef9d020dba15ec2bd1c9107260f681c887cf0b042a941c3962a0a6c0e141cb9636397c1648556821f0fbc0e540f381e6043a1edcb1b10f2260c21f43a98c0e02d20a9c82d07b612b208ac4991cd500de08a8036827704ec0a9423d999e08f46664387971a0bda143c0fb04f903e67408516806f155458c8b151622010c08b8b1b006e0ea44b4830d162500de696810b0212002c1a982c10ad2141c69f827d0a2a361c15f8b1909221c342ac8e5f0aa222d41648b1516223b640218e49058e3d9c58b8d8f065604b41b68db90a2212547358e8106de00dc07c8b12806f14141c384f5050e086414d8e5f0592392426480370242394473385430aee0f9c1b38e9887cf3ca41b981ab1f2a3a8c75e8ed102b6)) (q (ReplayFast.packedGroup 6 0xa8c13b80cb059a131c5af808506060f3203dc07b034e0c0c10a844702d101ee18281b908ce01ec46181e7014a23bc17e4099964211845168254809703c4017404596222c4c04c804510221e4c38080d4808b012c0228099043601e421780010a0215ac58b80f101ca13541588549099d012e04c804b10221e4c38080d48097011404c821b00f210bc00085010ad6039405580eb09aa027415182970e020ac4267813907260e342cc8b17054a0e8c21280df0af22c7c0bd8196808b2c4c071800100f213540c88237013225dc4a989590576011402587910f26123a025c4d505620e341c9821b0ad62c5c025820905460a74512830a81d715ac10d80cb162d038e0728b1281331c0404c881106590266589832d16220a8c03c856b000202640728b17019703c426a82b107260e3401740c782e62c5a03ccb1300f225dc0b740bd83ba0dc203cc079162102ae26980a987220ac203cc079162502762cb80a880ff298c2594041871a0e4c020407992ee25644b38079064e10e458f84e700fe193c24688ed11de292c231817905e62824419818280ff1c04000897712b2098c4a9807908722c7c2738961015501e61a9800112ee25641318d2b055e0b2404e80bd00f201fc174864f091a0c4c47688ef03fa2c5c6c78f950992139c4bb8a4b132a031c0bc82a505e502f604e800112ee2564131870112ee2564273896112a602ae52580aa813b0394000897712b20e9421d89530132140458f809d0c9e2c5c0c982b3034e0c04494820911da037c15282f301d62894071409d963e0394000897712b20e9421d89530132140458b8193056616040d383010412037c02482a503be084417982e3125203ac04e88ed11de118c06580bc818f3ca476c82c71d5e039472483530516042400582af1b0e0afc195812d026e12541b281dd06e206ac101809912ee0ddc4ca8e5f08c639ac07a8e811e7a145c1be8ebb1da2056c2398f4b1ebe105c0af8f5b1e8e3cc40778ecd1d6e3a8c0e58e511b720482055c977132a123c35a8259141a282450580c703e202ac56e84b281eb03d44f989f7079503361d581ea80830334020418988161d9a0c1cb1305e6078c41282aa82fb0c0406d417983e2279414281b6805f082401780da826b019409a417596421184125416d84de05b2000cb1312ee00040b7cb2108c20bea0b6c271004d050609780da826b016c18e410784162c8207fcb2b04e60a5c12140e592ee0b5a06ac977065a254c3c8848e819b0a4414680da80030004589409f843a05ba02bc1351ea500060008b10805f022c01740298c9e248a004c8ab08a900066c78b1703de002465b80fb0516042400582cf1b720ab415a821912ee0b1c7578057085e10e458f8b8f01523ca419382c9054a3b640008f9504ca0b5c4ac89530422329c7248961028a0ddc72f836d013e099474c81fd0052240c2468bd310ea118c1ec8a09141627b409c82ff0965027e0ee837103561c0426284ab149622cc458813905ba0a8c6bc809f1b0a34ac6cd82af1b6203342888121092a394408380e480af0cbc07f80c31a56042c084800b00ae0b2400480011f2a099458b8d8f03de08641678127196e36e474c80fb055e361c1958511022232dc07d82af1b7225dc1638eaf1e520a9476c82d712b2254c1088e49194e12541b281dd06e206ac3808377149622cc51688b11cbe03540668e6b1af204847408e5101cb072c07240ff813236e400482a50422165c2cc80571e520b2476c80011f2a099458b8d8f03de0ab465b80fb0516042400582cf1d5e0b1c4bb82d712b2254c6538e49028a1c041bb84b10996292c4598a2d116204e472f80d505460db46bc8d851b3636c428884951cd63a041b783710356027c69582af019a048472881cb01ca3a641e98091091603dc22f40e5858e3abc79485171d763b440ad84731d463adc76680ef1e623d341c1829301ca292c4bb8ccf199a1a8434d813106723d7c20b815f1eb63d1c79f81f113c6038c35a848d091d03960a6842d072a0be426d838a813f0e9419783a1013e10942b0827a819b13242778ac505ba032c4ef409f865e010c16181cd041d015e00482a50ad60bb43808555035e0c3409c82a310222c5c025c3a504f603c40134009865e25dc16b8959074a259c4b0895300122e3c04c80a908722c7c217832704ca2c5c025897705ae39240048db9162e07bc1a9828b0212002c6c782cf028a25641d2895301320b241638eaf085e10e458f82031e523cf41938ed900023e5413280e7010a1c042558377149622c4459848f01aa397c35a8d7906da122c4ef8d851d32085c6cd81dd1b620dc428881ab092a0df47358e810a2e3aec768815b08e63d2c7af841702be3d6c7a38f3101de3b3475b8ea30396394409084c9055e34ac14d8043044a09ec107404b8442039401c8a4b0e0212ac4588a2901aa0d74161839307220e3c104809f0af215fc290817d16560a74003816d04b100a61e983c911e6093c0be81e6801f2824505854080130cbc3808b17043225dc004800112a6256416b83a50052049c007801d0036016c1bb81b4801f003c0088013072600fc013835d09be012c0018b170432099427381f101c612340f181df01ea087a025cb1f094216040b9818300ae05d407f400f80022c5c10c802912ee0b5c06180a90a3625641d2896112a6) (ReplayFast.packedGroup 6 0x7920eacf9503a909a61348b12808f011c58e41eb83d62c5a0a3c2ad028d0c46188831a855b0a2c15640938126154a199ca6b0e1a28ea18bc1dd06e50a3658f844105190bfe589897709590aae1998b1284a325dc518895282270bbc128400b80160aaa02bc05705fe044c18b43359ea63d5420384970ab50cce386851c8637397458d81150635072e7298e6703950c8600e801b04ad0c76008801304ad0c6e07c82bd05b10c5e7a98f5500ae10c450b840e836f06dc2ad40cd8e8e1d6c51d403380660332148c2911d450bce6a382f282f326540bc43159d3603e2169c54305a50c4608a831085b3394416c41f38a7207ca16fcd8105bd0a7e14f814c85b30b0c16c4269905a09a208fcb171b1e07bc08f40ef81de3cc2189c56b00950c4616480f880db07bc036430b85aa14e46dc8b171b1e365c165c1ef0969011e04882ca8063011c0184305916a06a44a94303916a0e944aa42bb9ca20aea09fce53027d07161578535091209fa0c8cb15032213740e242ff9ea6285c7aa42fd851609f4696408f84e2023a16ecd3f05b90b6607c82d90a06399a17dce9912063a6a17cc543070a1022153c38d054d030641686f501810a2e14585530a2a0ccc13342f5807e0f42077c0ef04163b32179c553083a03ea178c535083a0aba174cb1f09f20662144c64905110b9e58c86f502721c7c3b140eb8b020864075427584ea0c82170cd8d0a690b7e6cb823281f703ec2a9851506660a1a16ec2a11a8e145413e8d2d050d0b6e58a8d2b05aa0f9a086c2830219024e150809285b33a0c28b42d39d0615da166ce8306dd09ce24c82728587126473642c1892a09ca15dc4951cd904866d78120823b04746c242b7823a361a005c11d001504260848d84856704246c34147828e0bd2157c14705f10ab60a38d8285170d4c160424f86a60a2a07dc0fb058107d60fa8b1a810f020c0434035802e00d2014c9770051043615f824f0219092e386824a85572c5c6c781ef059d0a8607d828a828b36e40a282a102120d4c1454239962e363c0f78238854f0bb415842a19b1e2c5c00581ef059d0a7610c80f0852f02442b68149843a05220dcc0fb1a5606e2142c285164108365898603105a089a03ccd511aa601e43be83388397072c1068542852702442344221964215ac2148219008903ae2b6822101d50a462a185190a060e22147c09100a10a3658f83030941088e048822284eb09d458b4285887206f20e0ce5f16360b241b6405380a60702108c1510421097e12f8b1884fb34fc16a8254849f0cac2884221849e2e3c0cb40358022006c01a412d825a0be2057c2210e1a098405784fa84f729ac51f40ed81da064a13bcb1b10f229e419d409f8886027a139c35706ca140c735426987822c4a133c35304f90986535870d083d097e386825c84ab351c2a9425388922c62128c33508f9092e53985588473366c6d84137914204da114ca490451062637a8188836b0b6c16f81df036902be45a832f0aa1003e58981f1001e15c2043cb1b1626021c2ff80af0651061e5898977105a2c6c1ed810f0c0e22b4453864f02a6061c06c422982ea127c11c40f58452137407a841b01b5092609880dc8473142411c41bd964216040de4243864e12ac285424182c60c04081423d82a213a210ac38d042908e624f817506b5026e58d8e5f01360db211bc8ab07a9089e1ee8b12844b1c345358a3282ab055422e417b915605ea110c4dd065e13ea057c0b505b602bc070421f865e2c6c45a82b6842b0bac1b041778bfa1db40bb421184320802107c4870aaa397c72484ba84170b640018192840f2c540c881c2840b22d444b81ff89ba010c16141fd9e7a27c479f41fb963e1604214847e83eb108c06d41ed8002030c58a4031806201220f5c26104bd079e5908387049d078638680a483b31be405241878c0e29e40c341d785360fda096c3530259051e21681471629074e2498ae3163d025604a8089047a2c4a0e7c1ef162d047608e8d510212042c6968d2b16d2354a0e6cb1514b613b20a9c153162502ae19780aa81870cbc06141c794ee10620decb2103b20d2a0c9c1931d8506e615781f480f300540088078836f007400b8078836b0a9412f41b1875a2c520d7c39307a103b607682d8833b124451d412d851e04b20cdcb1b033e2d241844179949605e20cccb1f06362d9418b418b84de07b40c541939d8a0fc41f0418389ba11d20b7c16f163d05ee4be895281ab035451b41759496010c58a416f860212820b4c1630082023e0478240826f2924128412d9a7e2c5469582d50a7d04a658f858108e102964ca80a481d72c4c1bc80eb16321eac3d4848e81eb1374008801309ed03ae58c870d04b9038e14d842a808b011459040d597c628d2065c8b3091e08ec0ce408d962202341fd812901b902965358a3a81330c9c24e8bc100f7292c51a4079840a0b5458a4001865e0002022c581032d00060228b210002204420a400196261c04022897700f200042138175163d0006022897702ea01ec02280e500022c44590897700f2135415883790a020da40dc809880f70114072800116222c844bb807909aa0ac41bc8501163e01ec1b581b9013101ee07284d516220ac41c68393162e0824590897712b20aec01c83790a0201ec26a82b1071a0e4c10482a5077e0d3c10d87a90f56)))) (q (q (q (ReplayFast.packedGroup 6 0x584212802280573b6458b82ab01de3ca475782c71af232dc15081090472363c0f782830a2204440e080bd03562c4c72f82c91a5603ec1ef84b5062204ec1f584db02b613c41b481d5194e0aba011c11b06c1006658f8b11162e086458c8581069a0064151829b045e2c5406f8701054a04e200cc023163e2c4458b8219030216041a682cb02de0a3401581bd16260edc18683bb074a006419b80a2809325a41864023963e2c5c10c8581069a0b2c0b78049162608d41048023061900ae58b8581043202140158b1300920c34117802304110b2e58d811683cb2c640f68b1b02f62c4a0afc36505da07941ad834302bd0b0e17982ca81db0e3407641e586d60792148c1f90521062e0fc818a812b03ec04a427585d209d20b4c169162102360468b10825f04bc58842bd85860af2167c21903f2146a0e5c2cf0395075619a8b10839f0fac204827b04b504966bc81ce821b04340e040f386fa03e409283eb01e6056c1b881d486d30df4092836906d703cc0eac1f903a9089e0fc8226861707e418542ed83f20bb217cc1f905f1096e0fc825a83cb07e40f2413b83f204ea03dc1f900f504960fc8124836707e40d9434f83f20d3a068c1f901a103be0fc80ee850b07e4142422183f208820dec1f90379079e0fc81e6808b07e4022412783f2049a05fc1f9017d0d260fc8348830307e40c0434d83f20d3217bc7ab16410b960fc82f6832f07e40cb427f8f522c8213dc5250451093e127823902120aac6bc42078002081a0bec10b04aa0f7c76c8eaf058e099c0be427596360b2472f8e49162e07bc25a84090a4a35e408f838b058e15ca114ceaf058e12ba102cb1107fe03dc114827e83230144219406380c60c8a07ac2e904322c540c8820501e9023e1ff829b011d084610c8393071a03d20fccb19162625dc386846104b905ae0b580db00d6143203fc931126601fa0f5c4ad01b104c6098845683a32c4c4bb81d081eb082414d8211005d023e04780f483c7265413d407f80fe030200bc011002e006c01741b1949606c205bc6410c5e02d4172894b016d018e03180468283192427381e3163a07e4048856d05d61202046c3fb011a050406e40ad85b202b407c4169996e05a2056c0ad0709077e0ef8b170b0207aa070c1f108160384367827484f71bd4525827a839f07cc0e74249962e07bc6c78d790542042411c8248809b127c5248a4b02ea013216fce49059205141b6424981f60b7a0e7c233039d06c658a829b093e05d40d8424785160f7c6bc82aa80a7000469f403d807a0922026cb1506ba058c0a8804d00a6091a155c2ab1631089e278822686a70c4428180f885870b241a5422786d60fe416140a1962617f4050822685db0dac161c2c305d90d4672f852e86170c5c1a881ab02b60df4278812506d20bb60ea80f2859736e4165832b0a220b641858ca705310ba658c82aa859f14c4164852481531384054417d845a14d4167416b963e1004174816b02f9015e589805703a210c2076c04309ca0a9c17680ec812b025425a4147963a0b1c76c825b045a3abc75b41219142130a04ac121012a051a17cced906da0c440ee83eb03560d4a13fc48b12b1025604a827e85e32c4c4be83a8836f0b1c1a84169853232dc5898535036e05a2170c38b09990b2e17982b6824307cc16582e1024102b6190831d01590b3e17c8eb6848b0fac16782c70489096e0ad825a838f25d40e3425b82ba096a13bcb1b12e609da15ece5d16360bc41a582bd08110d3e19d831b069d0d4e1be815b09e20d3e092836903aa03ca166ca6b132a0d4a148c2d3057e062c0d58e9b06fa0b1c1b7413f827e0a420e5ce5d0395062e169852503160b3c1a742459d3614920d9c2190b0206cc1da824485873d6c0af418b9d5e0b3209dc2c301f20fac0ad815d0a62149475b822d07320e04092818b02750d3e0d5815b069d0dc6278836884b70e641c0812501e6062e0ea83690316096a1b7c3eb024a056c1b780f2869f13c419d836b06d20d3a1b7c4f106d20752179c2dd05420bca0f2cf6103c9096e7b0825a82bf3d840af436b9ebe07921b4cf5f04b50d967998f4686c73cc41cf42c39ca60b0a092cf6702490afe1f782be859b0b3415f41dd83ba0afa1a5c3ef06e10bc61668370853f0fbc1b9416d853e05b2122c3631641009e14f802682d30bc40964041808205a40a8824480f715b410c804501d601ea0d6c43903d9024e04982fc831706b41a541538e8e054a0b3c16703150d8e1d881bc86b706b47944357932a0cca167c565059d062e0a8818a8607000469642419636090406d429f89aa0cbc176838d06c5074632481ba81df074459040ed86060d62068c22d01de3cc40768f4701a20d0c18e829e8397072c75142f985f23a8a19ecf33067903be7af820301dd0d4e52586f914750ce619d838104f3080c79f41ad835a09e217ec24f05f90a0615b832a83b3292c0ec425b9ece0a02011c3a5004503b60af825a81a30ce407680d086973ca41fc425b83ca0d2a097c295025e096a03dc32700f503be79f8b1f1ebe3d847a98f55080e3d1c24b80ee869f0754079434b83aa04ea049c0fb083a024a18dcf3106350d0e1ce8f5c8297052c1bf433d82963d3219dc47306fd0c6e2398f4c859f3af476942bf9d760dd2141c283059d0ab614182be824b3e5409241e59f2a) (ReplayFast.packedGroup 6 0x39241748db900450016380803703523abc000802911422c6c1c6801f001a2c741638e991cbe0c8400d805505aa001400081d8800b2c7c79f8581000a2c7c02a8f3f05aa0b1c16f8eaf017a392419082e901da10a4695816f1a7e00b2002cf29052a292c02e805b00ca0014248819d064e100407e8b131a7e0b5458e82c71d32228416f8eaf017a392419082e9105a00b41738d2a800b2c7c002801b003a090409a8b13089a03f441680390869016e58982e91af234fc08e88a105be02f402484031a56042c13e832b00b6099c092405d96362c7c180801b003a12842838173064e090406681e903be093202dc8a11c9212ec07c83eb02860da42788ed902b500de0008055006e160458f81d900aa00dc2c08b1f001a2c7458d8029114200041c6801f162a010c4ca826106ba0124589403780022c6c01488a1071a007c00d801d00be003458e8001163600a4450838d003e00dc5be805b163e0ac42b4849f0e0226540ce403789222c6c014838d003e0034002819f0336113401b805c80bf0c240fa805b163e0ac44ca826080bb2c4c416846f12ee00e605a840a806f113458e88a1071a015458a803700ca2c4c248870d008620b4024875d06ba03f4251855d064e0402003cdb90969000602a8029114202745128a2d16360e3400f800d163a001c0148b1b11420e3400f800d1d322c7401c805d001a007c0148b1b163a22841c68e99003600740d48959074a0e840138d2b1e520a54000405d8612016c02f82b11ea6137426a8d2b1e520002003cb1503fe13741d080ed00860ff4158895904ca016c0d4806109f212dc25e84ff09822c7c16784d10386056400384b904b2034c55f8a0902fd000676c8b1b1cbe228416f82c706423924174800105aa0bf46bc8d3f023a0cac1338125097603e418b81ab03e628a40028eaf07d6056c19d80a316263cfc27380c080732c6c450838d09520ac40328f53054e3ca402a82e9013a13cc27f84bd096e0b3c09984f91e7a2c7c58e80011452397c16f8e491d3200146bc803901820224040814080733b6458d80011a7e0b1c72f832103de32e416e82c31b720c5c6c781ab07be0df425a84090a4a06dc0ad8229044d00a600f800d163a00a458d838d00722c5400d801d12a606a40f18b1f09f207d201cc3a112a900a601484910e1a1542014c01f00521c342a84029963600a41808a6b163d00a601481a912a500a658d838d0611007e45a895312ee2c4a006cb1b00aa0ba42b6809107fe0034037801f00be01ac032806907c60ed42aa870d00ea2c5401488b5065e065404c81d901b900a602a85551636085410981030072254c589844d02ca03a4247864f0499007e006805516360ffc17482190aaa0e34175870d00ea2c5402e80ab06820cbc01c841b095612c400f8285069202fc18f8b1f03a603a40d381e3091e00a4589405d80aa0ba458d801d07fe00340378555071a0bac3868075162a006c02e88b512a625dc589405d842a106c01c849f014a02a402a83ff0ada0244175830100ba2c7c1f1816500ce0cca054c35f04262c4c05480d7064e127c19940d7963e0ec407380d681530414459849f05d60e341748199003e02a4246848f03ee046435a848a81bb2c7c2c081710631035e24f8119120623fc22580ca81ab23cc24640a5893e090c06a8b1f0602066203ac2eb071a02442b682970086100c1ac88b50662138c1218165003e0f8a037c075001a015458d83ff05d202442b688b51142085420d80dd0072010c1aa806f162a1c042518327003e0f8c0b2806708a2265458f81b30a0a01cc0e6826b0b46166a03ac95312ee2c4a033c327132a04a200fc0910ada08641f283e9078a0b940cb807500e603fa006c05507fe02442b6806307660ed4175832500ce01ac082805d003e06a4182895305ae0d8401c80d701d2003424781850c9e2c4a00fc05507fe0ba4048856d05d60c9402e806b00ce018c1da83b3003e015458d83ff012215b4175832500ba01ac0338063076a0ecc07788b511420d8420d80dd0072127c06b870d014a0032077c95312ee2c4a00fc30f061222d400f80d70292003458a8a6b0689037625484bf083502b6455897312a5028e1748d791b72047c13a838b07320e540a6815e810b08642b580ef044203c4042409f84320c4a042c1a301b5015602a827f05ee123c1bc8b1280ab1c3415c8b12806704ac06e402b8e020a6c58a4019822e2c4c1648019162e015472f8033162a34b41558b11075e3ca46bc810b021208e46c781ef050636e428881110382021479e89950432148c4bb802b1d32049c10281a4810b2c5c1558db91af2042c08482390a22080c1638eaf04323b640f78d8f037a3a6405e81ab162632dc291820f01f6392407c83df07d612d40ad840904f60d3a019c03300ab07b458c403383b20062015cdb9005500b66bc810b021208e41638eaf1db22c5c0f78d8f04ce05f412a81250a6a096c1ef84bb015a0faa015ceaf058e0b7c05e8e4905562c640f682c90032008c0ec8d2c80473b6458b81ef1b1e0b1c7578d790216042411c8511097603e41f5825b0452149420484b505160f7a00ccb1704322c7c0c08019005a2c44165828d1b72045c0b9858102de141c0f2834d0ace06f474c82a901de3cfc1678b13009200ac04f8043031a0f5c0ca8055076e039401983bd056a)) (q (ReplayFast.packedGroup 6 0x12d2009c2c900aa0ba458b81ef1af2363c14180010026007c14a800b163e3cfc0fd8f29162632dc0bd82a11b72006c0848e990472144408881c100473b640128eaf058e02f410781ab01e5007e588870100561c4c0234019804a155400c88b500b100661c98b170096086c016801f009a03dc0008b111c9205140098025022e026c72f82c71d5e0e4c01f804b1e520b24174895912d2259c1b0835d04ca127c4f189df147607f417d80bd004600941638003162e07bc6c782c9037e34b45388cb700ae091c1248018804734ac6dc8022803f000408b804b1e52086c01e8b1700aa002c58f858107262c4401f80150026086c02781b102e603342ba801f049a04ac0ef81db00e100f602682e9162e07bc17e8d3f056e35e41958d8f07be08cc5888e49028a004c04d8e5f004a0e4c01f82c912b225a44b38ca706ba127c51d8a7100163cfc01282c71622004c00a83ed00060ba458b81ef1b1e35e45898cb700ae11dc096823f070a024401e405992a60b12016c025162200fc00a89a3005a01344a98959091e25a407383610792016408d80a7076d01364bb8b1280970154017800b163d00160008b11000a036a022c2c7062d000602a843d00022c540228d2b02161c0424483f1004a2c441748d7902120ab458b8d8f04720864138800d16262c6c72f882d059232dc07d8249022207046dc813900520a8c653811506ce0abc74c84db0622072c14f81b71db2056c79481ab1d320094072804b07163cfc1cb8203069d012e0fc8146808b0154017800b163d0066003801880032c4c00085230049004608a804480033abc24483f1002200945888e4905d235e414d8cb70542042476c817b00aa2c6c72f8ca705920b7c0498db90656144458b8029041e005c0008409057a15b479482d303563a641f5852502b608a41a7827904b5005e10c8016807b3a6400c4033858e063a00eceaf00650066204852506220c2a005c2e916260cfc005870d1631002e58b804d00b6002c588856b053a08645898477002e058c58c8977004a2c440248953000222d417a400196220034000400b803234fc65b82dd0502002c58b81ef1b1e35e41ef8233022207646968287000e09cc58a8b13004a139c00e82c71d5e080c4ca8f2900b6157c76c8e49194e0b2415d81c5006606ac01a835307d6056c1a782290a4a04fc20484db1cbe08dc6dd401d867e2c4a00cc03d16322c4c02d8b17004a2c444ca82d1044a0ccc45a849f00321c3458b82ab04320094588856b054e0a7423b80170096058c01f804906b900660d882cd01ee2c5400e8b1102ea127c012804906ba0062000c001013d016e083802480a3086c12f404d804a22844b28954806b3a6401a897712a500d6588805b07fe2c5428780910ada0a6c45a8035009a005c58b403596222c5445a83ff0ada024414d850f047e03dc0288025162e00d411e83c9005a122c186405b82420092028cb110536055c149821b04bd00be58c8051114222d4017802516222c4c024805d1156016c58b405d807e06ba02dc2e916220004042405192a60b12018ce9904f500be58c824b16350066155829b02c601540458393071a2c4c028804900322c4c155829b00aa022c0248347162e08640178521006100661a38019162e0864017851f0061006606180250031014602a8b1d0ada084458b4047962a05440e4404588120a4201ecb1b022d00ee794822700123cfa01ccb1b022d00de0f58b1280670d2c15f82c7062900a658b8d8f00d9009601280551631009658980291a56042c14582b305d235e41958b1904962c6c6dc8511021a2c545258357163a15b458880911cbe3b6479f87011d3611dc28780510066009475780e512ee39244a98b171b1e0b2425d88b503de091c07c84b503ba102429282451d6e096c1168ec303260f0c21d4025963a00a458a8b190e02292c1ab8b1f006e2c4458e82e9012200a458a8b190e0211dc28780330ada018c1918191004a0c7411f804708b63ca401d8a4b06ae2c7c0f3836704960c1c695810b05160acc6bc832b1b7214440868e5f1db23cfc74d88b511422c5c6c78e4903de09b41238457007e12ec25a802108ea10240d08073031601dc097403780f62c5a019c3ff1621006e588800505560864588820906ce006c1518138805b0c9c4ca802c805300a40728b12805b011458f40298052015458c402985d22c742b68b1105360244287805116220ba458e856d053600b40148035162d00a658d81631cbe095c1748b11163a075c794856d01c60a5c14d80911af239240a283ff00863a6c01483b51d5e065423a823d042a013465b81bf07860fb41508d2d1d8604241958db90066144458c8b1703a20d5c65381ef00fa3cfc09e809505f100a65888e49028a026c12b8b1d0ada0a6c04883ff00c60fb406d8b1316321c3412e803d005202cc4bb81ba80532c4458e83ff01220a6c01e8b1b163236e472f8029194e39241748d79196e0a8408480930656144425d8b1d16222c6476c81d71e523a6c0e88b171b1e01f40f783df096a10240c58f3f14d602ba016c24b163100a6106823a803f06d4063401d82a226540d882591422059a00dc2a501bd00360bd8b12800b02b4000cb13001a2c7401488a11636001458a8d2d00860b1c74c8e5f05be3abc05e8001071a007c190804906ba127c0f08f3f1142) (ReplayFast.packedGroup 5 0x3b640098f2903563a6c16c82d51a5636e4757855b041604f41f5811f02b604fc75b822d004e0b84002402f962620b40dd810f05c611340988240802b2c4c0288b17005e2c4458e82e900022c7c21c8b19005a008c1ff8091013a15b4589858101d60a1401281a30b322c5437a847706ce000c111826d02d6005401f808d045500be5898377163500b65898977116a254a00ec2c105760072015c031163900a610c8b16804f000421c802307fe15b403e814b007613541778027090a0552009c023000213541ff81130026059200fc2db0002008c21c82e916322c4404e82fd003e030c0288b1d0b3215b4015400d801a2c6c5888b19196e36e400082e91af200b400c8028805b32dc0008023065e0ba46bc8b1d0ada2c5c0148219011e06e2015c32f0536010c0208182804b0004011832f05d215b4047400180022c62005c0890015008e0728b12804325a44b28026803f0a2c18182fc8037014c696401985ba0c0c07d401385d215ac10e814f040205b401c4011962e07bc6c784db194e05a2005c0970d760382003cb15163a2c64416817709ce05e2002c33d1e52080c19c836305d9000e2b6828e800300041258b1a800301541748b1703de35e46c782830432000458882c9002634fc005870d0496047458f8f3f047200bc7948003052a0bf41ef8233022207040028b13004609bc23b83671d31000e008839300aa004c0058b1f005e0ba46bc8d3f023a08e41258e5f1e7e3b641648b1703de08646c7802500063abc16382fd0aaa0f7c72482df005a08cc2b684bb1d32007407c8007039d004645a805880072c4c00f8cb70026092c72f813705be392402a800b05d235e469f811d04723cfc76c82c9162e07bc6c7802505e60f7c11984bb0042000402a80130e1a092c09b8011004a012402a870d1622006c525844d105a04dc1c9803f0006002c58f802f1db200941b082650246006410b80cb018a279c05b80cf0161008601a80f9000e01142048525036e08a412d401f809a254a00dc02116221c3476c805507fe15b4048801908ae0cb2008c2e9162e07bc6bc8d3f023a08e46c782f307be08cc72f82df1c920e4c0058b1f005e3ca479f8ed9059200940d081a90036292c1188103034e3abc144807d000e004200dce5f1c922c5c0f78d791a7e047411c8d8f05e60f7c11984bb05be002c79f8ed90592009401a80f9000e01142048525036e08a412d401380162c4c5888025162e00040098163163e001408b8e5f0aaa0b7c7248eaf002a0fb40278055005e3ca42838f3f1db20b2417481ef1b1e35e44bb8ca712a6093c45a8103034e32dc144809300fa0f7c11980111b72))) (q (q (ReplayFast.packedGroup 4 0x3ca40288b1700020014142802b06360ce421c8581069a085c4168953145209440d680a1145a289410f895912ce015c1138f3f09ce003c00389e704ca098a002cf290046392400680031632045c58d82c9162605146dc82e91af232dc150810912ee08e4288801d1db2397c20482bb05a600cc0ad815d0002254c5168a29144a22c41d3882d12b2259c58f8f3d0406139c0e3800f06fa02e411380d901aa00aa001cb1d0ada2c4c4bb800116220ffc00a8b19105a071c0098029005a2c441748b1d0ada0004011801f000a3cf401182c9002a00a41018b1d16220ffc72481451d363abc65b800d00020ba476c8b17004a34ac12482d9003a000c58886f5162620b400a8029163a0ba4041800b06ce0a8c09c400380061bd4589882d054604e2001c367000605b41058f2907d606ac0ad837d044e00241a8401f962a023c58b401396360f6c0c382770c0e29e443c826905e2229c0a982ff006e2c5c194808703e20f3c36980f50822062456588e712b2032409c4005962600540148b11163a0ba458b8025162a1bd423b8367000a020c00540059626008c4bb8b11163a0ba404883ff005a000427c801500522c5c14280eb0346009458a82530dea11dc001802f0c92329c724800d059205146bc8cb70542042400f832b03de363c1ef8233003a) (ReplayFast.packedGroup 3 0xb2458981451b720ba46bc8cb70542042411c8511003a3b6472f840905760b4c019815b02ba3ca42788339000a363c000801907be329c1638eaf1d3200ac113807903aa028c14c801b0279001e0028f290046392400680031632045c58d82c9162605146dc82e91af232dc150810912ee08e4288801d1db2397c20482bb05a600cc0ad815d0002254c5148251105a2c5c02882c71d5e0a140d68e99005634fc050852506363adc19c8007038e3cfc11380d1080e075400840078046392400680031632045c58d82c916262c440a28db905d235e465b82a1021225dc11c8511003a3b6472f840905760b4c019815b02ba)) (q (ReplayFast.packedGroup 2 0x82002c00100062c4c4bb8b1912a628b451288b1074e045c58d8251105a04e412f895912ce25845888007099600140008003162625dc4a98a2d144a0ba41288b1108ee2564028856d0122158c2454005800a3cfc27381c7001e096407b80bb040e070c06c807f091900160118e49001a000c58c81171636) (ReplayFast.packedGroup 1 0x58c805505d200045898977000601444ac8b11022e094458b8b1b08ee00142b580f1002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008840000004080001400000000000000044020000420000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008840000004080001400000000000000044020000420000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008840000004080001400000000000000044020000420000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 58, 77, 86, 90, 154, 156, 175, 182, 210, 215, 219, 229, 235, 250] 0x400082008840000004080001400000000000000044020000420000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
