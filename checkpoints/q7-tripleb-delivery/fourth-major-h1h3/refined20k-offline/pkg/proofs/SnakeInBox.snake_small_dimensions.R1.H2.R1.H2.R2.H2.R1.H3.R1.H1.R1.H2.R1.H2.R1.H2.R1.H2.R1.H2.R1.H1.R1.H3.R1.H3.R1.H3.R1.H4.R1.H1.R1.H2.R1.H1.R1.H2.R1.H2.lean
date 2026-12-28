import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66851)) (.fork (leaf 0x1ca19422825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2744a81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124818)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1b43582d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb7d68236)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16625c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21a433829) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14227c4e89b)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1322240c809)) (.fork (leaf 0x1b22644b889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xfcdf23e2)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba35462895)) (.fork (leaf 0xde19c23827) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdd5b324a)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x6a054)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12d82a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a899)) (.fork (leaf 0xf61ac3184b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1be36c678cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c738c)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ea1d432855) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15424845) (leaf 0x122814)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x102dfe3fa)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0xee1a433863) (leaf 0x133836))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda19426845)) (.fork (leaf 0x14227c4d897) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1021f43683d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1bc35867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbcd722e2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x85)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf25dd256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23646b899)) (.fork (leaf 0x1d21a432849) (leaf 0x115623444))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ea3cc5a8b3)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x128820)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x1ea1d439835) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcbd9031e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x420740c815)) (.fork (leaf 0x13e2744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xffdf83ee)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xdfdb836e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc4581300)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12e8ac)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11a804)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1a224446889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeadce252)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x123816)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2744d81d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023c4778d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd8daa248)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xda1942682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xb9d6c236)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2644a893) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf05d9256)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a432849) (leaf 0x114621440))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da394568a5)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe3dc024e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3a4728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc9d8c240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1340e80d)) (.fork (leaf 0x1722844c889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfedf63ea)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63cc59873)) (.fork (leaf 0x13224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xdedb624c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x79072)) (.fork (leaf 0x16e27c4c897) (leaf 0x160eba296))) (.fork (.fork (leaf 0x109159) (leaf 0xf85e925a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb1d5c2b6)) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16224447889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1298a2)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf21dc33837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd1d9c244)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3646a895)) (.fork (leaf 0xde1a433827) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4781f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f63dc798e3)) (.fork (leaf 0x2022043e861) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba13425845) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0xde1ac2782f) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11d88a)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4f01e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf45e1258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b899)) (.fork (leaf 0xf61b435863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3946a8c5)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcdd94242)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x101dfc260)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21a433849) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c22844f899) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe0dba372)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13d84a))) (.fork (.fork (leaf 0x10a13f) (leaf 0xc658523e)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xda1ac3284d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xb5d64234)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x110a1f)) (.fork (leaf 0x340580a012223846010) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43b875) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd55a3246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xde1ac1782b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x107607262)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd7da8248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb8d6a236)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12b826)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d21a433849) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1be36c4f89b)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15a2744688b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x120810)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19222424809)) (.fork (leaf 0x1722644a889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10c15f) (leaf 0xfe5f525e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ea3746a855)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x18624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12681c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021c434851) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x73066)) (.fork (leaf 0x13e2644b893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf75e725a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23646a899)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1378be))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x12223c46889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc39867) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd0d9a244)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1422744d895) (leaf 0x150870))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1035ff3fc)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e234466891)) (.fork (leaf 0xee1bc34867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x142854))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde1ac3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xbdd742e6)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x87)) (.fork (leaf 0x16a2744c895) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12c8a8)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf61bc3686b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ba354668c5)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe5dc4250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d432835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121892)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x130830)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b897)) (.fork (leaf 0xd219c32829) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4e821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe05b9370)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11f80e)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef25c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21b43584d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xb4d62234)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1a228448889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a824)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239464869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd45a1246)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xda1ac1682b)) (.fork (leaf 0x1422744a81d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 1 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd9dac248)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbbd702de)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e478881)) (.fork (leaf 0x16a2744a893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf15db256)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21a432849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1622bc568ab)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe45c124e)) (leaf 0x3783f0600bd1742d04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xcad8e240)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xda1341680d)) (.fork (leaf 0x1b22e44c889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xff5f73ec)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 7 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19224444809) (leaf 0x144681286))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdf5b736c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf95eb25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f63746d89b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xb2d5e2ba)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14224446889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd259d338)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x15a29416825)) (.fork (leaf 0x13a26c4a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1318b2)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235462895)) (.fork (leaf 0xee1bc33847) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f63dc79873)) (.fork (leaf 0x12622c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xdcdb224a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x108a0f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbfd782ee)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5b036)) (.fork (leaf 0x1aa2744a815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61bc3584b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1a233c668cb)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc638a)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13666527e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xced96242)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1025fd3f8)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1d21c434867) (leaf 0x13583a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be35c4f897)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15626c45883) (leaf 0x146685508))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12789e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc758723e)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x18620c21803)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xfc5f13e0)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1da1b435865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb6d66234)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16625449883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xeddd4254)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd5da4346)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1622b41882d)) (.fork (leaf 0x13a2544681d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1328b4)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ba2744681d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x124898)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xda1ac2682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8569236)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16626c49883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xeedd63aa)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21e434867) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c4e89b)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2444688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe2dbe37a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc8589310)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x15222414809)) (.fork (leaf 0x1422644a889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12f82e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba35462855)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1021c437851) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x72064)) (.fork (leaf 0x115195) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12d8aa)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235464859)) (.fork (leaf 0xd618c2582b) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ea3cc728e3)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc8250)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d432835) (leaf 0x13766727e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x122894)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1035ff260)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 7 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c234466891)) (.fork (leaf 0xd219c31827) (leaf 0x1338b6))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xde19c27847)) (.fork (leaf 0x1be2844f89b) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63d479873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ba36c6689d)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbd5732e4)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x7)) (.fork (leaf 0x1aa25449815) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c828)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a432829) (leaf 0x13683c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1288a0)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0xf21d432855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x121812)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1005f93f0)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd219c32849) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe05b924c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc4d82302)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfadee25c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f636c6589b)) (.fork (leaf 0xe21b435865) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb4561234)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16228448889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xeb5cf252)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb212423809) (leaf 0x123896)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744a88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x105e04406)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c4768e9)) (.fork (leaf 0xf61cc3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd95ab248)) (leaf 0x1ee2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba56d236)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7e881)) (.fork (leaf 0x1aa2644a893) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf0dda256)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21c434865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x17e2dc578a7)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe3dc037e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d2394718c5)) (.fork (leaf 0xea1cc32835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xca58d240)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b22844c889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xff5f725e)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e638c59873)) (.fork (leaf 0x15224444809) (leaf 0x143856))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdf5b724c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61d439853) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf8dea25a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb255d2b8)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1a224447889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1dc39867) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd1d9c336)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x131832)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3646a855)) (.fork (leaf 0xee1bc33863) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2844f81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f63dc798b3)) (.fork (leaf 0x20220430841) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbf57723a)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3182b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be35c678c7)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15e27c4788b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe6dc6250)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1d432835) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xce595242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd260)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe21a433829) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4c821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13623c45883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12781e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023846e8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc6d8623e)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x14620c11803)) (.fork (leaf 0x13225c4a889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xfbdf03de)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6565234)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1161fb)) (.fork (leaf 0x13625449883) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xed5d3254)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e434839) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd5da4246)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x10760740c)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de33c5786f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd85a9248)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c23746d89d)) (.fork (leaf 0xfa1b43284d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13a2644a893) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12b8a6)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d21a433829) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17a2d4568a5)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe35bf37c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x120890)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b22644a889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfedf625e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba3544a855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x134838))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12689c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021c434831) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7506a)) (.fork (leaf 0x16e2644b893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0xf7de825a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb155b2b4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14224447889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xf21dc39837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd159b244)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x103e00260)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 0 3 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1a433847) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4b81f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xdbdb035e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1de1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11d80a)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf3de0258)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c64859)) (.fork (leaf 0xde1b43582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da394668c5)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe65c5250)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcd593242)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x13e2744d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ee35c63897)) (.fork (leaf 0x1d21a433865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe0dba24c)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12de54278))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x11f88e)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11620c05803)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfb5ef3dc)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xb5563234)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10ea1b)) (.fork (leaf 0x1a22c448889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12a8a4)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd4da2246)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1422744681d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12581a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbc5712e0)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf1ddc256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc5a8b3)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15a2744680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe45c1380)) (leaf 0x10f1bd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da394718c5)) (.fork (leaf 0xea1cc2a835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xcb58f240)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xffdf825e)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 14 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdfdb824c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc3d802fe)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2402803004003004)) (.fork (leaf 0x16e27c4b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12e82c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb355f2bc)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16224446889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea5cd252)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0xee1cc33837) (leaf 0x140850))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1941a825)) (.fork (leaf 0x13a26c4681d) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105603262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1bc33827) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xd219c32863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021c43786d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc05792f0)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5d03a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x108139) (leaf 0x1ba36c668cb)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe75c7250)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xea1942a835) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcf597242)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x102dfe260)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21a433849) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee35c5b897)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1962ac45883) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846e8a1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc758730c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12222408809)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfcdf225c)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11b806)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13625c49883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xee5d5254)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd65a5348)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744a81d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x108e0a264)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xecc0fb82d706750d464cb83b300ee034a1a7c4ef134902164cb83b3010a034a1a5c37106de07da199c35506b607f2197ce2b1c750ad615a8c8a86570ad46444323856a321a190c2b519090c7e15a8c8284a7094c5cf431d84a62e7218dc25317350c661298b98862b094c5cb426584ca2e42184c265171d0c061328b8c85ff09945c542fd84ca2e22133c26716e50bee1338b7085f3099c5b742f784ce2db217ac26716d50bce0058b6285e309bc58542ef84de2c22173c26f160d0b961378b0485b703dc574426984d22b6216ac26915ad09ae1358aca84e709ac564425b957609cc12d8aac859f09cc55442cd932a19f2165c9910b4105164c7814485930b9c3c489a2858f21dc530887a858b251c2cd870485870c1c23742c1914e21d215fc6c9146a1b1a15ec49313490aee365866d0d550ae600387410e6e1db215bc63d0c7e26d202dc05b03ed0ad663f800119010ace409881513690a964cd86ad0d561f5419c854f007e265a14ac33b00520d0a13cc99b0d5628bc354426d95c22b8c2ce426796ce08545b44265970a2e1c0abc157134909765ba89ed16ed095e5d08ba302fb05f434d899a84a72e4c11b8b94817b02f44cf425196a62d4459289e7164d03e659d80e08017002c5a68b3b049e002c12f826f169a03e457d8b0b163a002c13780f7169a03e45a78b33166a2c945938b19161209e457c424f961e279458840f996762bc44ed8af280170a5407c826f161a097c57f826d15de09a456f825304a2095c12e8265049e002c71c8e3714dd002e0058a7c849f093c545426584ca2a5212ec25d1545095e12b8ab284a30944561425384ce2b4207cc26f04be03dc134826b16422c8c5888b0b15f62bf45798aeb15b22b2c152825b04a62aac5568aa7153603e454c42a595762adc30e429584de097c07b8b3716722c945938277163a2c2c57e827995d22b844ea8ae284ef2c9c5928b0f13c22c42139c273152e080454c427384a62a6a137cb01044a2c0a12fc0f704da2bb207bc26f04e6097c12d8253157a2afc55b8aab155a2a9c54d80f7153109ce1358acc84df09a456d426d84da09ac1338ace84db09a456e426b958a000c563426995a6083c56a426784a2097c560425184ae0944558425784ba095c550425d84ca0974549426584ca099c71b8e3514d9099e0058a7a84cb093c544425f84a2096c557425184ae094454f425784ba095c548425d84ba097c71a8e3314d5097e0058a7884bb093c543425b84a2094c54e425184ae0944547425784ae096c7198e3114d1096e0058a7684af093c542425384a22a3412982571c5e38b45324257801629ca129c24f1501094612882531c6238bc5334253801629d2128ca83049f264c53f400b931e29c2004c009145a002a126c0091456002a123c0091452002a122c009144e002a121c009143a002a003c009141a002a002c005138a001a11bc0051386001a112c0051382001a001c005137e001a000c001137a000a10ac0011376000a107c0011372000a100c001136e000a0ffc995132226c20fec993131e26ba0fcc991132a26b20fbc98f132626aa0fac00b131a00220f7c985001507b64c1800a83c725fc00541d992fa002a0e7c96900150736485800a8397230400541c7917e002a0e1c7ab000d07063d48006837f1e9c00341bd8f4a001a0ddc7a3000d06de3d08006836b1e7c00341af8f3a001a0d6c79b000d06ae3cc800683531dcc00141a78ede000a0d2c76b001506763b4800a83371a4c00341998d22001a0cbc68f000d0656344800683271a1c00341918d0a001a0c2c683000d0606340800682f3196c00141758cb2000a0b8c657000505b632a800282d3194400141678b9a001a0b2c5cb000d058e2e4800682c3171c003415f8b8a001a0aec5c3000d056e2e0800682b316fc00341518b7a001a0a7c5bb000d052e2c180028277160400141398af6000a098c577000d04b62ba8006825315cc00341278ae2001a092c56f000d048e2b68006824315ac003410f8ad2001a086c567000d042e2b28006821314fc00141078a7a000a07dc539000503e629b800281ef14d400140f5800e14cc00240f3800e14c400240f1800e14bc00240ef800e14b400240eb800e14ac00240e7800e14a400240e58006149c00040df8006149400040cf8006148c00040b78006148400040ad8006147c00040ab8006147400040a78012146c00540a58012146400540a38a220022050c4fd0011027e27d8008813b128c004409b893e002204cc2ff0009025e17d8004812b0bdc002409385ea0012048c2f10009023e1778004810f0b3c000406d859a0002035c2cb000101a6163800080cf05a4002406582c60012031c161000901860af800480bf0574002405d82b6001202dc12700010166090800080af029c0024055814a0012029c0a3000901460508004809f027c002404d813a0012025c09b0009012604c8004808f025c0024045812a0012021c06b000100de0338000806b018c000403180be0012017c05d000900ae02d800480530164002402780aa0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3802342c4cd1bfd18061738b4684db09b4572403b8c022bd2018c03b00620cf22bdc23d047607f416f857b06851a0e10d89ef043d1a06677835d19e119f66138729185119ee4d3847b092e0f4423646739a7e21346a040958676025419e465f8db6072432ec1ff0cb700140fe465998ca09946314657986a30dc6138c291836282c609465599de20046784653932e034c4ee80d0892f125c4d246518686272419f464f846608ac21580490aed19364d383e70bcb12542134465927e24ec4da442788da285423242f3871a21ea177c9a305c6137c20242db909221144da42ad93460b7c219840884ef166c2cf80db932e036c4e480d684df08e41194267933e05ec146828284cb267c156425f933e0a4c13e425d83e607c40fb42538b6a187a0a1c17b04f905064d183d908f2101207cc427134903de1008540817f05040a1899a80170974326825304ca09a45c1826705de0b6c00580f704be09bc5b18b5116ca2c3c13b80f916222c3c5a98b5115c22b8c05f85e5132d03e65748afd01f22c445a98af30c2103e65858af916122c7c59980f916910b6e16d8b1905e6094459742ef85e609441778b331696002c5b2464d84ae2eb212ecbc1177e19345d7825d176119361348b7f06120c7417dc257175509a617d864d05ce2d2c13482ef166919365b082e7168a2cec5af8b5313d22d42173c26916622cbc13b826b84b62c52134c25b05b62c6a12dc2e70c9a193c134826b0c96096a327c26d15cd19363008af68c972ad42b18ab6800f31c40038c728c8f32ac0028cac8c7f32e43de8cba8a6b35c44568d6e8917122c29a89a31ba223fc6e9448b933637442458dd28a6b374423e8dd2899b14d46fe84cd1bf514d629a89a88c3b386c1268e1c85e3388c0048e2485df0b6c58f82f10c02097c57d42db85de187413682da8c3b180457c426d95c209b44cb808315c5095e12b899e8c2b32743cb8c9e8c1f22344cb460d83f21ee443a460b93460f441ea460195e216dc57945f399d233f467f8cef19e2338c50c8cda8bdf07fc11281fc8bdb1e1441845e78a921ab22e9c9a3036a06ac46f45cd900617322cac5950e09112e6da844b1b6d173640481fe8383268c0e081b711c5172e2e985450a8117262c785848b8f18541c945c582ae16dc387822a8b8726941e98437084d17066da843d1b6d04c63618185026207fa2dfc9a311ca296447345bd82b6059431041858d7e061436145bb86da0d8c0fe45b98eae19e435f4567829a159a161c9a709260b0a266c4cd09a313444d144b9897226a22d3c6a7133505f60be899e89a3251426889a88b43188c0a885878c5e07fa2bdc239047608fc0fe835f0af626ca2c1c343052a268c2068405013201940fe458188ea11fc4d9457f934e120c0bb84668afb18344cb44d789ae08fc10d457b88ea0d841a141d583aa01ba2bbc433086a07f20f1c1c7033a078c4da4575816602d40fb457387e20fbc0fb45718f0e2224181c9411051028600280a1013e0c0a2b7c82d14b220ba0a8c62302a2187a2b6c333067915ae26483d9097d15a647089a2887f210421f88388acf08ec1194565845608c402e8553847a07f229fc08101a514f6431886703fd086610c89d3043911f623e89a68a77269c2368a1708cd09fe4cf82af02de09fa29cc4b3095a08aa29bc7b503f114d66fd8dfd129114ce3638a330d8914c642e885703fd141645885048a5f2f6c5f8452d984e0904614452b908228f441d4529934e0f8c249851e8a4f0f6420d4525908228fc41f45238bb221f213ec27d133d148633386608a0b1d7c282451f88ca269a28ecde5048a379a285c8930a15146e502827c887f056c21f45198f6221f228ac1ff0f0620c2288cd111a4d143e6bd82431af9142670385088a1b286c25d450b8baa1ec443e449f893e3842284c49f1c1d141e2ea86088a0b25c44c4450387a613c227fc4ff0c4914064cf827f140609ea27fca330c4d06564cd86a7032a1a9227ec5d10b0913ee3c9883e89f3256c4da44f1935213bc20d44e193361b2c33186ac89831b3436889b4894f091425344af9b6a10dc6db44a788e610bc24684a8894b241c23244a38fee28d43fa44a190b226d224fce0b048e383224ec4931349120636886cb08920f340ff446b8c3e290431044618de61bc40fc445d8f2a07e222cc5d90c0d11563d883fa88a7267c0f5827a88a31afc52686c0889f05940ff444d93361a9452686a28893255c4ae89b488831e543f6441b9352075c20d443f838607fa21dc7ef14ba1fb221cc7871282238220fc27f133d106e26584ba84f709ec4cf440f8de617642c243fb914e21fa1fac24709fd050e0a1867313450a16142899e87e707fc1ca87930fe90f564d18405081a019421981fc87070c341c143cd907206bc41e43cb842a1bb43328660879326a437683c7928e24ba1e2c997051e01d406b43c1933e0a3c0ef8280876b074414243ab92de24fc4808980873f1d043a389b4873b24c44d44397932e020414780d6872b1ffc3fd81fe8727182c4cb439187c613bc25a438f914222a44da4389908e0e221c6c88b110626d21c5c373105a0e2642581fe870f183c4cb43858d8626941f1849708dd0d4e1a8835307070c2c0fb40ff81fa03fc0fe438194121c121bcc955128e12ea1bbc23513e608c21b9c829037620b21a9c99706a2) (ReplayFast.packedGroup 6 0x1c566168c488e270db460b470f9802305a386cc0118390c5618a8bf084af095c5e6467f976a2f3232cc257178d191e5da8bc68c3b18543908d308c2b185438e8d1c8c2b0bdc38d8d0a85ef0b3c32c8cf6859f001c3238ce0800f185416782f7000e325230ac61519990b3e2f782cf0e32316a2f7c5a30e2e31122d1c51d0e2a30ba28ec36d0e2630621b6c36d0e1e300a240c6cd0d9e12021b6c3150e1a2fca18ac2fd062a2f7217ec25705fa2f2212bc2f504ae2eda037c20f016601dc0f4806e86c70db4403881106c617ba27ec58d041e1bbc2d884fc899b22e42d143c392f219fa1d4c3c30751096e12d872c84db096c5a0826d0c3a2d6217ac25b05ea14745a1448b89161332325c64b09991ca624587288f07192c39447779b66370a3bacdb11b851dce6d98dc08ee336c46e0476f9b22368a3b6cd911b411dae6af83228ed334ec6a847679a7a353a3b2cd3b1a9d1d8e6888d288ec3344c693475d99d634023adcced1a011d666768d028ea70c6466b42b5989e0ad23a8cc5105691cfe6128c388e6f308c61c4735984a30ea399cbf918191cc65fd8c0e8017002c5f4472f80162f9a396cb4105e9096e396825b162d1cb65898b2c85e33854178431d9c260bc2184ce151c310bee7098e18816302c45e8427381622f3a005c0b100162f4a134c273177102c639682fb063a0c24058826917011cb61398bbc8e5709cc5dd42f19c2e0bc224fce09093d13366fc84cc8e5337dc26646859bea1a12393cdf30d09122e6e7848a8c97373424545359b92192a195cdc706550c8e6b68322864335ac190450f9ad2143c29a8d748a1f143c6c047219a321c76683871b99e6196666e86478c2a332218ccc9b06310c0664c830085ff325c17f463f99260bda30ac0070c7e191c64886151941191e3238cae8c7f18fc65e42b598c20ad2172cc5f05c90b5662e82d4863f316416740078e320c7c0038c570cb2319a003c00718e91c66620871798561c5660a871397fe1c3e5f7870d97b20c565e282fd84ae2eca17acb5704d9095e30e8257062a0bf45bc8b5505e9095e12b8ba48c3b2cfc28ecb13165100ee553803a865f2a9401d42f1865e0bc430e8e2085e30bc4714432f865e147430e8e1e8a3b0bc4713448b8a3a378c2458dd88a3b14746f6464b8c9637842458dd68c9714746f5432b8656377c2458dd4865714746f44323864614d46bc43238a1e3612190c3210a6a35da190c50f1b050c6e18d85351ae50c6e2878d7e86330c6418d861519510c6e3238cb6863318fc662430186020c6430a8ca68633191c65a43018c7e330a17fc2ff0602185465243018c8e32ca17fc63f19810bde17b82ff0c2a328a17fc64719610bde31f8cbe856b0ad417b865918dd0bde0038c7c85cb0cac172865918d90b960038c7a85ab0c8c16a865918d50b560038c78859f0c84167865918d10b3e0038c7684e709cc18d80b116fa0c02139c257175109b6136831905fe0bdc5bd426d84ae2e9a01dc2e5007609b416a8273059e192a2a7c54f007e265a1f4c3e913491c2e6ed84971bb91c26463866b0dda1982237cd651ac6223a234c4ef1349016e4d3899f08d211bc0c6805a83ab083c04681d48b27267c0bd825e87770ecc1dd882c8b0b083c2c985848bcf217c2f645d1841e01d403745cb93361b3c2f345c9841e17442e445218402172a282c2150a41002600485048e0f083c27e440f841e103a15dc2bb13350c3e18782c0876b267c14783b48cbf26a44a188c5125d0e461c889a88c131b540e28b5316a218ec31a865f022a265a213c427134d0e1e4cb8609146e0e1a140c877148a21fa0d1c99f04fa27dc14041a1933606844f581a28e071d7c0048905116e2622054c225015112ee25d89a8896b12d44d444bd897a26a2211c42313491ab6356899a8dff00043bb4245848a243237ec8e313451bee123896c8a27093428940d781ae265a303c607132d181630289968b9f08942e742d180020b422bcc0030af11be612188c2880b10144d1412b842a04aa1e7c243079d1a5611b86948deb083c03740d181a2265a069c0d3132d035606a899681b303644cb402d840200b2206c40d1345100e20189a2881310244d14407880e268a205c40b13451b7621289a4885b10b44d2442b88562692214c429134905ae11b816a8953091425446d98342266a236c46d134d119e23389a68daf11a44d342cd82ae0b32330c2150cc11af623789a68d7323944d146b791ce268a354c6a913351aae355899a8d4b1a944cd46b191d2268a353c93113511a8e49689a88d3b237c4d1469b926a26a2300c9331351145e49789a8896f12dc4d442f98502267a141c283133d0b9e107858484d7002428b40b185f202c45ad8b5d16a62d44128826b01622d6c5a88b530c6909ae4cb810516762d04595826b049f2c3c2f18b10816318041738b3b049e0b9c59d869b0c0202c41358b2d16260b9401d826d05aa09cc32582cf154a272c553469b85ce2cec3008997164e2cac058826a849f2c94595824f04d502c658780b116210a1e0e882a9050d14c669f85311a81067e0cf899a86270c4418981f68d2721d452f887a8d232f543698bd6887310e44d1468f915e1ec43fa468d87ba07da345c0090a2d150610087b30abe1502344c6cf03fd1a1e43088651369192e3258ab885cf0b9c5a244cd899a))) (q (ReplayFast.packedGroup 6 0x1c2c01d85a318910c0645e83008ea722f43a942738e1609ca134c70b04d1095e01d870b04ad02c638580b08c2b00ec45e870b0c2a34ba167c70b117a00ec167471b80761c2c45e871a8e271c2c01d87128a3b1c2c01d851c8c3b00ec45e870b0c390bde01d870b117a0bdc684465980761c2c32c45ef8e1600ec2f749ed80761c2c2d18c42862b1c2c01d831485fb1c2c01d82fc85eb1c2c01d82f484a31c2c01d825086db1c2c01d836d18391cce00587328e63002c3984783865e1e0a245c32f09151ca619787288a6b0cbc29a476f93221dba3b6c9910ed90c862378320864711bc6b0832293d726446c649e99322363a4f3c153025527964cf82a9076927862ef887493bb26940aa823293b70f444d249d7831606340fb49d18a5a30d22d0c0ef0aaa168239ec99b0b96152436789d08e771cf439d81fe93ab20ac52a882c93a7266c35689d19492169a4e7ccef06c633c24e6c03301a525a64468968939709943ab82309393309c12c8c2886b70d6c01c8340938f16b441d41a3933e0a3c0d149c596a618d45a849c3817e19c410f49c18f3e1cbc0fc49bf933e061c1538282937b36fc6d38daa9377266c2a287450d4926e66da89831b6d26de4cf82a9015e0be24d8c03b0e160bf4348852e935f120c0bd89ad88ce288c36b49ab911e21f2142c99f052605ec142435786ae0d644d949a1914e22024cec081010620a24ccc99701aa274c06c45518aa2150c07b497793361aa4367897703fd14fe4cb803d076614fa4cac2a70509263e22389a48e5f268c4a087810ad1002e385872f132a2f0c4c9898f00152656139800a932706e45d74991934e361c1f48d888e172dd405f8b76865f1c2c4d3403b932200ec2a7832e9323266c19780410075263e13480b0931b177c2d782e69317011c02280d688e305ec2498470931317842ad87be930f1a445d849858926108a4c1c8f711ea07fa13fc99f015e09fa4c0c5e10ab603da4bfcb53020a2d424bec77f0ad125e62ef85e103f125de4b385d3087e1a724b3c1bb0356210225ec96112ce12f24b9c1bf035a2102087c10f025218821d6c997075a047c06b496d8c4a043430f4879836a21e24b5c2c912d3166c4144963946e20c24aac1bf036e20aa4a8c1ff0aae1682383c5af0e0d0abe4cf8187055e14024a7c99b11fa19c4226447d88fa268a4a6c2ed05a1252e2da846a8c6f18e431b89b491a7053c4694949934e05ec23d8466928b1b2c33b82be927f125c3f8493b89de12fa45dc99f054e22ea49ac15902c6188245bc6cb03fd056e41c88b71082056c0ff49338d9a1b0a3bcc5b7045509b64b085b5107105763bc86fe829f05740a7862084b736ac6dc425184b609441364931807e1534069492f999e338a371cbd50dc62f5a496c66d123f1d1416249179b6a23dc6db402781ae009c06941b997aa06e45eb4915913a1032488c561116604c4487c84b0b5620f2486cd991b55242e17d831c92132f5436d8bd692032ff460248e98ac21afa473c4cb097d14f669f853d1a81059e0ad814f1059057e0b3815f1059239641881611051238e3f2890305b621020f3c1e703d207da470c1db03ba07da46fc7f114b61fca46cc9a51b4e12bc3b88dad1b7a227a46bc4f713492276218889c91ab21040ad883885170a5c14589b28cc7198c33048d38b7a20b2467c6cb0d921b040be84a4919b06740ec89b48b3f167c2cd80d291972d4c5a88115023607f2464c66103f1230e0ff83890f26210a460cd371a9522fe6a58d5a917b32341648c8e9177061c13d48b989261af2085c1230216188245bc793108206fc3fb48b191620e2441e44538552114a45ac39503fe1e4c3fb48b1947e16b443348ad8d4a049435548a99b3a22866d68dbc913f1e0c29a849f0e4e0bec284831c84ff09fc4cf489d885e26ca13fc29304fd1c9639281fe912f053c43348958d2e1a640fc4891980a306a443c9a7092a206a43cc1c3107d113e2da883d079a113c31248778f2607fa432c8b310c921c600081f890cf0e240ff8793108121962da85610c3d218e2c682e690c318a451e86228a2b0e2c1c485990a29217e31685ab0c4921764d481df099e12da42bc78712a620a2247c48f134d213e2d882e6904f265c44d854d103f265c2cd87450c0d206e4d381870a3d123e0c384990a3d11ce24784730d79138e4cf828b05460be2268c4e309a120662cc87aa9017203c40589b4902b268c241899b0ce223fc35b4813890600f419d4809845e27c41184805823603523ffc1cf13691fee24b84930fd91fd63c2869c823b047c08e89b28b8f265c2c785c70e0d1fae0bb81f68fab1dec3c786fe8f87240c36886c282631fb43f881ad02611efe2a380f68f6b09942db861e8f670cf450883408f5b16444a987ab8f0e1e623d4c9970b2e18b41c941bd8d6e06f42b447a79286145a2cec59d132d1a361ed868c8a7f265c14d853e8807268c09f848905c60bbc50f840287db0fb41f581f68f4b132425f47a38f9a1f442b447a193360a6c099819e8f3f231446381f88f3b23143cdc7950dfd1e664448828875711e44d383d105850936448824d0e8e0eaa3c6c997022a01f406b478b9b2e36a218dcd8b1ace0c6a3c4cd431aa91cb668d8d348e43346c697471d99ea342238dc00719bd1c666658cde8c7f332c672431f863e18fa38bcc2d1885) (q (ReplayFast.packedGroup 6 0xc8628789ea85433574190429d853a266c150874b132d0fb600a83ec8b43267c14788e105f115064e089a2897b16444fb442589de27c2210c48312fd103e4b088d713b90fae34c8988875703ac2d043a5934e241c4ed86bc874326bc4d3439988f22052188c31112990c161f5830486ff156c39d437d900e16ec408889e86f7151c2a043759b6a36dc2e08a28859728c44cf4091934a024404c842484c70eac4d340a381060b2a04dc31f0cfd01be2c785b3081d015e44685d510f5012e453804a80ab268c4a081bc80a3251c300404b86fe0e941cc83a100a2015c0258055044a074404d8a5d04c60dd41bf837b06fa269c15580a305460aac13885e30842269c3de806f070628545518a9a88432a8444487b110f9028e37a80d70b3622342ea887d0f7a09f40c680a3128e12f4210426383a20dfc4d383a500ae012c1ba8aa504c616d2552c1d100ae012c1a944bd897a20ca550c9a70b02144c5504aa387ce2692550c9b30dae02741a1484187ca0f9c0fb44bd8d1a268c3c2827d02f6116c4cd8a8702fa1d1445b89d28843269c13e89d705a21e5c4208525134a0a8c46b822f0842160435e435386ee2692131c4bd1541028e4d48573096d026e0e889a706fe0e941cc83a100a2015c0258375014612f455082630dea20f44d288d7045e054c1c189a504c20a8c155835301352a861bb89a486a7269c51185810dad028e1a985b503a20e641d0805700962a84025805707420e640e883530b6a269c5518289134a0ddc51184f501452a8e4d3823105560a8c13085810dae288c4d24aa181360ddc4d2460f9352251c376839c814709842c086d681370aac151826108ce147c051809b13650d4e0e889a707320e84028805700960dd43de8aa30b6a269c0c582150f7a16c450a830715421e544d281f907ce17841bb887d0c1e269c155828b091a269c236818b134e0804236826102fa05ec13889811336153c2a2854706a52a8e1c1806f80de1bd44cb85e3111a21f2550c561134e1fb44d2890707ce109a54fc57305a112f6544883d097a26a254ec94113512a6e4d3851308da26cc24689a4897b12f41f189a495330f944d24a97934e0e0c54ac47908cd25361f2894c9527356c1904a918ac21afa547c291051226ca05ec0af017a29ec4cb43ed87da2532546c54f0a8a0362545c55f02612a264b0883c950f15342a7833a950b1b3c3624a8385520dda48ac9a30a262452540c129021a1b22331c6750cc524ee0f5893a94ff077c53ec28f04350f8606c89df01a10f7e1ef83e103ed29ee446887a94f302e405d81f694ef11bc3b64a75998e333a539ca1906d626ca538c2fd062a14bc0dc8bc294df07dc03488ab1443288419d4a6d911a21ea535c0450092086a534c99700f6036a533cd4714cb27ac6ab850e94bf23b46db4a5d80a2015c10d404d809a014c10d4a5980420064154856494ab265c1c98a2f0af922de36788b6904b12544d24823904620942b44a53833207fa51bc5b7146d2946010801f1196265c4e24693914e1a4a527cd37117f22fc190436b99de0dac6784a4d8f021bfa0cac19507292866678836719dd1e266778a1919e10c6e3c4831a8a6f1edc29b4a498b76291e45785610fe12366457861e8bbb23642ee8b1104a22cec4e280af164a0bd246cc997164e178c58888d8946717642c686e91465291644e8113023215da10ec217009e0872521cc1b1861088626f8081044128fe4cb8b2711b122a64f488a887f70b0452183fa947721fc52188748aa7251c4b443bd8476154a1abc357077928de054823c8127108c049842a8d8f1b2c33b86c689e738142798e02946716cc173430586de0b5c182894c805b0634006830d006600b2305c03306750b864d184df05c2182a518c28313be09ea516c8ab0d2500b60fb8575005928ae2af86990a8a03da514c4431365150634c8540944f223c44983388e771a64290460d984e1cec614457b8c1a21d21fac84d07e915b623c856c805f11e42bd4029805200bc0684095875e26ca018c095006207f2510c88f10f5287e4f48d9c941b266c0bb8a0c879f02042b843bd88ea16040a483af077a0f3a19fc343067e153c4478606943b165c0ff4a1b934a12542154a17888a2692509c9730945283e05f869c8d63090c4da459d8d62268a041c0830b3928364cd848314191ece4c1800303f915ee3d980390af51ac637e8a490d61283601e819e8adb0c1c2b64a0983221b12503c9a305c6160a501c2c1114e18363dd860c93b308cc4ec822e8db30ecc36c49fb807207f24bec9a303f21e7c4be49f999b633e467d8655198e1c624fbc5df109d27c646b86009267034c02680d483931d5449941c597aa2f5c0e281c903f9161e31685868db30b8c23c833a80c3067c03086d880c7085c031821a937b0b741a149918ac2188a0a4c101020626ca097c12f029204aa4bfc99b08f2268c33888ff0d4925ae47f83070dad189613282a90c49258e4d1847905dd19a633386691346132c0a048d984a20bd44bf8b3a86730ce450a8340913f08dc0ff47fd928e25aa3bbc9030ffa237a3b5c96310550cbe1978daf0eee26f444f472b865e2362385c32f113d192e197864a88df11bc3b5431b932211bc18d432b865e0caa287c46f0a1d0c7e385872a807722f418f40078e1622f401d800719c90bfe45e82fe8b47) (ReplayFast.packedGroup 6 0x13ce2b081c9114e23a4333805f10f61a4c4458883007e1aa436786d107121cc42248897107902965508561134e021c03686bd092e119c0bd817d1282013c000806b00d2288445384ad0966029433786cb0d521b1401f81930d26249c2df40a591d2231c33384390ad213cc0528667128224a448e8aa3121e25dc43385c5024613fa279caa1134e021c03686bd092e158400b801106de2884233817d0392013c453801514de21ec01f88210d521b3c368873085e7243c43340a78ac2229c36186c50a361d7c2e282db107a255c48e82f2813f15840e488a70d96061436282650eae1d7c0ab86750a720b6c50185b7123a20f202fc5610b7212b42598929123a2a8c487886702ae269400186cf01f2146c554857680bb267c0278001010e01b40358aa11442269c256848508f2029c057805d1542267c000808700da01ac1b784b3095a269c0348a21009e121423c8483014e02bc2b089df175e364c4a08691114e12ac2d8861f09fe369c13287570ebe1d541658457084610b402f88771b6e027c338866f017e2ff44ff89cf042e020c06380c50ae20d04663833319b613ca04fc6b70d3a249c495887b10420b9a02ec89508f212144a0899f114e12b425988ed1282267c25684ab096602b446386670d6e23dc2db85b50b56027c16585c5046214e422b870900ba27fc3d9842c91ef231c2b0899f0c3e09941658457084610b40ab805f0e1214144ff8923121e1eca476ca0311d2249c33786b7014a23dc1658457085923a64538a0303f224743dd890f0aa2219a43bc8a711da23dc479887705e625bc15b48778b62229c1c48731107e162c43b428b8f2622da053c99f078202964a088a704ca0aa42b0861f02a216c444a809f015a1eec5018551123a249c43388cf0cde064c2df409f912a09940fc879f0cce06f445b82bf0a36055c24b8422809f0004043806d00d62a8451089a7009e121423c809f096612b40ab842308ae178c4cf828f04f9027e51a85de809f26944d3808700da1af424b8aa108ce05f42f18001009e052c47485e0809f027c1d780a7014a269c043806d0d7a124424b8aa108ce05f42f1800100d601a41b78a21114e12b425584b305160be44db82650ac225e42ea81c9030a1b0c3e184510b72055c0ba80f9009e1b3c05380a512821cc4041814f01b622dc4c18a451229013e4d18a4501b6035401c83d51316013a51ac9a31282178c4538979015a1a5c46386670a0a06f449188e9078228d413286c9121e22da474c1f902e20f0413288e8809f013c11749158f0a1672145c28f133d027e043806d0d7a269c24684911172125c550846702fa0004035836f144212b4259891512f2267c4a085e3114e2a8c55281570cea03e455a899f13b226dc04f828a956b15840e4828f05f2099428d87c30d9e1cc41c4814f026222dc43585ec9567156436786c2922b021c03686bd134e12342488069095612cc48a84ab00d2021c20689a300da1af44d384910bc612cc1dc889d09c5245620689a30862178c4cf828b05f224541514a21934e266c241846702f6267a349c693144127ae36586cf13d622da3d9ca170f651cc61c488ab12820e2c415888b11061e14224890f03fd13ce39d8aa1178609cc2598beb17ee1cc41348bcb17be2fd46058735180a308432b87511b8a3414279836f0ce634ac68a8d53182614b460d8c31189a0b94180875d0a221d9453b87710a1e339c67e8d0f1a4634dc6a58a93143e36b46de85350916127c48585090d0a0cac6dc8dab1b3229946a38d331a3e343467c8ce3199e0b5461f8c4695631a7c3234aaf908a1be2032c9a3028211e4032840c955b16c430f4aab84ca0a0a50eca1d07151dae423876a955308cc02485388a77269c241817b0a7517262d884bd0b9227fc4cb4985930a2692553c6cb0d512a9605680cf0d2e199c33c88c89547231c2824a5981162962550c06d010e2694443899e9537229c28c4a7f847e08e44d94a5d82ae2322101c20313b1295e11d814d13b128c62db8a8294531bb437781f8941719b439186cb0d2903f64cb80fd14d102561dc809493ff08f403d8a7e8afb265c2be8a2f0f511cee62a829d18a502c639d80b113e22f2a058c0b117c527c65ea8bd713fe2f0a464c79f119127ae2cb838a93d318ec32081fe93bb052c0bc81f893b7074c1f389e69383099428049af932e0a3c49942e985d20b424cac47905b20cea45cc3e3117126264d186fd14ae1ada293c527135101360fe83bd00fe013452e8a6b015106e65d8809b13362f7c5f081b91786191a28dc2650ac21b0a20fc99f0a36107a4bfc88f1059114e229899e929b267c14688e104f9252e53286731a8d241e4cf828f0aea09f2250c851094122f64cd86cb0cde1aaa44fc081042d1dae3c2876a8afb265c2cb862d0af92056459894a8fff22ac43a47f589ba144a39fc99f04fa278c14147358e7e1cd46138c29183e304c505476f9346250c2b4476d83d626da3a5c99f030e265234fcb3b049e094233fc12d0242189a335c9a30da21b3434f86cb071a07fc47787f4839b26a44d186ed0cd6250c1ce85690dfa07343ff464f8c9e2692237c46f0cfd0c8e191867e85ff0c8c3b642d585aa0bfa139c27317c51cee0588be48cff27a43b7432193d2367a18cc3211a863562180c301117a0c6466c45b386023352287c30119a5)))) (q (q (ReplayFast.packedGroup 6 0x26c6453887c9217127c284890a8e4f1c9c284472b911a175432bc8ab10f9170e4558056865f341432b85c2834b195c190832f0e560692127c9ef049e29c239dc9ef049e26c2385c6570e151c76682871c800f27bc127873b000d168e12789ef0b451d8e68287628a2334142884257849e095a30acd05049e27bc39d86148dcb093c4f786e48e27093c4f787128a3b093c4f7851c8c3b34144f7824f0e76187232cc24f0cb117be12789ef0bdd27b612789ef13d90c5612789ef06290bf612782fc84a3093c128452f93de14ba1b6c9ef049e0db2399c9ef0e65002e4f7800b17f2303a24fc657093d142632b8508957b34146864abb93de2fda55cc9ef17e91c966828d0e81330d0c14a809907790bde3918724859f27bc682824f059e1c7453582f6956f160c11289828f6b053411d85670f6a08ba55ac03901a12aa61648650954315840a881308e2b1c5416a4a8b82ae1afa244c1fd06660b4c1a0419f8912067a2c2c1370b092a16457899080cf019c0fe47b78f0e1eda028c051135129be09f858494d71e2466d4657934a380c27b8e0484b3308432b425584b209540fe49ef97d607845f649d19826307c4e841e183c2267a204c40d13de102252ac3bd0d051cc66d58d470e61294e4348830947f287c6d64a358f721eec0fc404180820cea305c3b30c151fae4cf82a914f20be21a2c3b3068905064d182e3028105fe0bf87ea94431c64501c717007515b60fe80390ad9153e4d182e3140501062a78041133503ee43e80fb0c0d280e264840c93ff0b8c1a1434580720d124f5c5db0f7628aa4c5c68d13ae119a4bbc721063524fe6138249185124565a98b510c8a190c4da4901890a1b5a47bc6ff03f123b61278b3b138a0bf211ac3bd04690bd612782f5147d0a2e6038c1b051523a62878ce685eb0bd44e248a98d1a1af23dbc88910610fae3db83ea90df21bc439861e912f269c23c83d90d79220624186d690ef052408e862290cb020c040882a90430d8c251481d933e0a344cf81df0285203e16482e30aa50ab64d182df055a27bc20647b399de16ec678476185aa30c4623475199de0df4678473194ca366209ac13508090b5639d82d480771cec01d42e58e760b9238dc73b0ea10ad639d82b4859f1cec16746e58e761c6a17bc73b05ed1abe2ea889311011a4e268869a8cd311e44d34661892624fa2f5c8af026117a64cf81df051e1cfa285c8af0a1517264d489470d4d170e6678ce90be61d6468787611a461d9469b8a771a961dc454988a90e150f1e1e389a88817268c09e84350815162e61a86570cfa24022c2c4df042d160e50b898f03f90fa61f489a68abf15645424539890a11e42df44f3934e120c0bd84668967267c4df89df117512b63dd8a8a88332f543728bd686f71e4c4238524867f33bc4088cf0851714b461841a59b2636620cdc48508f21a72053c98f0f65027e4568a530d55021e2f585e913a501ae432875680d3131c28940658f76157c3f6405f8ab220443f7405d934e22e44fa8528809f2a8425684ab09660dbc034806b00da021c00088a71442013c4cb888d00ca265c44683790b3620b41b989eb0baa212c4cb87450b360de444688a7134e029453d881f00be295448e892712de25c42a488670cda0b141c08723033606944d2839905b6119c35e833f1206203c122817d0a3623e402e823280cb175453d887d122624a448e892712de25c43dd8065112a163c4fb4065933e265c44688a7134e027c44688a7014e1d0c14e899f134e12b425584b30cd219844d281570cea19e41d0842300ca0a0c2e2853908ae20f41e68a6b07120b6c4f5800304f223e41ea40a783f2163c4fb409f813e265c2c789f6813f07e43348661134a19d41d085cb0716165c433406584ca0aa41d5885f10cd017620c840c809f005c02780a50002021c0368069154228844d384ad095612cc00a899f00ba268c0a08479152e0e9435e8651081a05f405380650ac20d2445384ad0966081c02f84bd013e16e44d28419045e1ed4119409f940607e4474896f013d01962b080a5134611e4328840d01320d2403288a713fe160c2dd81fd111e0ee41d787ef00060b1c3c9891d134a243c4338491083222dc0c2889d0a361d5c137405f8dde017a04fc7bb013e203c52340a7933e12cc14789b680bf24a43768a0280bb267c1b7804f014a021c036806b00d22a8451088a7134e12b425584b300ba119c35e817d092e194402f80a71282267c4538929123a249c4b78971097a0a3c2b081c90b620dec4fb85c9107a161411d85bb05160b6c40e82170d8a23e412280bf02ae170c2b4437b8b6212f42c28a7c814f21ec44580a7051e26da053c8a70ac207242d8828b0c3e13fc362875f02ae03e4053887711f2203c122405f933e12cc02e805f051e26da145c6cf0b62229c36586d107121cc441f858b051502964448a9a80bf269c043806d0d7a125c550846702fa2504027800100d6288445384ad096615840e480a511f223ec04f88e906f623ec47c85610392250445388d100be21ec4418449121e24dc433817115090dee46380a70d9e0dec36781570d5e03e40a88983122a07fa1bdc50512460bca052caa10ac2269c043806d0d7a125c233817b02fa013c000806b00d20dbc51088a7014a13cc33786cb0d521b1401f867503f20dec3dd89ab1329) (q (ReplayFast.packedGroup 6 0x1d4c1974b73915e28d443a425b934a369c257825a96e31bec4da4a018a2a0e245004aeb87c62baa5b7cdc50a690e1e2a483870252274a52fca5f1b692206085810f0d5115462a881f88ad312142b4417382e622025b6c8390a56213451b4a43980a290c57c4b6b938615a2034c47f00d12da604d8691161512a62c084a896cf23fc35e4b65847604f410c4b6387b21af25b0cc3105c92d7e0b4856896bb263c4e74b5785ea2d5a24bc497134d2d6e67e87248cfb280c33e8a3896b319546634b5781362c2a3ebc7870fad2d561ec8a96969f164c0f881f3169b269c1c184f28e3b299438c8d470e3a1cb241ec5b510792d2e3de83a0969323844834799933e0a34470873e8c13158446c430996761822178c30905e11df63be879894b70b6c41dc83d14b620ea5a3c88d15ad2b562f180af00d50b5638a8ad505a92d162b08150967316f40a789d48b4703ac2d142a19a8e0a8258fc5b319cd2b260b284fe91bf0ebc53f48b5872a22d42ac88de9067131c59c45978b2e212c419417782ee2b22374c5e30dd1278e4cf817b103a278c58f4ad78baa2b5a374c8af10f90c764cd89a7133e05ec241881d063a00f43d0857501660e0c1f784f2863b266c4d3881d168a265c2eb888d15ad0bee17d831c8dcf1b9c3748a34968b1ef44cd899f07422692512cb5313d22d424e3ca5b138d173e2cc85ad0b9d12de51284b6968709443234b4199fa2ae258dcd9b1b5636fc29a848b05f62c6c18e4b3f92f201aa589cce719fa1c943b28b12967b133c040821a9673130c0a44b37940618fa59acb53023a2d42575c4e515d528762e68a1c84df0a8c1374b33869a2af419f87190c1a280a40ac5610eae2052589cce315720d3469b8b12963714241958db91b7612bc6c9878a962b2ff4602870d16292a9669c8d4a94732ff428e8a030a59287632486f8940328e44174365909620fa1afca7f06ca0d7a3b1c0f101ce287238dcdb5014e36da36acbd50daa2f5a350c34b140119ae2aa86c2824b1a84092866a8de303943788aa4805b0044007802c86031c6c18042b5856a0c023a9c71b0ea5127e15a87528613127c18442fb893e0bea392c7250ec52aee3928d2495731c94691427384e62aea058c0b115750b9662682e491c72f8455c435788fe0d5a3f4c9050fd2238a1c2c4850709262e4c589a696132c6c4d44aed83a62c2256fcadf132d2776576899a89cf139c4d448b99172269a3b6c76d133d0fb600883ec8e9b0a9c28d42e1804200741704717853a1d32331c6970cc5051605f8144820f041c4ee403b8e2e00ea598cc1313a20a2c197cc4b188e0b941974b2f83ca2cb603a821687572d4c5a883ab119508766a58d2b1a6d075614e821c811301e40ea4073811201ca4f6c9ed00752cae03f80a8940334ac5004b2983ae08141194049845601241194b2398621c5245fcd39117d2c5e58b828a86bf0d7c1de4a3d9a5634ca2d1c0ef14790b562d182d4964317642ed81f8963f267c14681df05052c76297870c8e2f1c4c2968716963728a42e4490b8a6a0cac4854b198b6213fa0dcc1b915712af667d8abc962f2b5461846098a5e18245eb423796a62d4411b88ca9147234c43681508d83220c451887e821b04a408686c095ab19f46094609976218244cd49ef93de00ea1d5c00513d1092e1d581fe8493309c614860d0496092432d49f9864236b24f7c6850e2d1a7e6778cf1067e27ba303cad50c0d09fe34f82f504fe2c9212fc99f0aea097a3c4cabd0f1227e208fcb53023e2d4258ac52d1861067e4cd803d033d06ce0d98bc2822f045c52246098a5e093c3048bd49627352c68f8a931a660c8c53381a49623312c1724b0f90da234a586cdb50b0636da3daca570f692c2e5ef8ab8937b0d544de4b098266279a4c6c59113190d3667c8abc846f08dc4f4434986920d34328435f86be29fa583c6470a5d2c164448280865f143c16a832e931b1ba44c649e5933e02bc4f24a019a2a0cba116ca010459236e2978c069053237446d88288d0b14bc38745098d0a1422510ca210e392c0e6688ce295172a2c1174b018e1e280a57fcd3315fb33e455e8d1e8c5318b40b3862895f734cc5334af9988e0b5257bc52f180e306a039c0730de92bd64d48a29078d228626d89b287bf0f7c47345ef8bde00ea385c771143e22843854af38f0e25044724af19b722bbe6da8ab71b6d2bb6365866f0d5115762ae80f680d30a7c1dc8068850f02bc147828689cf139c575c4c309752ba638c871c95cf06bc0d5883095cb1b9c37481f88677130435640c7818e031419d4ae3984e092c6144ae18c3a19cc18d478f811607f2095c137025505763c7815c901733bc4058cf095bf1524317838695bb032c19d44098812268a179c8b305e52b6e4cd86cb0cda1ab24e3c84b138d2b664cd86cf0a92169a566cbc315992b5e457887c95ab048c1c94ad38b9a1be2566c65915992b461c485970add1e6e3c0879a959f267c0e889be9217122c342890a959b14bc4c3824e8e0f163c3834acb8f0a161a504c76b14391b5636a86db03fd065e0cb8a08959304cc4ed4ac78f021e72562c8d709de1a6a12acc2704aa30a251ec5870756155451e86289587043409486c2958308940ff416b829a05aa0afc37302be07fa372c6e50e3916e62b085b8957f34846994a718f0225a24f7c80703fd) (ReplayFast.packedGroup 6 0x36dc48b8af911ea263c5128ccf139e17cc3ad872515722c4c3b28d3719b629dc6a5849315262d9c0d28a651a8e34cc68f834d0c7e2e0c01d867108362c9a555c9a309e1106e13c86cf022d094e3ab8252872326a44d289a707c613bc20d431d933e269c01289a504ea0e42012cb7b1352267c0ef89a904fe002c4d389a507c60094233848313361a445d2849517862ebc1348bcb1616302c39a8a951b26268c66386731a56124c66d8d151b8a37c461f831d167622cc2b08251113e301c12c85e300d6304c1458aab135209fc4d389a507c6267c01284670906266c3488ba5092a2f0c5d7826917962c2c6058d150926336c6958673198e2a544d18d93063a2cec128889f0ac222cc61f800b0e6a127c6e28da71be20a744ef89970bae20542778adf097613443b58117122e354c5984aab95562d725bdc5e301492d7657c8ccf093e2c442878cdb19ce1d646d38d530bc60cbc5898151067e26e218ecc3f135209fc0058c0b0e6a127c4d289a707c6267c6e28da71be21cfc0578b251aa60bd444f8c0704b22c442878ce70eb20c7457c832f199e36d46db891716ba2c4a18ec9a9162a08445bd4025934e26945d28493092a125c4d4899f0f7a00942f189b1114e22344cb830b015e277c12e82830ac2099430f815102620da42d8889506392e964d489a7134a0f8c21346b98d72268a0e2c419038917be5fe852d0bdd204e059857507060b5c4094a0f9116220c26047f5911e21ea1d8c3b10fe91ae605f8a0f14c61ae23fbc8931535048609087f6879b16d445583cc896b26a427784b4927f34fc1cd8d4085bb0d5416e476f87ca29e238ac7130a5a1c520cfc76f1a8104fe4cd813f033d196e49f865b0c192b761d98adc974713dc4b084ba952b2a544d34ba18f2e10a24f3c13713cd2e7e47e869c8b5b05f428f412d82a2188c09681fe8a27338c1a685ad19e10d06571851285bb0b741a04b9b934a1234217842894831ee41b447a18f42266a33dc9a702f619ea413c5610b7918164cb88270e8a166c520860496c7269c23c8b629583266c2a6894e8a271834001893f03f90b96172850f15f2144a2e7c2f70712173c0ff427f816209cc134831f178609fc5d74313934e0c4c28f421983ae0862276c9a909da26a40f584ba838b1b8c56081c496bf158445987570b6a1882350c25d097d144e6a986a0852f0a5c2894b3383f21e5447b46af915e1ec43574aeb87121e4c2204a11942226a2566c6f103f128463cf89430a2d27f60ba8b5e938f23f423d489b84ca1d5c11948078b6e16d411747bf9736273a329c3310ca508b6116822a88f711ec4d145ad869a2ccc4038cee897316b44258961138e2a2225bc9a9096e12e22d2c89b0a9a23f43eb4589934e0f9c28f438789de0e1a173c5890b4a0b9a39dc2f51599093e39d824f1335101e4d1840b1422101a29bc491113913de27b89a48a5f03cc0788a24884b175445584fe80830c1c020427384e62f54058826917622ebc4fe8bd6874f21341d34387884a26a21b6c5370f7d0b5616a852e862b0e1c4cd41e5862a0db20b9c173037101e60f28078880f101c4d1476395d626a2286c0f30ec512d64d4850d09692da65b481b8973b007400c81c49737008c00f81c48363055c0d886c48f4300f43d04b07807e034a33dc67b134927d64d3851f13ea1af214ac4790529262e23c86bc86070b2416b8302848b0d741224499934e11e44c54173863e269c5b48b07175e2f2c5e1849902e52e6654081fe972f259c0ff4b958cde09e2566cacd113d235e45b82be884b235c2128a630d452e4e4eb851e97231ef45b8442d853a0be2214c9a5085a27cc2144a45853a2b3a04fcb8d013d10ee3c9843b0fde201c1a141178b0e07fc2d586268223291408b81110aed214642886f8971f22bc43a41058c3e04143154b8d934619c44a181bc97171e7c4d44b8992861a9a0c1c9a703060fc42134a9f953e07da4ffc47913fd2e1e1de85b706ed06be0d781bf0fdd23fe3de8ad688fb23fc23e4b71934e12142334b0796161a440dc44b182fa119a12fc3ef07e212c412f489f9786266c5d78691160d216e14784cf03be227a429cd411a7e1d043a3876f90a6216c4da46158c2a0c6c33942e985a60ba21eac9a303fa0b7c1ea4441914e14921b4c8a708810d866a48a6486bf08ec11e835f06c20da40fe447b8ce21dba09ac9a308f604d44d149d994ba27622c5cc0513a230842c54b17932e166c44683928f7f07e44bc87be82d707f41de816a86db0bd418f8bcb1616301c1b68b170a5d165e44d859685ab147416a49ed982627b2421c8b30b56210a37ac3e3134d01e6006834b00f21bd241ec8ab107907160e2869113352d565aa89a683f708340fd873e88cb11945b84b85933e0a3c0e889b697072ff4609852d160114be17a831f17962c2c323852f162a2ff428e852d0e2911c624184709703152c4e94605932e226c2a68604880f04f421a840696ff26a44a0879f0a2d21e644485370501184e28887648c232d4c51286130c2221e25bec91715a226e25bdc4ef09752de656c88bd03fd2dde5a9864316a12dd636786a883030604354443991fa19c421c4a1b934623f433388c708711b761de811914fd025e4d281551435023e04b808e8adb08ec11e856c811f023c36e4aff94ca2bfc6a34299936629fc14c821a865f))) (q (q (ReplayFast.packedGroup 6 0x238c4f8882e97572c743b0852c94cb29943398d4697272cec4e2865896d32c2c4c9825096cb0f94176898496af2694249842886cb16ac1b24b3392a620aa42cc34b16251a1e34388b690ab1f444e846fb8df6216442a81fe962713bc0eb84be907322cc41c4ac18e8a2b0245ac8a711692bae609852d18362d82128c2511616238c4f88b4295c72eb45e588e314162ec45a14abb93362ebc3488b5695730bd446d8691176106e639981b893cb1c343e8873513a2279212bcbad04ad279e67f8ab8938f33fc55d472599fe1c923acccfd157516ce2d98758934316cc674450f8a1e1d6244fc50f19d109ce1398c088fa709cc605400b84e6002a058c0b118111f460588c0a8e1b02c4005424f849e1c32387c24f0e1d0bd61278c0681370bd404d431f85ea0c7a128c25101351c5624284970d790b9617281f883cb079438a45f38be6265a3beca3516650b560f282d48d4b1a5c589432f865e267a173c5df05cd0c7624a831c83a7074c4f3464781ea2baa24ec9c71345123e06f8b7e87c30f844cb44198aaa2182184c7d30fa21a9215ac3eb0efa07e2149c7b113410a165e58419161505ce4cf817283731cd41424173934e2e1459d825116d22e140b988af02de331c3d88561134e06e459d8251016a02cc14987cd0fa21f0424b89a51082109c5c9817b08f6266a149c7b10dd105ce4d38b851676094418f80b1060e05cc5b28c3f056a2c445d5829307422692149c99f03a22e142598b3b04a2227a0dcc9a707d22e1459d8251063e02c40dc8307187e12742478173113e2b8a0dcc16f198e2e142858b271676094418f80b1187e06e4457816f198e1ec42b089a707d20fac4d28293170a22bc2b083e9167609440b78cc70f62269c5c986e916d10a4e4d186711286231446388fd0f3e25e451482e70a321f1c3e9868f0cc2174c21388b702fa05ec35441b993362ec40dc829316ca0ad45888bab0612191c5e18abc97671f0428c4b6996d22a2e1498a8a9727269c23c816f198e1f1c3e086610cf60e942368b69061a0c2c13880b303ce2e4a5d4c30d0616079a5b4cc3f063e02c45d78b6916ca0ad45888bab113e0a9c0c383b495c72eac5b289e596220ad2480c68d152d0a1648082b482df05bc61f849e82df05bc5d882690162266c5b281b904a22cec4cf80af0552074414289a682df267c57180b1063e09441398b3b178609a45d7816f13c92b8e5d48ae3187e127a5d4cba9187e127a5d6c251063d2eae6058c0704b12b8e4cf8b65134e07441478b851676094418f8a0b0ac21d2c2f182528cb7304c296827e88332b8c5ce84190cb52ea6609800b0a5a1cda5b2c00b18161cd23adc9a507a21d6a33ec8e71345147628e867c93db2d4c3228b5080f3004c03c4311809e0c420adc1d716c90486090815a8cfb19f44f64ba783ae239a5d2c02100320a3c1de807b03a21a0a5c9c9d705952e0e01f803d0d4912d625a89a8844304f41de822096bb14b4501412182421fb245ac7b111691b6e5ea8bd7173a1b6c57747898f120d3241dc4f710752cf62f1827a957b2b3c4d34719934e2e4a25fc4cf09370f8c25f43bf869a2af4535871884d70efc24d826a9663269c0c685288b5f177c2d7860884a722ac12947078de61c1a28cc8af0a3112764d383e9093a27d23e0c7c10f8e1fc24e6c99701020ecc14789cc829b26940a6843501f1135e04084d694972acc525855e962b0a7417c408981720222589c67907951bf61f483d10df912d61f184b4960309945424af98ac21d5c40845d191c21742555c5550af120262b0880886070b6418189a2951705ec20f425d84ba164a505cbc30d221b9a480c58b162106660cc81930d8923de0e88241046511f623e82c29087212c42148f1891a12444d948eb915e278239dc73b0e1d233648089a6833f067c69f475b934a0bac21984288eb31d643ad8a6b19cd20be17a8646902316d4404c8b30c551e46164882e8ef7077c4cf46e797962c2a349c5d5164d192618582d08c17020410d8b3d0d2517ce01485dd80720ce22acc4df16c9141e186860a883707fc1ca881113fd058e4048a8a82b305640b184fe820b265c08280d6879f020c1e743d387a624ea1c8c9970b0e141a19fc2a3055626ca04bc097085203e40ab831c865f074414782f8863b125c54842ad855a0ef218ac8a70f2a20e2172c7910ef623da145c6cf0af109fe60f8c34834b23ac47889b4831f1d543af89b4817b19dc505406d8e762c02012c99f134a26a44d383e3004a010e4d481eb096900964d489a5134e0f8c555831d133e00944d3804313ae01b44d4827f001605ec4cd8691030e2f0c5d7826917962c2c60587350bba227c6038259187e2c4418085e31aa626941f186731a56063c68a8dc51b4e37c41c88d9316f6229c663850f034a26a44d3899f004a062c0c68b7b198e229c1c88d93063a09fc005817b13361a440c38bc3175e09a45e58b0b18161cd42ee889f180e096461f8b110602178c6a986731a56063c68a8dc51b4e37c405780bd132e22344d8828b132e2c44287830113361a445e18baf04d22f2c5858da70d9e156419f83150a921d6c3a28b1515f20cbc6678db51b6e297c58988f319b61f843ec86c30af207bc32488cc85172df41728b31162a0dec4a986710dce0bdc2cd87450e09069659d806b0ac2304c598828b1b6a) (ReplayFast.packedGroup 6 0x2c4460b8cdb180a2f0c4d18d9509be12bc201899b175e1a444178bab163e308c3b28a77130e36546a98d2b0ce6336c592831f17fa02c45de858b187e2c4460289a309be100c4cd869117862ebc4178bab163e06e460b8c230eca29dc4cb83d108f20bbc05f84af1b8a229c4cf84b906f622dc6d387710f060bec39385351b7a28fc54988c114ea074415480a5133e0aa44d183d109be0b8c23c840d085e10c4170840717e21d4402682ad009601fc045849109ea02a4074868a814b0d346718ccf198e266c2a680a516f62cf4216817d0d59261e4f78bf914ea23045498a1f0f060bec39385351b7a369c51f479980de1e644cd86f112bf29a451a8ac6901316ac31688088e07257c38146858d0a261c3874c1194ce303c4fc8d93051a3042606cd9b1819303e6cc8c0d151e2f646074c4393de2ba261dc50b198d2b364cf82a903a2099c4d34799934a20543c5c99f134e0e840bd830d06161e62362ca9317861a44372831f01622ef40dc858b1622305c2888d2b0e6e1c841918361159a366c60686c4891737146d3839b95260c8c53389f918761dd425787831b260bec5ec878a84070a4414481d11b8a269c420842707460e6c6c98a671b3230345478bd90a6a122c17d872710b213bc4ed815304050e8e0e98a96873734fc6a0839b074623c258ec9b3163a261c12746c58d8a2692566c31b0ce51b9666d86e5059d2a3e6d3877494d327ac56646c59b4e29a2146c4af1349050e4cf828d0285060636581810d8901360e88a1917e22a3c0264c4194ce19ca5dec31f177930ee5498323064227e43c18dbd0f160bea61cc9a912c2172261bc7d313a130d658f8c2298671c9c17d4319863219ca618c9790ffd1de627b8778985f04442154c198ece299c53b8d990eea36ac6df8c18985b17ec5424a698eea2c6a262c4c5052d0ff620083fc93f7266453489fa98572ba43964c29924e231c462897910e9264e4c9809a91e723cc1cf428598262154142827e8fef17543fb4c1d9b4e2694695898f11822a4c1918d1f1a663072613c79512f115464bc855087fb0ff43284c25830e142227dc84709f529d63ac8a75176d308e5ad8bbf14eb195453a4c1d9846299c6c989f9095e3072611cd2b1b4e34cc3b48a93147e1dd45ec8c18983b1dc460e4bd99b4e36fc6d58bd88b4f00fc2d3499393261b9a610cb0b05e130665ea8c18983f34cc5fa8afc84af09444c982568e171d944608a770e1530765ea8dbd1833306417d4c118eea3042607c783181d306629a8b0a981736646054c1799b61d745ac850e84db1e541364c1594ee2a4c3b88a3f18231e0c6de8c0f85f61e2e29a87268633351c18c47738f1636ea190c3210ee530361908dae943f287c3b94c0b943e36ba3b4cd391a991cde69b87688e6b34dc6a6400b80161cda399c7330e6d1c36386873497b71ccc39a47839bde1e0a394cdef0e511c9e6f7872697ab37c43c14b659be21ca2585cdf10e4d0ab615689a28443006c11048638bb2218a4d6cb651349262e4d689a687af262c4d3424f85ea093a173c6ef05cd074e1eb81d28c8f03bc323448f816e123a4c7cbd517f50bd604d82f48dc31e5c07c425784ae2c2a36fc5110ecd111622288f5131e2f6a298c5310dbe1b82604c8350df11ac627b898486eb297c5e086b106e92ab64558aac980f29cc123880a8f7f11e46c946e38dc61efa2abc5570c5e204204fc09f07311fce0da84a289b31fbc53087f288ef11dc26c83b7876e0a5a5f5ca5f17820adc5f54c03998e24ba5dccbb9140530066da8db7122e111c1d54bb78eb22edc4e34bff94be2f044da4bfb99b62c7c5f74bf999a2338c3c4440b9346132c20546e596b21b92121c243113909066148241184d2fde01180210f652fd607380eb0d3d2fce07980f50d3d2fc600c801b0f652fbe5a08b590bc92fb61858b6697d736d46db8a5f137223cc31b470b952637c4385444185b611025f4cb3b00752f9e593882f0d0a2d7258ecb1d13652f2e1df8d1e96d32f2c5b44bd198262f422cac2f70b292f964d189530f0216725f1c8db15d516562ca81fe97c30d344e344d389a610325edc9cf17b51b86370853097ab2c7c5ea4bdf9a7e0e8c6a045e5999e17924f3ccc711d2279c4d98cce97a3236c5e84bdd91b62c721a9c5b706a51b86370819e8bcb26844f34509934e0f8c2f2432b8a12371419547af911e21fa3c7c7af0f1d1efe3878a03198e2ba43df82ce91c7268c2bb88e28c530dcc31481fe93e32f0c571865913e12f6e1a08a2093df304c29689ee97b329946cc4bd79aa62a4a5eac68116812f4e2968a4297a3306c4d9c52d0ec1139627584e513652f3e0c6899e9703266c47e88bd116e2e040ff475b934a124c3ad489f999e227a5cfcb9f13452f36459826c9127201c41f429391260a4a5e4c8fd12f92f1e668863e978b099417c4825811a275a350c4c90d411e9e27284c3093507761f48427104a269a05cc7a7135101ce05c81dd00e51e3e3bf879c846b1e3c11a4bc19b6a23cc6db4bbf96b62edc3924bbd8136282c5d84087916e021a5ddc69116861a12571cbc315c52ee60e2868493cf2d044f38bb794d6338a5dac29d04f9262e1e88493060e262a4f8c8db130e0bd2450c0bf0ce2268c2648140805f0d7c01742ad847a15dc15644d589aa2282471c9a307a2102204dc09b1616)) (q (ReplayFast.packedGroup 6 0x185639b8c150baf19cc46045a582ca19e45cc42919a561d64148427b933e02ec13d876f0a3d0d765318600838b2fdc5f981c4851718bc1ae828a8b2f2fc461545578cca172a2a6cdb5161a104402445359b2634842458d331526303c291ca670ce506ee0dd81ab0a55140e4f581f886ff0dfc0fc450190c607e227ac5d7117513c6560899a88b3265c2c6845889bf1a5437d428d851a364a245ca3d0ed111b6455885e88d319bc2264453933e29e4229440d907e1de4295437b8a5a304c5fe8b25132e2cec476870f166e0dea177c9a505de268c4d383d1092a11e44cf89a7030e11b21bdcbfd069a1e245fb8bf306f5101e4cf8a79055d09b6459826c8807258441e416b80461b4c0b543a3934611e4471437b838a27ba127cbfd175e093c3b0852c86ab18bc3678aaa85bf11e418382df06aa0d0a177c9a300960f5c4d242ad82fa1402150c5ab09fd0a4639b8c150ce62302144ccc70c7d096e28189a8846b2ff45748bf717e21ecc12a8a51059d008615481d1003e008452c89f3046906565928b93132d012e592831f17fa02c45de8c3f0372162c5888c17009626a44cf81df19b630145e18997032a19cc12d8b3b102a2714609852d18361cec3b08a03163e308c6688ce30f1229d444689a7134a0f8c27784b509e212ec68a8d9309a2347c3b5850d154a1b546d38d530e561fdc5498dc51696331c51f8baf059e1cb460c426f82ae201a12dc673032a2c9418f8bfd01622ef461f81b90b162c4460b804b1352267c0ef8cdb180a2f0c4cb89a713c6266c5d78691105e2eac58f8c23134a0f8c6e2888d1aa609bc6a9867319b62c9418f8bfd01622ef42c58c3f162230145e1804b1352269c4f18baf105e266c3488bab163e06e460b8c231a561d946e28195134a265c4cf81df17ea096c6638ccf19c60d3460e8d15096909be25a8da71a5634545be8bfb0e16364c278425b81ce03ac3d883950b49080e56881fe832b012c4d489a30996267c0ef89a707b212ec234414399b62c444748bef0ec209020a0cb610a5903a6621872c81172fe468f407f83a209ba025c9a7132e01fc3cc8997111a267c0e8804b0286175c4d88b4b1349012e03f89410096265c446850d0ed61b54592831f17fa02c45de8c3f0b162c4468a8c051826306c296876117f619cc6e28d5319b62f0c4cd8baf105e27bc5fc8d1f154a05040258d15164a0c7c5fe80b1177a162c61f8b11180a304c60d852d0ec22fec3398cdb132e01fc4cd8941111a14343b586d517862ebc41789ef17f2347c55288b70372305c2888767133e0744045897112de03a40258d1519b62ff45928bbd180a304c60d8c3f0a5a1d845e18baf105e27bc5fc8d1f1a5634ca074c1951252247449389a509de2d1c07487b9111a266c47f8561055228d444a866704f2141447c83850b8a1d5452d41959aa62a4c19186731b8a369c608414196762714372872d0d8903a62c789f681c323743be40bb83161622054c003022d02960c581d28117265c44682c70ba901fe4d28997111a267c03f85d5115e2d2c43e407f964a0c7c5fe80b1177a30fc0dc858b1622305c0258d150a22336c6028bc313362ebc348882f17562fec0458997111a17542be87070eae17543238bcd0aae07fc3ca807e811727bc6688ce30f12347c6e289a3095e365469586730e6e23046998da705fe0a843b88a3f1b7a242c12d8d991aa6299a03fc8951289012e4d389a51a5619cc66d8b25063e2ff40588bbd0b1630fc5888997009620542968c051826306c59d8bc3138a19643428b23163e280c6688ce30f1229d446081b9182e308c3b2899f00fe0f8c5898d530a161cac1b783711526371466387bd1696275c191899b175e2a5434886e51346364c6d38d21147e34cc3ba8bd914ce2c6c4858d990c2a36ac5f88bf515e101fe695867319b62c9418f8bfd01622ef42c58c3f1622265c02588150a5a30146098c1b16762f0c4e286590d0a2c8c58f8a0319a2338c3c48a75118206e460b8c230eca267c44688ff1b8a0e844cd8baf0d221b946908da71a660a841918d531821012e4d286731a562c9418f8bfd01622ef461f81b90b162c4460b899f19b630145e189970096077c4f1899b175e1a444178bab163e308c3b2808b0f3227bc58984ef05522fe46a9836f06e2295c52c807f14ea275c3d98cc71182114c1418ae9152602ec69083231a66080a045c04b07c6133c4d18141026e2c4c42c8371179e0e8a026c36f06e2275a025cacd1336265c446804b0baa15f2025c997009a267c3cc81d1055201fc6638d2b0ce6336c592831f17fa02c45de858b187e2c446028c13183614b43b08b1f0d222f0c5d7882f13de2fe453a88c10372305c61187651aa6022c2458d331a422ba45fb8bf10ea2038407683bd00962caa045c997009a267c3cc81d1055201fc6638d2b0ce6336c592831f17fa02c45de858b187e2c446028c13183614b43b08b1f0d222f0c5d7882f13de2fe453a88c10372305c61187651b8a22346a9842d04f605f439e808b07a2267c15481d105f230fc5fe8b25105e27bc4cb847911fe0a4414481d119b61af424584911a663484574875114e613a452c408b9372364c6d38c1480ff250444688a70f62153447e878716f61e3c29185a50b2e10b444a8194809b37146a986731a562c9418f8bfd01622ef461f81b90b16) (ReplayFast.packedGroup 6 0x12a0eec9a305de132c23c87450c8e08c425c81dd0ffa07fc20280bf03f605f42e54231934a096a0afc953132e22344cd859b0e8a19c41028ae50e0a1c8c0af85490e7a116444a4211934e26940108509030e267a106c88d0c8e080a103c3e308e108164a98a70838b21144528899143903b60e282ef0042267c0f582a9134a13bc4cb89a70f160f8c4cd8205133e269c01089a507c607ac0e2878b133613bc52c8a5705de265c4a080ed0ed60c1c249847d017616b4446850d116e09e43378a0900061cf40fe829d05d61fac02782d305a1081601284bb085a0ab415784d10e7a012c4468a0908fa22f20e2c021133e07ac15489a509de265c4d389e307c6266c1bc81c5134625a43c0820713d619c43a2859b133e171c1c0820504922762103c0250976084417c41c5933e0f8c0f582a909de239c12d80a5009e114c53c823083531d14446827a82ff1e045994155935224e44ab869a81f7336c14840a9934e120c0bf898a8137071401d4021934a0084054809b134e03b6025899f030e125421383e5080d026e61f8b2502aa2ebc04d831f03522154588802119b6266c4d2899f132e26a438380a9134e1d14453859b111a03ec10389a30d2a1a445e1882f17a22c7c4f28c170d8a203c2578d950ce637146a98da700320e8c5f8820d132e269c4d28707015205544cd8745114e166c44680fb0352081c076420d9a2a2d043b38c151a562302103c9a9041a1d144cf81d10ce20aa44d4894704920b14102879f0d0a13dc47b81570e12081c464420d924a1bbc3768a29040f1e043be41a9932e05544cd87451352229c2cd888d01f6251c4d380a912c21bac61c81dd14660fa439d81a9132e266c3a28963017e07ec458817d0b9506a62a9838b0352181c59088950aad03ee4cb85db01f503b64d183d1133e0aa40e88963040e083454182f901d908c64128230849316344318381146108164cf81d1055205f434b82ad03f61cfc4ed820514f22a0c00085b70a010776375872312590556054878b134902a64cf89a50152266c34540a9964a0c7c59d8997138a095c3e8870d0042336c61f899f1b4e269405489a31b2a0bbc2578605198e127c6e2868b0d2a2ebc5e189f111da20543488c3715d609246098713182e23a43628ccf0a262edc6a98d2b0c2902a64d4899f03a2008438389a5132e25044d380a90096158427e87450ce2166c0ee8d9308f20f445a3896f111a17544f587bd0f7228d41c9879f09622c2451483cb0c6218cc0aa41dd987e14b41448c13164a265c4e28b3b134a267c3458baf05ea306c3b080a917861a4412b831f10aa2c440108cdb009613c4663871313ca305c3628dc50ce6369c6a98d2b0735055622484f70702055c44d87c2815330fc5928b3b132e271412b831f05122154588802119b614b460989a5133e1a2c5d782f518361d8458f89e5182e1b146e289a703a222cc6d382a702aa1a540c3849509ea15846c981dd084e02a46a9850b168e331c3dc87bb199e103c1bd8bb71a561852207c9a912821d14338859b081d0a4637186e4851320544cb4021934a00841eb89a284f7166c15d8ad9071500864d2899f0ea214d400c8c3f164a0c7c4d3830707422ebc04d88551622266c34882a90926074413d8187178620bc5e8848117fa27bc66889a113ca16cc5df83d71b2637143408da7132e22346a985d5051215f438d829080330064010448193521c1c4cf89a5134e0c1c1d0899b0a6a0aa424981d104f6061c0be896f132e1d1444689a91156175439587a9162e185c319861b0c3212043f086c28a6b354c4cf89a507ae364c3398c3f0ea22c9418f89a7060e0e845d7809b10aa2c444cb89c5167623b455c824913361a443b78bfd13de33444d089e50b662efc1448bb70ece29dc2968dc5182614d461f8751164a0c7c4cf89a5134e0c1c1d08baf013621545888997138a2cec4768ab90492266c348876f17fa27bc66889a113ca16cc5df82890baa22342be8d5307ae364c6e286811b4e29141c882908a6b2f0c36a8d2b0a691b564cb89c5164a1b523b7c9a90e0e267c4d289a7060e0e844cb899b0baa223439588ab12e225bc1eb859b0e8a13f458b80fb0c6218cc3cf87b90ede28d23bcca290cc51dbe514866315960732207cb0914520e042074751934a1d441eb89a28eb310b439e47519352267c4d289a7060e0e844cd899700df1bc4037895e8e7726a44b086eb14661a12385c9a90dd62e22383c9970b850e6e66788e9187e144c5db8767118218541cd8445157d15363dc8ac6815336d46db89170a9a23d4054437f89fa0dfa145c555051515162a2881e8d0f1b343688686888b36d46db89170889095e12b8bbc8b8f154c4f58706832319c44cb891f0e8a15844a3859b111a17542a989eb162e0dcc3c085870322233c2e3889511911c1e3c08a288df7266c33885ad16ce26ec2a04471860e11c22bcc5490af1101e203804a84630744118820505f10e464cb8db51b6e245c4dc88f5072109266098c1b17a21d8437d8b9d1212092237dcbfd132e271459d8b251639101e4cf89a7030e193420346d598760b3a362ccdb18690a264cb87890a160a2234ac9a7092a061c1e884268d17265c1d0888d11fd0e462a4839085272c8414941ab83561362342c9a912861e7c1ce435d93520d74351463f95de2c345fa89c91441))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3a98da71352269c61f802516220efc2c6c7610ef6164c2ab457d8eae25120c8cd33147e299c0c842b5928e166417382b4877f143c1df457995fa2c2c699873105a115b649f8bdf067d15ae5c28be883a7074c483404d809a09f22abcae31786266c5d7869116862bda2a9cb851675151646085359526149e53b82c48a27178c5c745118ce62a92286c5e30cad0e1e4a18387158a1bb437788c5146a30c2285c9a9128628b42f085df14221bb44be4509851e2af2280c9ad03cd13e64d489610e1513d64bc8b72877f184c2f283be83230ab40c844f393ae107a162ca3f143e0b12264ccdb163e07ca25fc88d058d09565fb8bf304aa2ee2240c25514050b1615682c51865114e4fc877504b2114c17844719a2a01bc6998769152611bc21b845d93f21dd412c82fb08a71c9c15682d1051a24320b5ccdb11d224bc5fd822114ee1dc412c82fb0e4e0ab451f816b152510de68a806f1a663102207cdb9051a1dca0afcd330ed22a4c1918a67064227e40af440d854e099a1dfc8c106290e6e5498391947e0ab217ac2f50fa50dfe16f87d282d72304339413d827a007c00d857702d50dc64e78afe86ab2f744d9425597ee2fc412a42ef918219ca15dc54906a90abe46a8b9683e7336c0f981fb16b224ba12bccdb160610320f8c5d71525026e6098be1013610320f2c62d054104d65e38bca811719cc0f8406f99b6022a025ca3f0eea09ec1788b0b05a22994486402180de269c01089a5133e309402589a700de269401083e3133e010c0f584ef132e04d44d3806f134a00841f1899f0086265c27e81e5133627ac3cf899709fa22ac2ea802114da10dc395891d125228d433182f2826b268c2b584c905c60f5c027837113ae2a5c2b08427152a085409a84970f7a266c1b4837e8097012c2498307166202ec42c42058f3e027a0f2c9a700de269401083e3133e13cc186817710b10646124890d05f636e4195409f9336268c35e85ad16ce027a037c06f133d057e15682af184101be0af89a50042269c27782ef132e223403785d5004226944d383e303d6057c102899b0afa23fc27784bb09a20794249847d0b5a1dac0c88393004a0aea0f2cb25063e265c03789c51676095c3e883bf13a21c3401089a5134e0f8c0f5815f040a2ebc17e899b0d222f8c1808c13111a23fc4438bc303ca16cc2ea857d1aa613bc25d84d11a2a369c0258bfb0b361d1421b8373072219cc36f8d2b11820c546c98479105212c41c942ef8a4e268a15dc2650eb1081634589a48323266c4cb857d0b460e4a0afc99f08a6266c4cb888d134e008447f815f05de25044d283e30736012c249847d0b5a170c395876b123a103a0afc99f08a6266c4cb8021128e166c44683730baa1d1458b85870cda269c47f89a507c60e6c15d89a7073600844d283e3132e22342ea84531336057c47f82051452064215dc9a308f212c415d87150ac20b1c0cb8929123d116648682d104920bec1958db90ee611144bb4453934a1a2c4cf4437932e1d1456f440f933615843ec87df108622dc1c9862f0af110365f08b590389101e0c18b590311101657e8b5917950efe0378815132d0e6e4cb8021111a23fc4d283e3092a206a1c9c99b116e2e540ff42f785ee07fc33b871e862b2a4c191877104f60c5417d437b921a0b421bccd2b04410d365ee8140862b28fc1568b0a85ab27d437d89a2800f0b5428e8cd1000d05ae00d801f02d50a2e2a4828a85eb0c7c4c98bbc85bf2b8c5d68b6885a336fc5b742c59b7a1ca2157cdbd16c90ab66de8b6e8523366c6d5428999a2268213dcdc517a909666e2878284933714325423196b61cda110c7250e6d0846288873683f72d6c3b241f38e4a1d920f8c7250ecd077646d8258838b0efc4e34189877e34820c1c34d1a410606583899682a71494206412185be15b2076c1811335008e0118220817b124c4d240bb8176269a044c301182d01e658881b9182d01be01089a501da269c1f1806f060a0c1c249899f01121c62037c02101da269c4d2806f038a075c03c899f055213bc25f8089009e275c39f845302a62ca203cc02101da269c0eb89a509de012c25f8495030614240c4834a80df2694037812100de269c18389a50042267c103899b07c6124c0e280ed12c20c144cb85290e3201e410785b70179048613189a2817b0c54534406f838a03b401089a5132e269c1f181dd0096267c0fd89eb12c2229c519806f134611e42a78437017a07c41b8804f13ae109c54a8a97092e1ef410a845d024107c60768021134a269c1f1806f134611e42a782e3133e08440f981f107062d545b18bcf082e2a7a108c1dd03f6012c03789a3134a03b401089a707c611e42a78437017a265c51988a7038a25844f588a10e8a1bac4cf87a5082a109c35e817b02fa1ef41fd85cb124e244c2ca86a512ce1df2037c997038a07ec03740798316275c53c807883f726944cd878a83bb00844d389a50a12061c4cf41c5934a03b44d3802107c6010c4cf406d97fa29444e4806c81130dc4044415f8a8a265a076c9a50042269c1f180ed132e278c4cd888d03ba269c01089e3133608444cb89eb133e077c4d283e301da01bc012815f1336269c4cb8493060e11f42d681fb13361d0c5178749085a2774132820d1566039c0e28903120a13e43f441fb917a2b64106415f82be) (q (ReplayFast.packedGroup 6 0x50c03786df154a2a4c19187710ad627e4156824905f60cac6dc890d1b2a1494147876c852b142445784b9134e269451a800b00a22d1c277834707b207ac2b084790bd6125c1d284270616062c4eb85750aa601c40ff829518521f5427a891d05e50a564d385090ac212e44d28a35168e17ac24b83d9084e11e41d2830b13ae062c2ba8553187e01445e186910cf62ebc6d38c13170a102c6ca8d531a2a30fc02885091786002c51a8b47164e2ef461b8b110d222ebc4178bd117f605cc60b853d0dbe29dc2204097812e108c2bb845f0529173e0f582a90b8a13ea2d4c427152a125c3de81308ad734ac21b4557934e0f640f58a950616074a038c0030d9e1b240ab842b0c9e10bc218857704c20cfc038811301b5102e59d8b270076102c1d5455389de0d1c1ec81eb0a121b2c364815708560a3c217843105f20cfc15583af02220f1225cc00b09721bbc25e44b98d2e05f44d38561112a28d44d283d1084e125c1b44051915e14242b0800b0dd6263402886f1146a15e42a985090ac2002c375898d00a21bc451a84b9134a155c2b5857d0c8e07fa2a9c5530016263413688948aa715f42d4856b0aa516a6284898d00161bc451a857d0ce222bc4a38c290b2a07fc13685508b2b1e140e087f30b3915e63ab8b850a4915ae3ab86cf0aa21b2405b87110d09014628489a50eae263400586eb115e15844a389a30972155c3e185790b522e1419a88d30c420144381888b0ad515e6284800b134e268c2b0898d0eae26942ab84790af20d0436783a50d921ef433c826d0aa115e600585090afa22bc2a9456b92b218da2abc9a707a211e444a84b10aae000418681e6897326944c6800b03d6155c25c85090eae15f42bc8679057e1b3c2b54579931a28d4284857d001615ac13685508ad7191c0ff455782fa225400081d28aa716d44b088c28a8f28d41a085510fca231452645458a7a26e42a24525915e15840a78615104e05fc4bc44e78ce2251c3d68bc8881f1eb42078439118a151a262caa50dbe14d2243c31b05211106257806f154a2a4c50f8a3f055a092417d832b1b7224345338d2b1a65103e33888fd11121e1c2cd8a00872b22243d8839485233034148877505a2092417d840f06550efe6d386168777266c5d78bba868f0ee424384c48017002c4d343418d9e19aa19dcc130aae26ca19acb0f0c2901ee5508b0f0261002e4d4800b07c62692005c00b004a0132005c00b00f614ec4cd42858d9606140d8889a842730fc512856a83530d1c5ab407b80f6304c284869100160c1c3398d15066a331c0b78c3f1aa62f0c29d8baf04d2282c3e989d11622143c0f181a90016098c4d241a99346364c4a9820d0bca1b7c53b89a51b4e124c23e85ad1a560efc4608db51b6e2a4c2238a17147e232c3ba827b05f62c2c168890d14ce34cc09a81a9164e154c01d420d8ec209020f1cc13042504761688da7121901ee284800b00f6268c18389a9134a124c2d6847d0ce214ec56a811d03be26a208ec28f0782099408e8a4b115a241448187e50e821d1c220411d928a229c458838912ca14940f187e70f8501ee00582631349002e005899b004a2a2a005c07b182634ac3398d15066a331c0b78c3f1aa614245e1811d1346364c0058497084e26946d3817b175e09a450587d313a22c4460b8613042629dc66d814311820832005c11d1346254c6c989a900f607ac6098d2b114e336c3398d15066a331c0b78c3f1aa614245e1828f0a5a01a45c284e7167615845d6837f050a2c4460b861314ee369c012800b09c60f0413e858d1b6a36dc48b8265055605f4497867711ea2acc5398afd152607fc69988a30095084e2a98556841b0c545498db51b6e245c51f844711ea285c3ba89cf068209ec3b082fb125e15e208ec25b134901ee2848ad50d2234ac4538cdb0ce6345419a8cc702de26a461f8d53178616545d78269141619b40be868b1346364c4d28da70c32083424b890512060a3c03483c10ec609944a281e301ce2fd4367875d057e184c0ab833b162223a45a088c1062a170438d807b09de2e14155871108462d7c08e879716d90836284868b134626a430c866d02fa191c56a88a714960a3c1e082650d8e22c42e781ff041a2e8c10980db0c750cee3e981dd170a2ac20f1c9530ce2191c45388b10b9e07fc1c4820d12b62e8c2cc821307160eec441888b03c6060419d468b934a096a336cad50c320a3c13e461983be26a2018c3830061167e0bd8b4f01662d522cac9a9004a2d3a19ac7b10669152e4cd866d154d0cd64448695135207ac34589a30f0e254c4448671134a2e7c37a86190f6e239442b81c3116e00942ca803f0f96152c4c1868f05860cd4147859e8d2b266c3748a8a8d1f291c2b0849717421a3a1cac8fd07291a2e12d89a4872b0fcc1ca854b0fad19de68a85e5125e34544608735183e14f232bcb4306a9192e2f18a2c8c5b044406d459b8b36266a026c9a9051e21740ef804c8c37364c293461993520f8c0214617934636542578526896b26a40f584b486270c4c4d34615915e2d1225bc9a9099e077c25b460796762b8a2c6cc3f0b19181607a80f101d61d5c17b454791fa1e7c44a854713b9176e3bc81f88627124c18945d780762f1a2e3c5b11129166e2a58b748a2b222428a459591fa19c42c9894f0d5205f45da400b9786) (ReplayFast.packedGroup 6 0x1714211842b00921e5c0538be509ea247441c415993461fc43f681b10f2e03e40248423014e0df422b845f1552167201bc9a300162b1c44a4035801600d437784bc806b142401b8265134e11e40288c13115e1a4400589471a2a30fc0b98d53178600d407880e701e6166429e860d035a1ef43d887b90f7628d46638a29042a19944d28da71696262c5d7818d04d2282c61b81e316221d840a18c170dbe05641e881ab001505665c2832f0bc6056448f8b27042601bc5528a930716185c4348b7e835b00d407980e70c1a03c429e803704ca0144609850919b61a440058d15134e30fc0b98d5317862d1c5938bbd186e2c4460b81ad134a369c1e8815302f62ebc0f182130ec201bc5818bfb163e2a940458a9308de11745338d2b1a6506b601a803704ca22bc00589a703d60f64165818d031606ae02f807102bb1e5c1b2405f8aea168201ac03704ca12e44d3847900a222bc284856119b6002c4a38d15187e05cc6a98bc3134a369c1e8815302f6062c5d7803504d21ef43d887b90f7628d450583a5198e28a461b81e302862c4460b815d031605ec4d283d108f222bc00581eb09de06dc02f415d83a206ac07a80ef035e14f436f815d0f0a06fa0aec617152626cc0ae41ab8a120e9445788b700be14cc27b81750c1d00d64d3803704ca26941e881530316063423c8035074a0c2c2ba85a0806b14240058037097200d43aa88af0ac21fc43f681ad116e14cc0d5867502ea07fc2e6860f079220344b78448835712e44578561134e06ac4d3803704ca26941e881530316063418585750b4106ae0f4800112f207e41b689ab035626020f4c9a7006e09944d283d102a6062c0c685750b4106fe5298b7e836f03bc07a84fb10ce171449083ca80bf199428483a5134a158445b8533036219d402481ff000615dc07c879700be1fbc328812705b21ab42ba8b14835700fc4ca4153934e2a5406ccba9059500d60058b47097200dc13289a708f20144457856103d60b2c0c6818b006a0e9418585750b4100d60f582cb03162694277834707a21fc43f68797035a2e6c45b81b101f201241158423086215dc2488039022201c44eb8575006a138c04a80d880e3013c16c8648806f12e44d38479115e14242b0800b128e00dc10782e70b2226941e885a903160e0c1d286c3116e06bc4aa81ab105500de01b84b9134e11e428485610016251c03880f30b3206dc3de8a35074a2a443618175079225bc4b8886902a506de284800b00e2369c4d280f101ce14f4079860d006e014460986911a2a269c61f81731aa62f0c5a38b27177a30dc5888c17036e08540df817b175e078c3b0821317f601bc36f8aa515260c8c22e856a837f269c1e88a95152e0c2c0f481d2836f002c0b98c3f00a214245e18b47164e2ef461b8b11182e01c46d380f101ce14f4079860d006e304c3488d15134e354c15a8cc7036e05ec5d781e30ec2050c10986df1a5611c20dbc9a7134a0f4454a830d0616079c0e941538d0e20b2038c0370a12158425c87c3134e11e402888af19b61a4400589471a2a30fc0b98d53178626946d383d10b5205ec0c6818b175e09a45058c371622305c0a98497074a1ef41858383168e079c2ba8b27105e2f445fd81b7015a1bb4332807101ea03bc0ae853d15261b7c30b87090f0a2dfc34281570d6625bc27b842308561e5c21a83f9094620840df88031062223c1528741089101c64d389a507a2369c23c8d151aa6142445b86c902ae19d40ba81ff0c1e13dc6958071085619cc30988c107720a5c54983f70c2d06de68a8c3f00a214245e189a70ac222bc25c800b134a0f442d4817b175e09a45058c3716221a4423c8947006e054c1d287bd168e2c9c4178bd117f6062c1858575070605cc60b800b168e369c4d284b9115e34546a9828f1a5619cc30988c11526185c563897903f226ac4c080750301057607a80ef0a7a2fcc68a8aa515fa14546014153915e158454886c3026222dc51a81af02ea0f244348a5315ce06dc3f74097946a04c201bc00b006e1bbc25e4037897222bc00589a5006e24a449586ed124613d451a887f121e05744d384ef07b214242b085eb092e22dc364815708461e5c37f88170a5500de4d384b9134a22bc0058947052a00dc2cc8557012e055c1e58921121d025e11284ef07b222bc42589d5105625fc16480970f2e0d9201bc00b02e630fc02885091786269c1ec82150b3e2ebc1348a0b186e2c4460b81e309de158425c87c308f222bc66d89471a2a354c01b87bd0f620e946638a91068207240c2814302ea14f40ff869f0dbe06bc2e78b3b067624bc57e8aa51526054c3c28a53106224dc441888b0891054e6d384af1aa6365453b8771147e0ab412482fb065636e44868a671a5634ca01bc9a70a12158445784b907b216a40058173187e01445e182150b3e2ebc1348a0b186e2c4460b84ef068e07ac23c8c130d2234545a385eb164e125c1d2882f06160e0c5e8857517f6154c038853d03fe1b7c5c2840b0e12055c211842b0f2e0fdc25183d3037e00dc0a982ab04c218b2205cb47134e369c1ec84790a121a4468a8d531786365453b840b08810a564d389a5095e14240288c130d22002c68a8c3f02e6354c5e18a35168e2c9c5de8c371622305c6d3829501e2039c07982b50a7a1834663855702f62ebc0f182130ec2))) (q (q (ReplayFast.packedGroup 6 0x1f5447781c310622ccc4bc838d02d609da053c00b134e00d418389a500920f5c1f4806707ca124c05d857502fa19c401b88af0ac2251c05380d9065d064e27b88af0ac20adc3108a850b6e21b411782b9136a20d437c417f8ce222bc2b08947014e03620b5c6431509057645b81ff03260afa020c59d17ca0b244bc81f9135601044c040d982b222dc3a640a78f0a07042ce81b50ff1019e4d38035060e124c05d842707ca15d4147841e809300d44d183d7134900de45785090ac2269c01a83070016251c0f58037134619c44d2849307c613bc294847d0b5a019c3ef87e10f721eec1b28a29097a1e7c0de804900a1019e4d38035006e0c1c4d285290926268c1f183a109de19c40f588af0a12158400589471852019c4d18671128e26944d383e308fa22bc61481bd09260c1c2d683a109de158413287c300921f941b2809f0e821d1c3f4891d0d821122033c0a7013e01443a08747162a1fa448e851280a3268c33889a508fa06f44d38493060e16b405d83a1001622dc04f81b1162a26b42ba404984ca1584228874d02ae22dc0ae8984806f0f5c4d24035801600d437784bc806b00d44d186711b26014466d85090016251c68a8c3f02e6354c5e180370f621ee43dd8a35198e2254514879f1192176c0ab89a51b4e2d2c5d78269141630dc0f18b110286305c474816b001600dc51a89a50f72225401a89a30ce21eec51488c902ae08544578561128e269c0f5834f07c60124147876d0322099444d82f90aea013c105893a8093002c4d385090ac200d401b87bd13461eec3cf89a507c603643dc88950ce228a4464834f03d605cc61f805117862d2c5d78269141630dc5888c171a2a1ec466381e30286369c0ab85db1b26336c4a38d530d3e22dc0ff8003009226941f187bd04ca0a8c15580670e9a0e141308271092e1adc13c86a90856110c21e803f0b060254499404980921c6c6958673041a0844460892f02fd05ae57a860f12de25c4439886909ee06b468a826505522a1459d8beb067634ac0b541ad835a14b43b041ad925e19cc0458a77035e212c0d641af9b4e345434f8afd154a2a4c162871b03a201220d6c5991059064630a886b11a505fe53b8a9315fa1dc40c840d9934619c44a3878503822e342ce8715036a1362033c7bd172212940de88b70a3500de01a8d93134601446098cdb0a121a4400589471a2a30fc0b98d5317862d1c5938bbd186e2c4460b803700ce03c407380f3103214f43068cc702b226946d380d9175e078c3b0814304261b7c0378a77154a2a4c22e82c514ce165c5774159915e15844a3826505520cd429288c70791019e01b800b02e630fc028850917862d1c5938bbd186e2c4460b8035134619c46c98c13115e336c34889471a2a354c4d28da700ce06b42848bc31aa6002c61f8051006a2d1c5938bbd02e630dc5888c17006e369c03389a705522cec0bf86ed035e05ec19d8158835f002c284803500ce158413285eb092e28144d289a7084e0f941f38906835b03645d7882f17a206bc5fd8b1f0dda286c4638663198e165434f892f15fa19cc0458aa514ee2a4c22e8a670e5a06b20d7cb1102b106b61098ae881b3269c0bd80d9074106ae4d183eb09cd05fe2848bc31aa6002c61f8051006a2d1c5938bbd02e630dc5888c17006e369c033856104ca17ac48282a916761f0c50289a30ce2364c4578cdb0d22251c68a817f14361c24463860f0792198c66381570d66165427b896f0d3e28940ff88e9168219645e8892f0ce6255c0458afd056e29dc5528621152620dc40382c509460ae42e68bfe82ff14245e18d53001630fc0288035168e2c9c5de8173186e2c4460b80371b4e019c1548b3b134e05fc0bd833b02b105fe284800b006a019c2b082650bd6125c50289a5134e109c1f283e7120d05666c989a31a2a34ac563840f0aa2331c4dc816a80cf268c5638894806f00d44d188af03d600dc033859902fa2254165817f04ca0aa44134067814e16640058035134622bc61485090ce215844a3826505521f0c2928935066a234c3768705126e1b044458741089100de0058035134607ac0288c3f006e019c284800b134a13bc4d383e31b4e251c45789a30ce230a42ca88b719b62f0c5a38b27177a30dc5888439198e23a40b98c171b26304c2b086911a2a354c13282a90e9a1b2459d849702ae109c049817b046e2ebc19d803b17f624bc0458a7702b21bb4331869f1a562ba433984370cee1c84549848682b3364c6a98d150a122f0c0058b47164e2ef461b8b1105522cec4d389a507c6251c45789a30ce230a42ca88b70e9a125c213817b06762fec0b98c1719b610e466388e9125e022c53b8c13175e1a442b082650d92055c2778093046e00ec3898da71b26268c66d8d151a5619cc56384371182154454989b9147e0c8422c40678596019c49486ed158e13d2053c1eb115e002c14782f90a2624744874067934e002c4a38561115e07ac4d18c29087219c42ca88b7134a0f8c2778159092e029c384866302ae07fc02482330856024c0018066814f268c0058ac7128e158445781eb185210e43388595116e26941f184ef02b2240c053875f0eaa1aec61889790aa225bc48e887d03fe220c1c68739034a137a053c5090016269427783e3128e22bc4d186711852165445b81eb0ac217ac364849702ae) (ReplayFast.packedGroup 6 0x15845e18baf04d2266c34886e7186e2c44147867100ce0ecc0e8832f09c6099415587c3022a1ee43dd81ab0102158445381ad09fa16c409c8104835b15843dd81a9010226944538a350d0a28443cf866309ee255c4ae896f10e62a143da85f50f1a0adc013865c835727dc1c086851422232427b826f10dd04560e880810016369c4d28cdb163e05cc60b899b0766269c6a980b9022a25bc4b8894f15b6274c2108cc70d9e1b3429883b1125e301c1ba84c917c2230454985271b2627fc1d2802306c6291a0d4c2e70b5621bc5084197851e107a089c6f7022505fe2b088a7032e309c30a411380161bb43778a35051e078417c82650ac2229c0538035076605fc0be8081022a26040898a290f2a065a0bfc28f03c209f2089c99b13022b6c4e9879f05ca1a2207bc5b111b102e6160865f0172231c4bc40e1934614dc26988f081b31e4c509406780ce09941974067934e05fc01a87bd0616269418680d9134611dc17181e708c628541d9828f136e0be415584090222019c1cb40d981b2099419740d9806a269c0bf89a5061a062c42c8509014e266c3de800b022625bc4b8817f02fa269c231845f006a0c2c4eb80e10ce20c340f384e300ee083c4578a1507660a3c5c2832f0762045415589810f3e06a4107800b0a121ef40be89810f3e266c4b7897101c215843e1867100ee22bc1d980d90d0a13dc4ab81ab0d961acc26080f70fb6065c2e640f78a0a03dc25141ab934a266c15f86ad02ae0e7c121842a8353066434284f712ae06a42b0899b0f8619c44a187db0382065c45b82bf0d5a055c3a2839f0126009c0e583bd112506a625187970f2a2974211419993361bb448d86f714521df43568adb0f2a1b3c15741978b5616f441f41938b5626e208ac1810c062b5a070c5610f8622bc3f684510bd607243cb81570b56128441d842281b3266c338800b0f7a01dc107817d115e15841d986ed124a246c07b84a311aa25cc45b828f01b21d140c0898101c21aa206cc2e30f7a266c15286ab062e23743ce80d881ef26943cb8795085225e40fc886101ee2a3408d81150aed05fe147841e82d71ef44d288af0ac2269c186838310820854213849706d225e455085c70c11044e4d3830d006a044c0b5818b134a216400589a70f7a23ac18785e1142228a4563416b851e107a0b3c6e10ff5044e4d3830b061a28543de80350766268c171847702ce118c4eb807703ce0fec4d2828f00460b84204832f072e009c0fe842f0862044c19f4167934e00d44d1847705c628543de83b307f626941e88409076a0e5c155811082b3125c2564127877e269206cc20f0a060d42053c9a702f6029c05980b5134a0e84420838315d9029e4d3817b134a0e84186830b1299019e2ea8c2d15ad017e444851880a31ec45824035806a269c4cd848302f61e8401a899b134a269c1d0830b0aea2a2a024c9a7016602d448040379a2a2d0401b40419a2a1cb43b48a9308de252c22e403781162bf42938673117d00d601a800b128e269c2b088af006e012433880410fc21ee43dd8a29014e017c24280510092010400587b90f7628a425e879e80a32bd41ce81bd10e621a427b89a500ce05f422d80d900a216640b3882d170a2b22028c9a7031a05f445b80510362140202fc035006e012402080a700161ee43dd87e10a1215844d38307128e049c57a896f12e221a44d2849300ce0b0c05d817d031a0f940e48841041e28d402f87850bce073202fc0d900bd049e1f482c31349029e1eb89a4808301243388037115e269c01a83070016251c4d283d709260e8405d806702fa0104242845b014e10e429c81bd08f61cbc16481270fca0d9401a89a7006e012418389a50742124c05d80670082121422d817d014e002c1eb84390ce214e44a381bd0e5e11ec16481270fba240c48288af116e027c35487410e8e05ac4818905071a073c0ac416b90fa17842ef8a290bb61a140ff81cf02462abc4da4127831a14240be8671115e1584005894701b2066409380e705ce05ac384860f02ae13dc4d6805e824f22dc0ff81b10d52049c2a187f914521e5c358839c82d722bc183897903f226ac4c0835b007e2adc0d48338814f26946d3800b115e231c462897910ea25bc4928919014e05ac0ac88b70d6a2e14292416b801622bc4bc887d110621d44b8896f187e14243488b47164e2ef45e182f5175e20bc0ee8b1102e600d41eb81ab198e143c6c986710ac234544d38d5303922ffc0b580f101ce15e429e8c1317a2084c2f28135098905ae2b081c9110622bc4bc89ab090a22dc354803f02d612144a38199032e066c164881706720914232416b83fe12f42a84159934e00d433884850d561d043f440a781ea03bc1794041934e2694033818d0a1205f461f869100162d1c5938bbd17860bd401a830707422ebc41781dd1622124c05d83d7009200dc0b98d5305860fa41f284390aea079c663850f00821bb437887090cc60f24307832f0d222ef45e182f5105e07745888439198e2f4468a85e502ae364c6d3856104ca0aa40ac87c302fe1f7435980a701de14f436f8d2b0a89029e4b8896f03fe255c0c94041934e00d418389a5092602ec16183e50aea019c0c68841041e002c02483d707d210e4284817d006e22bc4a380a7120a240c020832f02fa251c13282a902b209842a3815d0f0a)) (q (ReplayFast.packedGroup 6 0xcec2d989a7006a26940118493084e22ac18385ad07ae268c23e82c30176304c33889431b26369c34083b31aa6331c44f80970bc6277c2ba827504e20b5c176835b013e2d5c59380d712de25c4060899b17d62c3457784ff00fa1b3c2db86a906ee00fc02940c180ee2f1c01d8b5114a203042c182dd0732066c11b89190375035e01189a50002269c24983070b5a029c4cd83d7134619c400583870ffe26b43dd81571452232425e4097998e269c01a89a50046124c45583070b5a0f5c4d180a7133611f416186710016250c61f80d712de25c404b850917862ebc134899b0d221b9c61b8b1116760cec663889f001605cc2d98c13134a0f5c4d186711286364c6d389a7060e1a041d98d530baa177c2f08b270f3e0e6423d82c906b6019c03b8bc700762ddc4f681a50c21025e04b874513d613f40f28204812f30fc2848bc3014e2ebc134899b0d221b9c61b8b1116760cec44f800b02e616cc4d38035134a008c24988ab058611d423f83070b5a0f5c4d1847d182619c46c98da70d020ecc6a98b27012e01dc5e3803b023e27b41478081065e034c0c0833f170604e4123839e81af2694011800b07ae268c053899b08fa035c4cd800b134619c42ef85e114221bb42a040d78ffe1ee43dd8a29142216c43048265065d02e65f582a11371026e1738982810b002c4d1878f1452250c04d8a9b0f460a3c3cf8085109d026e0058a291346177c464868502ae13dc4d6828f06a2275a029c05301a1025e5f5806709fe000c0c940779a562f8417783790a69019e4cd8b0d15de01f436786a9051e0602011c509006a029c4cd80670046269405789a7016a02cc2b980b9012e005c42c402380ce2b5428480a71336019c05780b3016a00d461f869117862ebc13486e70fa62cec5a181dd16220cec01180b9134619c400589431b2605cc60b856113be178c66d89a7134a369c4208d2b012e000416b81d100ee05f404d8cc711fa1ec4285877715361f3444287c712e20c2434e88f30d1d026e284817d016602d44d388411b26268c4cd869117862ebc13486e70fa602bc59d8b4303ba2c4419d8b1f0bc6002c49780d717c22fdc5f982370caa026c04f8b2681af142459d833b125e266c3488bc3175e09a437387d3168607745888b1f1aa60de453b850916760cec497899b0ce2304c3488bc3175e22bc2b08d5301c236d46db89171802111c47a8673139e2304549845d14ce34cc0c184450e262c9c3a285cb022d01de66d8b1f0ac2269c2138467094a0a0c246847f00ee09942b68cc711b21854264892f0b62035c44a8be1030a1a7a06bc5611aa609942b688d90c2a23042d88a93112a035c293409f9336268c3388943115e178c4d3874513d62b7427e81e50f3e115c04f40e1858a07c206bcab31371025e05788af0ac202d42f180b30aea275c0f38215059612941328a4102fe23642d88895012d02e64d3830b13ae079c05c82ca804700d466d8509014e019c0578b3b187e0cec00585610bc6269c23c899b175e02cc05a868d01ae0e9403b8cc7125e1a445e182690dce1f4c5a181dd16222c7c0b98c1705c62b7459386d901822d4404d8379182600ec01f83b3152a09d425886bd08ee277c6a989a51b4e34ac2488023005e19cc4608a9308de049c22e8a671a66101c57489cf050a152c56d84f711a21bdc2e440d7934e0c2c4eb8153017309940b54077915e2eca033c067006a269c0058077134611e408a818d031602e444b83d90696153c4d283d9082e105403886a081731424053899b134e00d4033807713460b8c23c8115074a02e40be8a4b00162584375850902fa229c1d985610b6a1d5c2dc843b14820bdc4bc8af902ca20f205cc9a5170a002c2848c3f006a029c4cd8baf00ee04540be89a7134611e403383a502e62f0c13486910dce30dc5888c1707a21af46958b3b06760ecc45382e30ac210ec23b8a410172035c4b8896f039212446a980e1198e1ec433087cb0f92200407683450836089447140d799b62f0c13486910dce30dc5888b1f0ac229044538d5301ae331c49780570ce612f41e38b27099213d409381751526044c29940e199b62c7c4d389a308ee24bc33984c9024e2a4c4608be1180e074427140b993460f4423c82e30766078437686ef09c628d41b680e10172198208ac9a700ee268c23c806713162692089c8c10d96289404d40d7914e1f0422a40b986ce27fa03bc077006a269c05c818d031621644d2400992ba241400440b980ee0a3c0ef827c80ef01dc00580a713361bc427c88c5167e2e1203bcb85051e029c4cd86710016019c5d780350766269c61f85091676158419d8113032e05f40c68d2b022a1d143a3874101020cbc3808397030209944fb813900ee1eec0d480d680ef1d1459387410e8e336c2848bc304d21a443738c3716222c7c2b08b3b001605cc60b8c13114e02e44c089710d0a214c4ab844909922454322803b0c42095c2d5807681af1eec4538a3514221a143cf866310e621a422486450b9a302427f4077801602e44b887410e8e1d146d389a50a12158445383b3134e354c3e1813110a6125c4608a9301ae01dc03e88410e361af43df852681af2b1c16d88a70302035c4c086850f3e255c22485db071a19145694139933623e436886a8822b00d400589430226065c695850902fa029c61f8b3b0676) (ReplayFast.packedGroup 6 0x228c59c8b470bc6331c61f8b270b2601e4588824f175e2fec497851d0dbe34ac025409b80420a3c61f81b516762b8c5e1837f0042002c5fe858b162201e46d38d930ac234544578d5302f62ebc0c98d2b17f619cc26488c114ee2a4c060809b072906d6012827c8363266c0bb8b4c835f269c25a89a4835b260c2ce411f934a13bc049811e835709941e041a98bfa17fc4e941a184ca0f020afcbdd02bd065e24b851e8303266c23480bd12d5050e27782e90ac904be2968bfd187e2e145888b3b032e263a074c5e305f100d60058bfd050e2cec5d680b10cb630fc588402d831600b418389a509261622016c9a90a9a08544bc818b03b62e141478abd05960994304827d134a062c00581db170a0b2c132802d033600d4040828f02ca003c00982151082276c05f816b0b622dc451a88230dd100b65c289a90316076c0cd88af006a005c10a83e9118a25e401682cb084e099424b86150c1216c43cf8895095900d60c589a90016076c10a8bfd1a2a30fc6a981a119b600d41f488c5134a369c09780e9182614b45c28aed014a2cec5d78d93030222bc4bc8bad04a2331c058858b1122050c58880790ec223a40d7892f122e06b4600808b139e015c53b8afd164e1444339870f1526280c38e8452834b162c03c40e9831626a401a88c5042a2cfc0ed828f0e7d00d60d0818b0016076c6a98c3f17fa2e1459d8181175a331c05881a5090611e45d78d9304a2162c03c8da7006a090448b81ab035d00d600581db0316004c00789a5108204bc6d381a119b626a45c28181198e30fc5fe8b3b175a02c40d28483175e09442c58b1111d201e423c8d93090a066c4578d531a2a085414783ab139e06a45a0892f011600dc57e8a770db614445498a3f0eea096417d872705a224340d589db017e00d44bc81ad00ae2c9c33982fd01d2299a0d7ccdb162223a468a8c131122050c3b0892f011619cc293821d152506b64b8896f05962fac58041ab9352250410a89610d4e1bcc51a879b167d06a65d78bfd03262af20d2c18b0342076c5c2819b00260b2c13289a5131619340b541a18316068418389a50b11068624989a48337266c24187a083332104189419785be290a0c9c25117861a4432b418383f225e42ae4181851e09f40bfc7b111121ba2016c0210766269c0c38081051e269432689070aea23844e0802d006627342b180dd0baa18d4311417383a21d2a0b2c1db0b09057e5b0852c80c32ff45d680b115c6162c5e1899b175e1a445a1834c8063266c14d803d09061e8403080310341054e040829f09ba086a079c0f101e6080a08fc3bd100d026e4d18d93122e026a08bc00b133d044e5818112822b263c5358b4082271a045f040ed8d0207ea071cbc3077503862aa8ac310c1027e2f2809e80b301641a5409f925e230457e8a931a66027a060ccdb198e24bc5fd808591822a4c6d380c1147e36d4547808481af269c21386d7061a15ca04fca67013d03066d389a511822a4c51f877504f60bec58582ad05a236dc48b890d088e0dc2025cbcb0095029e4d383f10afd012e5528a930646012c146815e813f0c8c4fc83210109026e3b88a3f010b09ec042409784920cac17d4085855a2c2c17d404b91822a4c51f804b0eea34cc13d8afd05e22fc45fa8b0b15de0ab203ec88f058d019e2b085ea80a701ac029826d0d2e25e2029c96116be01ac1368757080615f41e685a512f100d64d188c50e5d008e4d38475091a1af2005c035134e002c0118307134a124c59880bb10b2269201dc1030202038c0a484e504d5002e5c2800b004626941eb89a3014e00ec375894300a60fa44b0839c80a71d5c00583d71346266c37886eb0ce2269c249830708fa16b42da84f912c222ac3028881118a25e4227403b970a269c01189a509260c1c05d805307ca15d41f480a713360f5c4d186710016250c01d88fd049a0fac3d1849d13122e343bf87c50f9e28a44a7839d053a1d040e7841f02fa166c09c854b08920e3c0ff863910a100ee00580a71336269c01189a509260c1c05d805307ca15d41f483d7134619c44a1803b0baa019c46688f911f605f44eb820f115627ac1978265150a17ec31985f70c6221ec22481990739019e053899b00761d1400589a70046269424983070176014c1f2857507d20f5c4d18671006a0ecc23d844d05922a1c22d828f083d00ee61f85091786029c5d7826913361a443738c3716222cec19d8cc7113e002c0b985b3134e008c4d28493060e02ec02983e50aea304c1eb89a30ce2250c6c98da70d0200d41d98d53164e019c24288cd11f223ec4de818d03ce22ac01d80771b6a36dc48b85c10826104447a8561051e0cbc1cb83b104ca0aac4f486dd100e1882033cb27187e14245e180a7175e09a44cd86910dce30dc5888b3b0676331c44f800b02e616cc4d38023134a124c18380bb00a60f942ba83e918260f5c4d186711b26369c34080350766354c5c6847b05920d6c147841f02fa116c03389bd00ee08dc2eb403b978e00ec5a98b5116ee27b411b8641089203d43c981bb087e1bf2029cb850016269c01a89a50046124c21383070b5a0f5c4d180a7133611f416180bb0ce2250c02984f107d61ec419b859b010a15d428682ed0f461f345ab879f01361a72029c00b02e630fc2848bc3014e2ebc134899b0d221b9c61b8b111676)))) (q (q (ReplayFast.packedGroup 6 0x30fc0b0c99b0d222ebc1348a0b17860d54349882e82b3037431a80d282730a3c1ff840105b2238459681f6824b134426787ab02c21eda07dc5b507122a22054c9a70d22049407d830d002200344cd80a9134904964cd817b0042120c3d080b70ae903ee348899b02f602dc4a640f392821daa078c8af12f221d2066c28f054e03a443a40cb93520d7428b893d0891030e4b080c2819302cc02540c388c2180205ec17d04f9005e44680c301e6008405b899b0002005c44680c3004202dc4cd8011000200542b98117017a2234079899b0be217fc2fc856f019605f444a85e90191032e4cd884707260af45b340bd817a22344cd817d112a17a42ec858f0ade22ac1c48b190bee060205ec0bd010606a42fe86cb1412032c06680bf089a11f44d240cd89a2085c147899e802f26a44a0876b116e033400b817d153202f200bc017002200540cc89a4819b266c0d4858f1129032e0ef899e817b03cc4cd856f108e0e4c05e8b66819322ac58c40c3804203c44d480b703ae266c2a4800301de039c075888d000222dc4cf8b85051e175445585550b0e0aec2d18627163207bc3aa81a1112a033406480c3019606a44e9856f0e92213442482db146e0acc09c84890476270a078c0ef01ce03ac4468021016e266c000899f051e2e140e885d511560a2c2c388b70b462c64132889505f206a406680cb0ae20c0c19c40d788da092a05bc0b7133e005c00a8b4c816f004400a8841134902b61ed89488157003400a8b488113178c13e405f8bc609f2025c02100672e14014c0290f76080405b80ab015a03c42b088af0042002c0ef89a5032213bc0d787b516762eb45fe80b10e1a2b8c2c58c13112214b45b080891786269c0258cdb1aa6017c132875501361d7c61f8267031605f44eb876113362ebc071885906da14840278b1f0d22280c68a8cc713ce2c9c1ef8b0300de08d45b9808b1b261444396887d12de29dc549888317fe287c0198c0b055a025c6dc8da71219017e03487bb09de15841f181df115e054430f805f070628540c5819b01ae1a640ac405f8742008c4cd8a2b0d3212b44c08497032e241438c8897009e0ba43d3849b09a221f40d8812504e206f2019c67314cd00a60d780f10ac2269c4d283e30042077c457802902ee266c0198b1306de275c04d861f0b6207e4520816b032d00ce01080f1134e012c4d2802902ee266c0d7856107c6077c4578033031602944ed809b017e187c0b58b710b621502019cb3b175a00840058bfd01621c340788ae30b16064460988910a5a2d8404489a7009626940bb80e3164634545fd8cdb163e06bc02f8cc7125e022c4cd8691175e158445781df09de1ed45e183e31aa60e0c0dd888f111a2c9c019818d13ae013c17483df1196364c2f78a7700de14445498c3f01f606da019c3e3004601a42778561051e077c457809b0a3e065c30f849108a216dc0ab822f047e21dc0da8575006607da0ddc9a7035e00a445783830ac200840ef887d146a06fc59d8bad0042002c5fe80b10e1a03c4571858b0322304c448852d16c202244d3804b134a00a40bb80e3164634545fd8cdb163e06bc02f8cc7125e022c61f8a0300de14446a98a93064622bc43e8a3513362f0c1f1817d13ae013c17485b10c1206ec27f41bf813616c430f41bd8b8a0afa019c033133106d627783e3009e0ba424d83bd04122ad20bbc3e302ee2d32014c9a7134a0f8c10a81bf042a269c4d283e3169a03c434b804b042a22bc010800b03be26940c884ef035e2cec5d68bfd01621c34571858b182622442968b6101122f0c4d383e3051e336c6a980e316462c7c0da81ab016a15d461f8859009e280c68a83df09362c0c12b806f070605fc6c9808b0a220ba46638a77152607044a082650cce1a5c46385b70b8a272c2b28aa3041200e449487f500ae00a40de85f2838306ec27f41b58cce03c434b804b118e08542b088af0042077c4d2819109de06bc3da89a702a2188c0e086230c3e05443338697118e085427783e303be06344eb8859009e1e9c1ef849b12820e0c26382e9004606d4317888d0bf217d42fb84e10c5106d60da85c504e206c20e0c3e30706262c5b8819708f214e402a8ac302b906fe5a6899a837b0cf4164856883771584457800b03be13bc3da88cb128230fc3af8baf0d222ff40dd8b2714da22342fc85f50bee25bc41683730d0e274a0ddc52d1826354c16781b79a2a34ac33984370e42369c24341b588a21b2438a8055116d06c614782f909c60aac04a887713f506be59d8bad0042002c5fe80b10e1a03c4571858b0322304c448852d16c202244d284ef1786269c1f1828f03be012c66d8d530bc617542f085df01d2164c13e84e30b1a30fc59382ab13362ebc071818b031a275c58f869116ba2164000804f1606095c68a81f90f4e0f7c24d808b00de364c50d84c714ee14446d38cc7070629cc549802315d22cd43968ae10c3a0d84148419180420a3c0ef804b134e1d5c2d7806b0bc617842c9827d1336275c378887081e300840ef89a70965026e13282ca80f3178c0d1404b8096269c4d28c248097269c4d283e30362269c0ef89a504b606bc04d8da7134e00840ef89a509de0f8c25d84d1035e2cec5718bc3009600940d5404b81e2039c29e852f0d222cec1bf800b17fa162c2b08d15115e336c6a9819102a2) (q (ReplayFast.packedGroup 6 0x50c0fe8331008a011c1f040338d9200840ab828f023e22044b6862108d6199c2f1886b13d225e406d87811339005e02f820707ae124c00387bd03be0f8c59880bb1172008c23f8033000e1ef424983e30b5a0144103803f111a00ec1828017062203cc1638087060500ee00387bd092602ec1f185ad16620144103803f08fa29e40324033932e0a3c00580af01fa00ec4cb80af051e077c01982f880771c6403a80db0202040c272806700c602bc26184ab00761742031c06309362cbc53e80ff06960514175814701420ea41d383e305860d5c27582b104d5019e196865280cb077c1548859085a03cc5bc405f80a2081c1eb83e3007e11f424980070f7a077c02f83590926001c3de88b9064a0ca41938311004202ec53c83e30e32077c147800b00ea018c06e82f9056220ca02fc33300321bc459885ad017622e41928329064e0c4438c8a79041e01cc4d784ab06960b5407988b7072609e439e80bf03a9014600388ab0fbe0d9201fc493000e1ef45b189a280670ac41838069015e0a3c0ef83e3009e0fb43d382c300460cb4198814901a9001e455805100160a3c0ef83e30e56019c3ff89ab123a3094487805f006611e4265803f0052099427781d3174a056c0be89d704e2001c03a802707a900fe1f1830b009e01c45b1841d093500ce028806713462e142a6856103be00cc0be8895013603da019c9a300ce1ffc612805111562474277890f124e244c4b789ab051e077c1f1800704ca1d540d5802901660c2c02780330fd226b41f682ed02ae0b245ab855f0359001e0288b850a9a15843ff891d1252249c395828f03be236454285b1007e01bc003403f85e603d4331818511ae060c24b806502ae171401f811f04e22012037c1571501019e028828f03be02240be80e900be178c0d580790e562c9c695806907c60024033806f09ee24744ab81770502283c02782ab111e0afc3a689d7078a055c24b8c2e80df22ac4878051051e077c044818b02fa03a402f85e3035601e4395806907c611e4131891101b2125c1d288d70706055c03a84ef055630bc06d406783be01e40058bfd0bc6164c0b5831f016230fc50581b90152162c5d78bc3105e2f740a085b3051e02240c6818b0ce6354c4d18d930a9a25e46d38a1b0de22e142968859198e304c4f78b3b1a2a17943098135118229dc6998a9314ce28fc48682910eea0b4418d80970e4236e460082ce80a31cac4cb4049851e077c02f8049017a09942b08185068209f40c6805113ae00cc02789a307be13dc1794051987e002c5fe8b3b175a02c4571858b1622017c0ef80490b262ebc0c98d1517f606e42d9828f017a09941a08561030a14f436f8a9102ae336c5e18b4300d2354c054820f011a268c6c9894114ee019c3788a1b069e27bc663805100fe0aac03784c30a2229cc5498ae9036d014614781df00be012405e8265041e02344d1894100ce039403a8561030a164c5d78d1500162ff461f8063139e0eac02840678ac222bc51a80670fda01ec078814f104e069c415408d80ea083c14781df00be012405e82650ac206142c98baf1a2a002c5fe8c3f0996018c4e783ab1482014659d8bad01622b8c2c58b1103262fec0dc85b3068215840c2853d0dbe22bc66d8bc31686354c0548d2b05e603ec460891d182627bc2968a9300ae014427a806f06462c9c663808d1a66187418c408d99b62f0c59d80a90b72304c6d3852d15c20a42024c05f04ca077c13880b5016615cc0248271060e14a44d24049806615844d1806508a2055c095804880cb125c213405f83be266c2c9817b04be02cc0cd8b4c80530be4165818b0ae9007e45589970baa29ea003c5551156023400381d1000616dc2da8807045a0ef413282a7134a00841f18093092e124c019800d0026005405980ab04ba05f41a0899a800f07444848555000603bc07380eb0a5a22ac4d28021051e007c55e8b85167602642db85b50b62201c116823d077a099438d8029187e00840058bfd178609cc16f858b162206e42da8c1311221d842d985b7045a09941478da7134a03ac0778a2517ea19cc2f185d500be164c5938d5302fa266c5d78a39000e0d041448be10116125c695809311820f44085402981ae2184096863d005202d405988410126125c249866101c22904086810902da07e2014c129024625bc010800b134a03ac13e859302fa266c4e980e115021c5c24b874f0126023c04883c307a2118c22d82cd1436194200fc9a50006267c14781d11156250428b848f06ba007c4638b8512f20194014896d01662f12046c0290132265c2ea862f084a18ac312808d0eae08b2085ca930c3502665c2828f03a222ac01480b300ea0be4132846b0c42190406d4065934a22ac2d88807106e07e41de8093092e124c032402980522e140104029915600a42f185d5133e265c0e8828f02e60be40448593032209942aa817d1336000454c810b021e18845618a8112f2125c0b48bed0d5100a64cf81d1115625b4132867f0006039c07589a500420a3c0d082f9077a08fc11c80b51082024c24b84910926123445a80290aaa291c01684d90f7a02542ba879705a603e404c845705050686455889b12d9007e1f483e30a2d006e00f801b13460b641d1419982e20afa0cbc8470bd906464cf828f09e50606219811113f505de27b8ba682d7) (ReplayFast.packedGroup 6 0x1ac0b78c130cb614b40518ae311222d8444f8097133e30fc02480e314062f1c0e280fb15260c8c08b8043134e003c01a8021022e267c66d84cb0132017c0344043934a010c6c98d1500fd01264d3899f006a075c66d83070042029c29d83ef022500d60518021133e003c01a899b000e269c0738bc3011a2cec5d88b4317fa2eb4058870d198e2b8c2c587530ce634ac02580a917ba0504287889f017e01244d3800f0766204c02c40499a2a01740644035806a012468a89a7004226941f1804c806b1a440038bfd011a2cec5d680b115c6162c5e18005134e2c440308091187a05ec0ca806b0069012603780491b2501be0258673001e331c0038bfd011a2cec5d680b10e1a2b8c2c587530a1e04046a985e502062a4c1918d2b021a369c039868100f501264d2806e800b354c0078cc70096269c046899f0bc617544cb81df0b26001c59d81a300c2012426780791526132c3398bfd175a02c43868c3f093e143c68a8101064626942f28d9317862ebc0548b271a5604346d3807f000a2f1c04f851c8093267c0ef89a7022e012427789a48147269c4cf818703be008416582a6812f143c44f80f2811b2e1401040799a2a179408140639a560bba02ec00f0d0219cc6a9804b198e24bc57e85e509162a4c695800f0d02012c6638d531b4e01ea025c9a700ba012a00cc561134a36d46db88f5122e20242c389510e36204400c405d800e2ff42f185d5133e30fc4cb81df00f220740b04059934e2072025c04b00d62e14010404b987e269c0038bfd01da267c02581d7170a12cc303404b964a2ef40468aba804b02e45f58418801f003c012804b060e269a025c99f001e0e844d24025804203244d3400f933e0094010800f031a269a007c99f0022003c0ef8906804b00844d389a507c604340128889133e0a3c003899b11fa077c06084ef00de01242688125032e1eac45b805900c602f45c081a90096083c05184cd12f6158408687870d921b0c4fe887903b207b402e404b933e2694277828f018204340258191135a055c2b086c880b3018c0d54025933e0a3c04b899f03be269401280ab00b209f2034c307000e01a408684cb07b2056c06a833300760ff410c411787c62692075c08114320dac5fb8bf101d503de0c480f68227267c0bd8906819304344cf80c91039043e5fe8355125e028424080f480e3302c547811d00e104364d289a300dd042e5fe8be104aa0712047c08f133504264cf81d1137e269a026c0250099040e339821c8203179436f40f39a5603ca07fc14b0276187a07ec6730dbd03ee69588c080f724bc57e8d3314ce11bc4fc807b0eea0a341bd807081c32a4c23780e081ef34cc29140f597c20bba079c1fb0ce503be6ca825701e608c407740f384ae0bba077ca77152603866ca89a3134a369c25780e081db304c5e940eb877a054c14c40e793360a6c0998a0c81cb266c0bd813e81b329dc06c40e18ee2038206cc77101b103861c8807081b30e6c038408d83a21032009c013132d01c6046807104b10016002831481af002c09c40298052267a026c99f000a013206ac473134d030e0b9899e815b02b44d340c183a226fa05fc0ed03e502ee545899e815f002c0b240ab800a12da050c11304ad027e60080208133002c5d240978016216a049c30b132902465fe815e811f2ebc0c9408d811a0bea005c00b0041023639380051615021e06189a8810b25844d4407f800a021203dc005013d01ce00280c080e3001413d406f800a096a033c78f135101961e789a8808700140214025800a0092031c0050049017e00284ec80bb00144ba4055943626a2028caf31351013e23089a88093001425d4047918a26a2022c8c7135100ce4b889a8803f25bc4d44005800a269a009c28f00ea02cc069400d9a5619cc57d4005934a0012003c117004100164cf83e303be001c3de80050f622d2c443899b00420a3c00f8497092200cc2b0803f09de004c022815709de0f8c011888700420034010806903be2a54473803b031a0d2c0248232801b268c025800d0166216402483c0808b114413281ab005202cc027804b0cf9004e00980a50096268a01fc5610eae16bc2288679146900ee46f802e806700845c2401f800a0f8c00387bd110e00841478b4b13361eec0ef851f01761af45b1818d090a268c4a0804b002a083c51a879f0cce01542df88590fd6266c3de8b631346012c1078a350cce008405985ad14c2077c2b081ab002e235c0ae81570006047c4404005800e1ef4002805d1335005e469886b02a1001600387bd07c6221c1eb83e3007e11f44a081df00a2007c010828f000a099401482ed06222d5c16489830b3a1a74490866f05e5001602883d707c600fc23e801f00420a3c00387bd0926005c05d85ad166222ac4a080050fc61f840c2400583fe0e243c2886510b200143b581970072223c43580d1023600ca002c021051e002c4a081df03fe00143c283bd043e270c35c80550ba6248421f40338ac2218200fc0070f7a124c1f1803f08fa005c2d688ab040e25040ef80eb01de000c36785550066000c00387bd07c622e445581df04ca1d5c2778567003e077c3ab826509de159c00183d707c600fc23e8941000e1ef44938021051e00a402782e90622050c0fe83bd059201145b5401f803e170c14780e900521fd402782e90622))) (q (q (ReplayFast.packedGroup 6 0x267c0058bfd16762eb40588017134a1254571858b0926069466d8bc31b4e29840028d151346364c0518c13025e15840198265155900ce68a80fd0012040c08040078042015c00b89a50926336c3d88cc7187e267c0058bfd170a2cec5d680b1092a2b8c2c58b1111d206942488da70f7600140e8828f019e0854003803304ca1d5c3aa875f05f203b42ba892f1aa60b1c445888300362ffc0308d93006e202c024805c8067269400b803302e205e418e40338042005c4d28495000e2e1430485b7019e015c2b084910f621ee43dd84970f7a267c0e8804f134619a406a8091112a00fc228802f02c605d427b803280c300843d887bd133e002c0e8828f0cd2024c04880c5005e1a0a00dc0211346365400d8099095e1ecc01b40078042033c00b89a50926336c3d88cc7187e267c0058bfd170a2cec5d680b1092a2b8c2c58b1111d215840d28da70f721eec5308005092e074414780e91aa60994003804f1346365406a84af112a00fc3a6818501da04f44e780c080af008400b89a50922288c24684950f721eec5308b85000a125c4cf800b03a20a3c447807d07720ebc2ef80e912f229fc13282a3067e13a4003804f134619a444e868309aa0fd420480830f21001e2b0817101e900160108017133e002c2968bfd03a20a3c61f89a7170a01b40028b3b182609945d6873305f202c413f8b110602001c4d3801709262692003ccdb182e1ec41d98cc7000e204c5d7825101da24bc4d284950042369c5e18c3f133e002c2968bfd170a2cec5d680b104fe2c4466388e91aa602040e8828f1026266c5d780e31686280c695810b00c6022c54980e10646018407b8ae917ee2fc452a863f0155001e010802d010d00160368c130042267c0058bfd170a2cec5d680b117b614b413f8c3f16220c0400b849703a20a3c05487b10f761ee4663850f000a178c2ef85d501d225e4061853f1aa606cc073899b175e023c2b0845117ce227c4d28171092634ac077804e800b00844cf8005005a021a002c021170a005c3d887b914c2015c54285610766267c147800b03a2135c0408497134a1254249848d0922336c0348021198e30fc4cf800b0a5a2ff45c28b3b15c622443b0892f175a02c413f8b1111d22f0c542856117b60c0428783b30152204c6a9887b13362ebc07181c708a22d0c5568007021615ec44a8a93011605d40b887c3039201bc00280ca80d30be41cb83ad054621dc2c0806880db00844cf87bd00e61ec43dd87b9014601dc02383b31346134401980990cd20fa4503406989ba036202bc021170a2a142fd82c6802f00844cf800b0a5a2ff461f8a610f621eec3dc8cc702de2e1459d8bad016203cc4d18d930146304c32d8b110a1e26946d380ff17862b8c076889f002e01b4034802100da1ec400b83b3133e002c0408c3f17fa269c5c28b3b175a02c43dd87b901e6268c051865b1622331c07f8ae301da227c2b08bc3134a05bc287802d1826364c530852d03a20a3c2f180b5016615d440988d90c46354c43d884105ae266c5d780e30b6e17ec02b8b4314060ddc2f98bc7047a042c072406980d2038c5018d53003101a601083b3133e02045c2828f01f50066010899f03a20a3c17c80e7178e071400c8baf0a7e175425f4019804201ec53b8b851676267c005852d17fa02a461f8d2b00c601a4549809f00c203dc1678b270baa0062036c0210f62005c1d98c3f133e002c5fe89a7170a2cec5d680b10f761ee407989a30146196c5888cc701fe2b8c076889f1786369c0b7850f005a304c6c98a610a5a074414782650ebe0be4409899b175e038c6958b4314062f1c085822100c6040202bc271084d005e01087b1198e05bc61f899f00162ff45c28b3b175a02c43dd87b901e6268c051865b1622143c68a80ff15c603b444f811501fa00d42b08da71826364c530807900120404132801700420bfc5c28b3b133e002c61f8d5300ae2a4c593806100ca0034036871a820300845c2899f03a20a3c0748d5310f62a4c445888300ca2f0452f818f004903fe01089a7133e0a3c56740fb807a14fc0ac85d5150903d635f80ff020e05e42bd40f3934e1ef433486bd07a22692075c9a708f222a2051c0730145039e010828f0016074426b82ab054603ac26e8a7281bb00844cf81d1051e037417c82ab0db903966958da70442018c5498b0d00c9016e4d3849300b60f9435e40d9876e0082046c0210772023206ac021051e0392064cd2b1a2a01e430980e0818324bc01b406d80da04d2055cd9300c9029e010828f03b6062c13e40a3808e0162043c0871345025e69580f301ea0362048c021011b136c14b402b804208fc00e8119005612a436e4087826e0f744b1408580422e1203fc40505120454245407b97c2022a016c005005901de002808680e70014042406f800a049a020c005008101a60028076806f001401b4067800a15344d44009800a00244d44053800a014c4d44065800a149a030c00508a5017e00282c480bb00140aa4059800a0d7202ac00500cd01460028064809f00145bf404d800a0152025c00500a101260028b8a808f00140274045800a011a021c005008900d60028a9c80670014351401f800a00ca007c005003d001e4748d2b021e018a002c0050ce634ac0038bfd011a2cec5d680b10096269c0078cc7021a354c01a8a6b0042) (ReplayFast.packedGroup 6 0x3840258479074a04c2004ccc708f2008c497808d074a00ec00d874d0d0600d404188a3026222dc4348372800f008400089a7133e0c2c0038575014a2692003c021133e0a3c0e889a7061600a415582a30f7a002c5a3800108f202342b088af04fa064422f80750d06036c4d2801706be04440154003804200044cf828f0212002c2b088af134e074404080af14de11dc341899b00061ef4171838306160ecc05980290556005c113801906be00e45138ad6800700844cf800b03a200042ac80990ac222bc4d382e308f20e9400180210766269c000847905c6267c0e8828f0016020434184770f6200bc28382ab05f202cc07584911349000e001800710020ccc3f84007868a07f43ad8021133e0a3c04081d10002158445789a70f821ba400b82f8800700841d989a708f20b8c4cf81d1051e002c04086830ab202640908a490685000600087bd133e26941d0899b004200043d88cc7187e267c0058bfd051e00140848bc304e6021459d82df0b162c44439806b01da227c60981b90a1e354c3de8d93134622bc29689a507422ebc0718b4314062f1c085808b00c629dc54980031b4e017a001c99f000a0214007801f03a236d46db8beb004a02e450b84ff04ca000c5c34001804230fc4cf800b17fa0a3c0028109178609cc0428b3b05be162c58881b90012023c2d98baf168602a400989ef05120004663899b18262f1c085808b1b26018c17f800d03a20be413289a3115e003c00f80271b4e00945eb805e8003008400689a70002064410780091336001c4d1856100aa0db40264001804200544d3899f001a00044d289a3005a00244cd8007070600c4663803312f20132019c021133623f44cf805103a20a3c17c8265010a158445789910c2a2ab44d5815906da24c419b866713ba016c2cd83f280630084004899b1b4e267c0058005010a0a3c08481d1001a0be41328c3f17fa2f0c1398b3b05be162c588808f175e2d0c054801313de0a2460981b90b66364c4d188af001e007c5e380270216022c031802505fe017c6a98a92804f008461f899f00162ff41478109178609cc0428b3b05be162c58881b90012023c2d98baf168602a400989ef0512266c6098bc70216022c6c9806305fe369c4d28d2b134614b42ea8d53164e2a4c0388065013e0b3c07b400d804230fc4cf800b17fa0a3c0848bc304e6021459d82df0b162c44004808f175e2d0c054801313de0a240dc85b31b26354c0068021133e269c4d1802d0aea1ba444780b3016a178c004899b000e0a3c08480850ac222bc04089a51082009c3aa86cd0392264424b85fb0c8606745f685a701a1009e0108009133e00144d180131b4e002c042828f021230fc5fe8bc31676023c5d78b43015227bc6c9800f003e00c40fa8a5f1016009a018c0210012267c00289a30026369c6958d530bc6002c5fe8c3f010a2cec147810917862ebc5a180a913de023c6c988af001e007c0cf8031004230fc4cf800b17fa0a3c0848bc304e6021459d82df0b162c4414481b90b66364c4d18bf117ea29ac57780a1017e00ca006cd1502fe045466380fd178e04d453b807f152600340384033949e0192018c031004e09940124031804200244cf80051346004c6d385e300162ff461f808516760a3c0848bc3175e2d0c05489ef011e364c457800f003e07440138db51b6e2fac05c8a1709fe000c1de8352804f008461f899f00162ff41478109178609cc0428b3b05be162c5888289037216cc6a98097178e331c0bf40138042267c1478109010a0024029899a801300844d1899f03a2269c2c9802d016e15d2003c021133e0a3c0e88085134e05f404d8089134609f42b08aad005a15d40008895016e266a002c9a7004200144cf828f160a0a04447888d000e0084002899f03a222ac0664007801222ac0034009933605ec01e8013006224cc2f187fe800f00840038b85000a2c14663816f187e267c0058bfd16762eb40588ae30b162c4428782811aa60744147803310ea278417c85e104ca014c339800901da0324027804900ba019c5078107033203c200cc021134a0aac132828f08f20f4400c86bd070601d401380168033008423c8091134a0f4414784970ff611443cb8157029a060407c4007934e00844538033003200143d7899f001602040e8828f0ac20be415580070d0611dc00b82e306be1772003c019000d00ce00285e310e900660108005114e1ebc4cf808103a20a3c32580190042001445387af0102008406f80cf0526267c32588a703a20a3c2ef85610b6204145e24019934e0be42b086af004e034c00b89a300aa00644cd83eb03f2013200cc03d0041005e01089a503a20a3c00580990d0615dc1e88223044e059c21540078042331c0b78c3f000e267c0058bfd170a2cec5d680b10cb62c440e880051156033457180ed113e16cc5e18d931346304c14780a91aa61ffc51d85e301d214fc1328baf17ce26946d38018800f001400385e30ffd001e010899f00160744147800713460be41148b8500e6182c02c8043008a25e4023855b04a5001e010899f001602040e8828f0d0608a4010899f051e00140e882f90bc61ffa002c9a700422e1400b899f03a20a3c3dd87b9134a124402b800703f225e400280a50066099417c80610ae900ce2b08aac800b00843dc8b85000e25e43dd81f9187e)) (q (ReplayFast.packedGroup 4 0x3405e81910e9a01d43698683047e0d7c00187b1134a005c253801d0072025406e40038042267c0058bfd187e00140428b3b051e04245e189a7001a02ec5d78b430152074400480290002064403a8683045227bc23c808d05560d7c00782a3003e158400383a501aa02f40e48c070e9a1b4c047827d031a029c001827305be162c58881b9198e143c44f803b0896129c3288bc71b4a035c6a98d95006d00360108009000e00044cf80b501661262004c021000e000c68a899f000202641478109001602142b088af187e2ff45e1827316760b7c2c58b110372269c0e880a9002a0044056899b175e023c5a185b3001205fc6a98cc708f20b64075808d0bca0e9432880c7069203f404e868319b608ec01d892f0f6616ec2488afd0fe23694020803f1885002600089a507ae00844cf800b000a021459d828f02122ff461f8007000202b40478bc304e60b7c2c58b1119b62c7c6d389a5134e074417c82ab04ca266c05e81b90b660f6c0018561115e354c00480211aa6000c61f899f00162ff41478109178609cc0428b3b05be162c58881b9000e0004056808f0b6634545fd80fd19b6269c0e882f904ca02f42b088af0f6222240068021133e0a3c0848007000202b44cd800b010a2cec5e18baf16862ff40548c3f00a627ba006cb0300fe) (ReplayFast.packedGroup 1 0x21133e0a3c0e889a7001200a415582a3000e00040058561115e035423c808d074a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008a480000400800080000000040000000440200000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008a480000400800080000000040000000440200000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008a480000400800080000000040000000440200000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 77, 86, 90, 122, 159, 175, 186, 207, 210, 213, 215, 219, 230, 234] 0x44008a480000400800080000000040000000440200000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
