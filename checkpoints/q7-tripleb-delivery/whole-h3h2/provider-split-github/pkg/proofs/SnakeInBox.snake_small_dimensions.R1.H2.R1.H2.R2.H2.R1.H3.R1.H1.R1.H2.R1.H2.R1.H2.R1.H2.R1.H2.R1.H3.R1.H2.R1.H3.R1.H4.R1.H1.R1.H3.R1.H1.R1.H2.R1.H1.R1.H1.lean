import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b324a)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1de39c718a7)) (.fork (leaf 0x1b22644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x5602c)) (.fork (leaf 0x1622b454831) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a625c49883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc728e3)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x129822)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x122814)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xde19c17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x103e00260)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19e27c4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1662ac51883) (leaf 0x148689510))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe2dbe24e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4d893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc7d8830e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x18620c21803)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xfedf625e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d2394628a5)) (.fork (leaf 0x16e2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb7d68236)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023f47d8f5)) (.fork (leaf 0x10d1ab) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x12b8a6)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124818)) (leaf 0x1da344668cb))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2dc53837) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x109e0c416)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44888d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1da394568a5)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdfdb836e)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xc4581300)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2d459893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf025c)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11a804)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x12a8a4)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x123816)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x106e06262)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 13 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ba36c668cb)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe5dc4250)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xcbd9031e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1308b0)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbcd722e2)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0xf3de0258)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12589a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x10c147) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19226444809) (leaf 0x10ce12422)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x19a2744688b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdedb624c)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xc2d7e23c)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x6a054)) (.fork (leaf 0x1622b448831) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12e8ac)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744a893) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1622a452889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xea5cd252)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd1d9c244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x105603262)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3946a8c5)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0xe3dc037e)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x19222424809)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb9d6c236)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023fc778df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xf1ddc256)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63d479873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd8daa248)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10ae0e41a)) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ba3546689d)) (.fork (leaf 0x13e2444788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1722dc5a8b3)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15629451883) (leaf 0x144858))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1762744d88b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc658523e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xfcdf23e2)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb5d64234)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762b45588b) (leaf 0x148860))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xee5d5254)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4778d1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd55a3246)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x108e0a264)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x12e25449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1be36c6b8d3)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe6dc638a)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744d88d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xcdd94242)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260)) (leaf 0x1be35c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c638a7)) (.fork (leaf 0x1722644b889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d88a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f899) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b124a)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x15623445883) (leaf 0x10de14426)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613425843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822e45b899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844f821) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12681c)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b22844c889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11e80c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x5a034)) (.fork (leaf 0x1822c456831) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf95eb25a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb0d5a2b2)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xe95cb252)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xd0d9a244)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x131832)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1ba354668c5)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe35bf24e)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17627c4d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1322240c809)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xff5f725e)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb8d6a236)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1131ab) (leaf 0x149862))) (.fork (.fork (leaf 0xee1d439833) (leaf 0xf0dda256)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd7da8248)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x16e29c4b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10a60d418)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x19a2744680d) (leaf 0x13583a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f22e45a899) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1101a1) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xe05b9370)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1762744d893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x11f80e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2d459833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfc5f13e0)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e639c71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb4d62234)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xed5d3254)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd45a1246)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x132834)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(prev h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe65c5388)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c54869)) (.fork (leaf 0x17a2744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x1025fd260)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13225c4a889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbdd742e6)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xf4de2258)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10d613424)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15a2744888d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2744d88b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc357f2fc)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x79072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfb5ef25c)) (leaf 0x10d1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11de34270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x20230440841)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x105e04406)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ee39c6b8c7)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x128820)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62dc59833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1005f93f0)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbbd702de)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15a2ac4682d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c828)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd9dac248)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x104147) (leaf 0x2023f44087d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19224444809) (leaf 0x10c611266)) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0x19e27c4888f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c629451883) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x12789e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc758723e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x10e195) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x110a1f)) (.fork (leaf 0x3543a85d0ae1582ac4502a) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xeedd63aa)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e26c4b88f) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd5da4346)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ee2dc59897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10960b414)) (leaf 0x1ba36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 85 [86, 87, 93, 69, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16625449883) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc6d8d3)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xced96242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2e45a895) (leaf 0x150870))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1035ff260)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c53867)) (.fork (leaf 0x1422644a889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbfd782ee)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4e01c)) (.fork (leaf 0x1822c4568a9) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0xf75e725a)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdcdb224a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e))) (.fork (.fork (leaf 0x15626c45883) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15a2444688b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc157b2f4)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5702e)) (.fork (leaf 0x1822c456891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xf8dea25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee3cc738e3)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1298a2)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x122894)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x10a13f) (leaf 0x1622b41882d)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1f61ec3986b) (leaf 0x103e003fe)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c62ac51883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc8589310)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12222408809)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb8569236)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x10f1ab) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xf05d9256)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x124898)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x20238440861)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x154878))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10a60d264)) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1722d454839) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe05b924c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2744d81b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc4d82302)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfbdf03de)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11f637270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb4561234)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xecdd2254)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4d897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x123896)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc53837) (leaf 0x152874))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x107607262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 13 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1be36c678cb)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe65c5250)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1422744d895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x121812)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459895) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x101dfc260)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de3a473867)) (.fork (leaf 0x16e27c4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xbd5732e4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f470881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10d613266)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2b44688b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744c821) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdf5b724c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce38c63867)) (.fork (leaf 0x13e2744d893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xc357f23c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x7506a)) (.fork (leaf 0x1e22c456831) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfadee25c)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb255d2b8)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x10c16d) (leaf 0xeadce252)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd1d9c336)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x105e04262)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 5 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1de39c678c7)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe45c124e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x17627c4d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0xffdf83ee)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16e27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xba56d236)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b4558a5) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xf25dd256)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd95ab248)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e440879)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a))) (.fork (.fork (leaf 0x15224444809) (leaf 0x133836)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1ba3546685d)) (.fork (leaf 0x19e2444788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12781e)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc6d8623e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11620c05803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12f82e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ea394718c5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb6565234)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xee5d53a8)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd5da4246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x10960b264)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023846f8a1)) (.fork (leaf 0x13625449883) (leaf 0x13783e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe75c738c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xce595242)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1422741081d)) (.fork (leaf 0x1722d452895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c63867)) (.fork (leaf 0x1b22644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbf57723a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x87)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f899) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdc5b1360)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746d89d)) (.fork (leaf 0x15a2744688b) (leaf 0x110619430))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12689c)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b22e44c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11e88c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x5d03a)) (.fork (leaf 0x1e22c456891) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12e82c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce394718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb155b2b4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd159b244)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x151872))) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1318b2)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6789f)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1da394668c5)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe3dc024e)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x15222414809)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ee1dc39857) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb956b236)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622b45582d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd85a9248)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x10ae0e264)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 123] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44680d) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x17a2ec568ab)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14e29451883) (leaf 0x146685508))) (.fork (.fork (leaf 0xce18c23827) (leaf 0xe0dba24c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x11f88e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0xfcdf225c)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16a2744a815) (leaf 0x139842))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb5563234)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xeddd4254)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x114a27)) (.fork (leaf 0x17e2844f897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722dc4b837) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x1328b4)) (leaf 0x1f637c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 13 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fe37c6789f)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1ba36c6a8d3)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xe6dc6250)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ba2744d895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xcd593242)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2e45a895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a473867)) (.fork (leaf 0x1422644b889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11d80a)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x85)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0xf55e3258)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc))) (.fork (.fork (leaf 0x13623445883) (leaf 0x10de14266)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744888d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1c22844e891) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdfdb824c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17627c4e89b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc3d802fe)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfb5ef3dc)) (leaf 0x10f1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e639471863)) (.fork (leaf 0x16a2744c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12a824)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da3345686d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd2d9e33a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba15426845)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x104a07) (leaf 0x106605262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1a233c668cb)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14585a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1288a0)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xcb58f240)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba1540e815)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x130830)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbc5712e0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023fc70881)) (.fork (leaf 0x17a2b45288d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x12c8a8)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e899) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12581a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x15226444809) (leaf 0x10ce12266)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec5b8b3)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15629c51883) (leaf 0x148689288))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe25bd24e)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d81b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758730c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0xfe5f525e)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x13e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1141fb)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12b826)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd65a5348)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ee2dc59837) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x109e0c264)) (leaf 0x1f63746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x1a625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1d239c728e3)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcf597242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1722644a889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc05792f0)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x4f01e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14b866))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdcdb2362)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x134838)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74411244038e7a28bc39d43ff8ca20fca1fec9810ae21c440bf83d487f706544c341918322261a1fcc5a5126617aa1fbc78703f50fd636786970e1d0fce407849d098d0fc64c180f706a60bfa1e5c20907950fbe29f81fa854f0aac153822287db23541f5c12f13050fa64a488cd12c90f96004894d11a624b44b643e3931a24941ed43e18c1a0f521efc6550cb626621eec73f14561d0a1edc98d120a28f448043d790a2214c0fd43d58e9e1d2411243d188221d3c38943cf86060f361d1838484df1ef41e6426d84da09bc0fc43cd8f7e08921e5c20503f101f603e85c087930e941c243c78d4222a443343c58ed21db40fd4267870a097e134826703f1096e4c4879f03a21e8a12bc25b04ae07e212ec25f04ba07e21e1ce051c290c7618e8c6287830c7463043bf863a317a1dec31d18b90eee18e8c5a851f0a3c5bc43b9851e2dda1dbc28f16e90ed61478b7287670a3c5b842af855e2daa1d8c2af16d10ebe1578b66875b0abc5b243ab855e2d8a15bc2b716990ea615b8b4a873f0adc5a44397856e2d1a1c4c2b716890dfe0058b3c86fb0bbc575437b85de2ba21bcc2ef15cd0dc61778ae486df0ae456442c5858a2ae21b4c2c5156d0b2e1658aaa85f70b2c55442b195360bec1588a8c86cb0bec544436192ee116a0f5c97903d503e64bc80f8811325e4044405992f201621aac7f914661ff21a5c77f10521fda132c26503f10d2627f850113310d1e34f88a910d10cb634f88a90d990ca6116844d0eea110a191cc750d7631da18ecc570002316218bc5f90bf617f42ff82250ec21d8c4cc42ff825a260a17bc9790a8203e2169c07b00e90b065608ac3057b115c4c242b7968208f45a142af96be15045b04293969e26f45a8428f96da092c5b7428d965e2cb458289ba8017002c58d8b2a80170bfc14982ef15da0bac56f82d3159e0b1455f82c1051e0abc15b82bd051a002c7098e11149d002e0058a5c851b0a3453542bd857a29d215bc2b715050abe1578a92851f0a3c55142c185822ac2149c2ef05d60ae416282cb16022c0c5788aeb15b62b745698acb15722aac17b82b105262a2c5468a8714f602fc53c42f795360bdc54b42ff85de0bac15c8b1716322c1417e8afd15d62b745648ac113622b0a17ecb0515de26dc57842fb85f629dc1138a7885f70a4c53d42f789ba25fa177cae1048e2b8a175c2b905a62b3215cc2eb05de0ae41588293153a2a7c54b8a8b151a2a1c53d80bd14f10bbe1658aac85d70b1455d42d385a60b2c1608aae85a70b1455e42cb954a000c55342c5956608b455a42c1851e0ae4550428f855e0a3c54842af856e0abc54042b7857a0adc53942bd857a0b047088e0f14990b060058a5a857b0a3453442b9851e0ac4547428f855e0a3c53f42af856e0abc53842b7856e0ae47078e0d14950ae60058a58856f0a3453342b1851e0a4c53e428f855e0a3c53742af855e0ac47068e0b14910ac60058a56855f0a345324293851e29b414982af1c12381c52242af8016294a149c28d14c10a3e14782931c163824523429380162952147ca63051b25e452f400b92ea2942004c00913de002a144c00913da002a143c00913d6002a142c00913d2002a138c00913c6002a003c009139a002a002c0051352001a125c005134e001a123c005134a001a001c0051346001a000c0011342000a11ec001133e000a116c001133a000a113c0011336000a112c97b12ee2652111c97912ea264a0fdc97712f626420fcc97512f2263a0fbc00b12e600220fac00b12de00220f9c967001507b646f800a83cb237400541e191b2002a0efc83b0015076e365800683b31b2400341d78d8e001a0e8c6c5000d0736361800683971afc00341c98d7a001a0e3c68d0005070e345800283831a1c00141b38d0a000a0d6c683000506663408002831f19f400541898aa6001a0c3c551000d05fe2a7800682fb1534003417b8a96001a0bcc549000d05ce2a3800682c31514003414f8a86001a0a6c523000504f629080028253147c00141158a3a000a089c519000504462438006821f1214003410d8906001a084c481000d040e23f8006820311f400340ff88f6001a077c479000d03ae23b800681d311d400340e78882000a072c43f0005038e21e800281c310ec00140dd8872000a06dc435000d0366219800681af10c400340d5885e001a069c42d000d03362158006819710a400340c9884e001a063c425000d0316211800681870fec00140c187f2000a05fc3f7000502f61fa80028177001c1f98004816b001c1f88004815f001c1f780048157001c1f680048153001c1f58004814f001c1f480048143000c1f28000812b000c1f180008127000c1f080008123000c1ef8000811f000c1ee8000811b000c1ed800081030f5c004407387aa0022038c1f5000901be0e6800080db071c004406b82060012034c1010009019e06d800080cb035c000406381aa0002030c0950009017e049800480bb0244002404b811e0012022c06b000100ce034800080630194002402f80c20012016c05d000900ae0198000805300b4000402780560002012c0290001008e0028027000d00860028021000d007e002801f000d0076002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x5fc2f944758a5a1492214c4b7097e139217bc32f13150a16074810109cd08ee6de82851b7d071e4078562837f08941ea86af0da21d1a040c9c5032501ce01c803b006e00c401e8029004a009c1138517130625fc4c080030852260c2418981130625fc21281bd1072000c2478073137e06d40df813108ea235411d8557010203a406e83d703f61b3c35a873b0e8a13541ea81cb0de610fa040c981091e262c41c808109fa000c27384bb09c213cc27a82f7118223344678999038e0cc442a85131162228435a84790a910bde080800307e613fa039c981130625fc21281bd107204d41f583ed0a8201cc11d880f0396040417b847f0a96137420182250d6a05e42ab81fb08922612241c987036a04d40b481908853231c407842901ee04c41a9898a885326044c18425085226fc0da8131130e23540e5810109b510a64c68981084a04d421483ed0a82072c08084828a2f00dc01c8981084a25fc01e880f084d14564c381b50851136e23f848302c21a7c112448388fe260434f822502f2061c2ab81c103f611244c244738da21ffa1fccd19055a346a1d3cd8d1b1e22cc45a822485ef230446688cf13160cc41a788550a4506f64c180f702620d4c4c5416f9202288c483416588e625fa07dcceb1a01022e6ac82711ab502266ef85428033262c0128029130606f44c68039130200ec01b8031007a009c0018227090625fc23980191302231c40789830ca2072c08086d10e22136c1ea8089037604d41f589c106b6145a044c981131a231c32881790aae05840c3882f07f22624239847f0112022c239898302de04c41a98514811717b42fa8251074e169c28085148113260c09a83eb13820d6c0e081fb0892261200cc165086200640dd882f011213bc24884e68113203c4c088c7105e115c28c808902c22604463880f0112061c0bc8981118e11fc24886d10992136c2fa80e3027a07ec0e0835306060cba044c3d50da21c4200cc027004a00c40b284731306007c00e800f001a04d41f589c105ee03ec00c808b01111406181838489bf27741c644db8e221d2421783fc83831ad40e0889c87f32604328847f07ea1a74228844b07f1120e4c0848712fd10fe0c3816111390fce0b0854a837b089c0018027004a00a401b803d006200e44c1897f130206f40dd83f3130606ec239843f0856262a21fc983026a0fac4e083ed0a8205940c885ad130a24cc224844f0bde0f5c2fd843f112d06f60de882f12fd10fe35782248857260c0dd83eb069e0d5c241813513820fb42a0880f130219440e5810109b6136420186b50d5e0894215880f0396136c24785570c4207ec07284de885715340bc43f983f608942ab8178837b06f44c54165930e260c0da813502ca06420dec037044e000c0138025005200f4018803b0072260c4bf847308ae203c1fc8501101e260c4c081b5037a05bc4c381310ca210fc0e5835306b20d3c1ad810109e613d427e842b0a9e230446688cf038e2664198884f0a2622c445086b508f21522280c5510a0a154c280854102620d641ad853d0a89140601c8981007600f40018439118e14021fcc47308ae203c4c1898107e604d41f585050a8227041ab834f06b60fe40b28191039604042a6854a8ac7124436887ff0abf28f421a4545901e15142a9c101092213222a8c80f1302109c32c89848a9f058424083d50da21d12215c981087e072c08086510a96230446688cf0856148a2a6c8c1119a233c2158523839613d427984fd0a45152e23f848109ba130c0c3822487f30fe449981910b5a17aa2a4c987093a254c31e4547893a254c36887fa8a8b0f5411286af0da21d1223ec47d1bd1150e23e8de68a4711dc2894521914e22944cc41bb8ce206ec4c341c7925a24944cc4115838e045228fc1d703b61c320e5c651091e13220e4c1c903961c3228ec98306360c4c098451b8bf617d228ac47f130219443388161030e05e422b85570902145444e85198e561c8c38845178a8211fc4c08651030e05e42ab8515113a1ad40fd8449130914560e081fb08922612289c651091e13f4264810109e613d411289990d5e249445788a08a0b12d425e84e68a07000c28184491309140e499847f07ae22840eb8225089e2612280c17f08fe1a7c11244ff901e04041ea86d10e2113f64a7892d0cde25b223bc4fd133211dc458889e89fb130c44b88b1125a26620bcc9810aea05e42b944df8da2200a0c3c1871301137635781d709872264521889c8837042420d417f82fe05ec2b844bb896e12fc273441b883608920b0c161130112562458442830f061c0be8570890f203c21884268837106c0ec870c890b120c4c5441b8212106a241c98306b20faa240c71d0e521c4223fc70f145e1c3223ecde3050e379222bc45712fd05860a781610ae111ee407843488f316c42d781fa88ef249443a842d133223042bf88e288771e1421d44758c76288c320445b8e9a2304388445982e6089222bc4e1140a138a220c5ab0b5207ea21fc651091e131a21ec497098d10a64c3815503210fce40784290ca20fca21dc78303f504d609a8982887317d451085ec886b1244219c82f0ff510c632c8984885f04340bd8224885b1d2c3a689988857213c1984429930e06544bf8663084f131c50284c4884b19644c24115822a07ea211c10f07aa08940e8870c8837) (ReplayFast.packedGroup 6 0x2b4c269897e86ff2bac56c8ae915fe2c4c58d8b2686df0dbc57c837f051a2c3a1bdc37f051a0dec5898b2900162cfa286cb7b17090a4e5cc8b970a1a2e1c1498b888a1b0b145ac83b107720ea65bd8b82858b0ea4286837916520b141bd8b148a1b2cec1bc8b1b16490de61628b11161e0bf4165c2b115e90b16158836f15f50ac61bc850d0a1e0b14165850b0561143e1608ac68a1b12fc56b450b92fe2a542108a96800f31240038c4a8a0b320c0028c848a07324436e8c9289ff25fc6a688391a9d13f66d588c91b5113766fa82891bed0df66fe80091bfd0dee1b78aff06fa12fc1758ada86df0dec26e82c106dd137625f8ad889b701cc0fd86d90fed135e29b85c0897f2b440b28ad2896b2cb459785110a160892097ccc119aa335c6638cc919762764659412d8dae203c204870e80d3260c0968069025d122e0f1820b039d121e34e8716890b17f42fd83d48907113c2e544818b8e261223bc5370b8d11760ed81cd10cd116e4bf83f3087f122c24681fa887326140b9814f0b8510c61fb860f085910ae3ce8988884716fc4c243f78c2218541ea4265810a088a130c26104c90e2e1c5898c80e30a64038829e87eb26041a1811887e725fc27280eb07cf13c411243d7812e026c0fc4361861e0c340fc435b867a0d044cb43118ebe1d94112423993121e8a075c97f09ca03ac27041ef8f3e26220dec50d0a1e26620ddc8ab114e229445482250a0e14244cc41799b1a22b46c7415f8f9a1f4c112414d8ffe2834400413d93160cdc4ea833081fb2084416899881f3254c3c484af0fed038e42782f680e71e241fb403d930e155c2d7863880771b540fd40398f0e1b543fc4037892e1e243fc4031930e19ac2d2863c8053194431c40278f8e1f14112402593060fb41ad801b937e04c200cc02902be26344c184bb1306009c0148037007a00ec01c8981004a0064039897f02be263421888c7101e00c40018021003e089c008800f105e06f40b0818701c623541f68a2b02620bdc4c589bf01f20c4407e889b06c2006c49f893d03de0a6436881eb0e4a1c42071c981131a231c2188487037a0584407847f0d3205e40bf882f1306038c4c0898d118e10c424381bd101e02bc26d851481c7140c28983610922132407181bb13fe13641f584bf127e0a6411c86bb0805038e0bf816101c605e409e814d090610fc49f86bb0531038e0fd80e301ba17d21b0c26b04c6124423941bd901e108a0b3cbb51795057e01c815f118e26020afc0310072009c0128037007a00641138029000600ec039815f02ce25fc4c0836107ae03744ff83f309fa06f432c898486c300f401b880f007225fc4c084270cb226120dec2bd015e260c407817906c205fc4078981144215240d884ff037a0a244a4896486c3120c2d285a90b2611041fa836108ba0f9c2b0855a884b20bc40143f38a7a24cc24084dc87af260c4c083f302c205fc1eb8439037613f21f9c6510cc6261c0ca867509690f5e499853d02fe061c2f785ab09b906f6493892f085a1b44388416792fe260421281bd02f205844078427130611fc34c882f09221b44388845b02ce13243a580dd09e6135c1eb81fb07ca155c4c58987036a0fac1f6834f08ee0a241f44167901e260c4c08425084e14144c4882f038e06f40b380af07e5059e22b824d037604d424283ed08061aec35c829902ce0644215898a8a0b11544c243f38a320fca0afc037007a00ec01c898102be25fa25ec4650be112de29f84dc896b12f425a8505037f27dc275415f884a203c2114073804e00dc01c81bf005200ec01e822700e612dc4c0898d130625fc24384bb13022634463880f086205e40bf81610a06261c2a181bb032226140af85310a3d150e4c088c7086205840c3880f08fe1a640bf81790a8611ac0fd8527029a21aa2a1c83908fe17d409e80e303f6070428c845686a3262c181835105ed148e3d38988897712ec4c5451f930210c40bf89850b8d144e238893d097d140e4c088c708fe19ac2ab850308d61a640fd45038bea16344c244bf930e17b42f781bb02be064225dc30306a60bda25bc9810862231c4bf880f08471b442488711099213bc1ea441b8836108c26244819302061c0c486510cc617cc4c385ad03250fbe40785468393064c4c341bf837e00e44638980837f01cc0188039004e009401b803d130600a411384b712fe06fc0e481bb13fe04d40c88541130a16b42fd89330bdd07264c081c90cb226120e4c80f084e05840bf843901ba061c0b084dd1306144c0c3898113160cbc427853310d506fe013803700760094001803d006200e425b8983130e25fc41c880f130207240dd813507d606542a089c1130a198c21383ed089e152c0df41c980e600c401c8025006e00f4113803b12fe26040e486591309072600181c9101e109c25f84ba839324cc001880f084e11fc24080e901ba08941eb81c90a3e1a441f744819072203c22b84810a32140a28bc9330a7a17ac2f9846b03121372289c353131513fe279857d0cfd13f64c1813513820faa26ec93307ae135644d8a2b113d0fbe1f7889a897f03a40818983087215040988353131512ee23f869f044905fe0bf8980896f01cc01b803d0072260401d86510b4a25fc33584b71266120a25bc98107fe19ac41c848f00060a1440782250d3e11fa241c98102c2))) (q (q (ReplayFast.packedGroup 6 0x137625b863b17e112de25b863917b912de1d9863717990ece1d58635176d0eae1c483b317450b4e116801304ba0b4a1c4c3ab07122e3a03ac22d012e01ec0a980748763024c04784b6838b235c2b2405b838a016a158c2b107610bee1588b2105f613f459a43ab85620eac26e8b22847708ec2a646718ce2153233bc23b0ced1b3633886768d97362c6cc46c99b16365a363cd891b2d1b166b78d7c8d8735bc6bd46c19a7a0f0235fcd171a591af668a8d2c8d3b345c69546919a2a34aa347cceb1a051a366768d008d17330c66c4689998a3362343ccc519b51a161db8cae863b309c18e468398520c72340cbfd182119fe5fd8c108cfb2ff4609467b97a62f9a005c00b17850ee60058bc087632c841d542b187620ac457b43b195e62c321becdeb06f90ea66f58df0858b0b145d54365858a2ea2005c2c500162eb2165c36517210b1633d83a907720ec416582c516b519ee1b28b948cf30d945c9437d9bde0df223ecde108f915366e8854c8cef373c2a6454b9b9a152a33acdcb0a9508ee6d3823a8ce3369411d450b9b46142a27fcda10a1512fe6cf84be8783352c1e043bf9a920efa045cd47011613fc6a9408b8116357a336ccf30cc7338432acccb0a2732d4282c32319410ede63983b6876b31c41da43af98de0eba281cc6b07590c8e00385030a0a31a41918c788a0b141464345038a06325218ecc3906390e5e61b839686e330d41b843bb98620da2003c6410776001c6178513187d001e0038c4c8c83306431fcc030c7b2fb431dcbd90c732f2431bcbb30c6b2e7c1d9c38917150eae59982fa871313f431a83b307562d4c59883888c6b2dec5be44fd963e13765798b0885832a1c16043c3950a0b021bec3c306fa13746fd437d86fa380a1e1c3c309fa13746fc44fd86fa380211dc23b1b7613f46d8423b84763712285c50b1b7213f46d7450b8476370a25fc4bf1b6e13f46d644bf847637021e0c3c109fe355a1e0c08b1ac50efe1df84ff1aa90efe0458d60877b0ef427f8d50877b022c6ae43b7876e0ef41918c80877b141464743b78a0632721dac3b5076e0c8c63f43b78a0a32321dac50319350ebe1d783b5064631f21dac50519150ebe2818c98875b0eb41d7832318f50ebe2828c88875b140c64b431d863a0eb42898c46875b001c62a439787820e5c2898c44872f001c6294371877e0dc42898c4286e3001c6284369877a0da42898c4086d3001c627436586ca0edc1658b57075d0d965bd8b8085f70bec1da83ad072e2d5217dcb7b16fd0b061b884bf05820da417d83650a1514e629c89848c6336cc46a8db48c5b20e44bf4267931a0e8413340df847a03c406f462380021b6435a868e8c43173c2e68896891700042454475847a11d20dec22d010e01d20ddc8a5114e06f40dd4615845a01ec12980748c1f08f407980de885310a44bf4495845a1252135c98d04d60f22196c00506590f3e1e7898c865f0cbc4c5460d895e1664194460b8ff2282c40045c7930a171a1c7c98d071d0a16142897e871b0e344c64385870a2632304c38f131917162e289848b87170c4c245c98b92261213dc27b13111816000868e850f0a1c4a34601800a1b321e9c28907a517de31e89868bcf18e44c34489848e12222dfc7a113110f9641683e4839f00040e74437800610da2dec271108116e611e80de84f309e44c4427d84fa262213fc27f13110a0e1418988860309c41804281850226222aac24b0aa916de1168074806b089c01a41318262260a0fec00503f9047e08f8980823304644c0411b8236260208ec11d13010cde19b898a86630cc44c54335866a262a199c3331315149611e85248aef15dc4c045718ae226022bcc579130115ce2b989808b670a244b245b1920226322d7c90513190026004896c8b5b23f44c645ab8c7e261a2d4c5c11309169e481898c8b1723fc4c64387870e26320cbc197130d161e0ca898689cf139c4bf4443845a110a275c4eb12fd1386270897e89d313a44bf44e389c625fa272c641130d105e272897e87b318dc4c3439f80120f621bcc8c710c9013e027841713010b2e1cf8379166e2ce4146897f16362c8458582cb0b0b2bbc2568af086f32c6c1bc40279a32009c68d4117822e26022bfc80b093a0d522bec20b042207e22bac64b08aa132a2b1c98301e20bfa0e5c413039515863fb8a310ff9156e4c583368aa7260c0768137026915463e487cf1331153e4c583368a17142c54c437986f22c922a6cdd51bb1152e6ea8dd685830b0456244bf897e2b522a4c98508a6151e4c285fd0b8909066638241199115165ff8601180114c64c285fb0a6217222a1cd190f82346a28fc7150829144e61e837f187514466068bff13963002287ccc70ea23322286c165010e17aa269c4a90c6d1086210897e89670d4c197448787aa121c11241338266260a197c33713a60cba1e6c3cd131910061ac833886ff19d44bf437b930e06840e44193930e06840c9836f82ba056c0fc42fd88e21382177c0cd01b21c3215fc2bf0f822622175c22708010ae64c285c4856f2614157c52f0b810aa629e85fb0bdd0a963ba877103f50a4e15482a5132d0916663824519910a3e3fd8a370fed002e149850d051e0abc1628b5d056e0dec1b7800b05720bac1778b3d167e0bf41bf8af1165e2b0c259437f95922b741bf8af1165e) (ReplayFast.packedGroup 6 0x8924d1c9850b1a26862fe82b8933f089439686af113923a646a82f68ef71ad447447798ef21dec0fd499d86a603cc17f499b93160d6417b4937901624da27bcb2f09ee2cb2485c98919e20fe448549958e5a210c26a499390861cb44354991930e263e0da819692fb05e46c9497b9302101c4bcc6590ae525de16083c3173a0eca4bac82910050cd64c58343066925ce07b813292e3090465d8c9f194d17b62f68a190bd50ac633585a3056125be36786d303f516562ca898492d317f423285ee877319244c2400b87860ee44b78b9b12da25a4005496f86ca002a4b6c903170d25ae6b288491acd0f0e5a7853916a10b0616084150785207e6a18d41103d25a616582c492cf128c235844291f3069c46d85a891df23e4477889680a7262422987d3085500660298019006903a64c285fd0a8e03a42f842e385c60ba44cb42ed85da0b5a4b2c97f094611ac27549638c5a20ac1514961905e25fa0edc69f0e2e076c431495d85be0b5a070c69910c902fe07080bf03f5256625184a703f5255e01f803492ab032406b84e2929f02fc05e84e0928f139c06384e0928b08943c5869f03b61c5a420c4f1081e21044a1c9f90991216e232885a927313cc27a8998926f11540f7492f93f6148a496c92313f21d921f9c97f044a10741f9492792fe13bc23284e680a300640288034924b0bcc31683d5116e1e3219cc3530671125623584948ecb26142fd8764924726142fd85350901248638881cd0e1d247e33083fa82f716a40bd85c4923b010c01a44fb92fe11c422b4077810601da27cc4fb09f2266248dc98703420fea48cc41d12fd15e61ea857904491afe6738cff1a221afa48bc3d5044a1a7c38b491592661eba46fc8df0e2d090e12182229227261c0da81908d271a4c30249119b0236420a5cbaf02962ec2487c5410be524365ce8512921733e4483cd0d1a4512f64c285c3141e171217dc3d5090a12f2158c46b0bd50a36158828d05f501fe03f870891b7068446d8984920b2ebc2c08bb092072ebc09f8bb0856b346415a8d1a920335d46c048fd87520df2478cbd717bd057e68c815f1a3505ce2f881730bd523ae291810903dd23a634b860491cf05440a981f890bb21742d448e5883a1cfa261c1730312130a471cc650d4a319a470c1a5033e265a293c5270a4922de31683dd083a25fa35fc6bf0cb61b0469c86c3077e22da46bc5f911ad237e4fa871491bb14d445588628f5f17ec3d748db8a6e260246cc1a11302069c23b898482fb05f424048d78bfe2662467cd111a4d01de03b85b6919b262c106881a9183015c39048bd819a031427148bb87aa089435687448af31a7c38940d38ae6034c2bc48b78d8e35b445888b59aee22ce6c28d92857f0afc11148b18d9a13fc23e8675075202241be48af8196036427148a38bfa0892449c1b9132d223e5ef8bf290e316242b848618e222894389485f93160d4c17b485b8bfa17c242bc5fd08d217c242ac40f0e221ff406c89f90999214e432817d10d9214620282ea909f1a8c426c70f01aa1c5a420c40f09e2133241fc97f09de119c273483d93121a8c0f7481b9036262a41dc413118e1c3a41cc46d088520de40c841308aa19642634835930e067c0d8858690370d6417b48158de21bec43647fd81b2035426447eb8b52040c24047e189de113c26547cf8e5a1e2a3e4c343130214dc465886a8f8f058c0b482fe8f8b1e9414c409d813202740fc47c38c921e7c32147c191aa0cca3dcc807102614823dbc8d506b21cea3dac86b0e5a033406b85708f6305640ab87008f5f14f42f9475982aa1d62303c16509c1180e1ea86070c05033e06880cf132d1eae1ec8a170bed1e9e20482ea8f4b059427046a78d2a1a9c30247a38cce19bc29047a181d6105c06c872c8f3f15642ab81fa8f3b102c175479b931211341f447998952192c277844f101e132a3cbc0ef021a139a3cac6a310cd11d62ab847487d3262435183e88f1f114427784ca8a3714f428d478d844a0f5435787448f1721b4435869f0f0b14d411241d790d6075c432476d900a203429047658a6a170a3b1c845108e07ea3b0c6990c091d7e23285fd0beb17d450a85f08e4f21143934759813e1c1a3abc141028e0a9a39bc15101bd1cb645488ab0449188e34c86228e570dfc0da85f68037260c00d83ea8e4f1a6c311472583a6073a390c03f013a00d2031c06500c60e1238fc98d074a0e1438ec15902ae07e238dc6670c8a17da386c13702760a9a185c0f10b710c26185830903f11c2609b813b04451c1e0da81a103351c1602080348e0712842214701842608540fc46f5909621340fd46ef8b262612301c42d0c060f52372c84b0d671acc302465b9a4e34a41fc8d0d19de33e21f4c989101207ba144c80d0512196c1f446df9ae6360a1decd691a8a0ef2336cd1f1a610eb61d68d0e8cc733d4687465599ea3422320cccd19c5001e0038cb68c7f328c65b4503994632f21ddc3bb0a0518f66028c1a8c7730146104639896e2fba31bcbdb17dd18d65ed8bf487670ecc5e5438987122e9a2b2cb8d174d15361c48ba08a272e345d04505875a19b468543ad875a198c67b43ad86d2195467243698646144c6674323800e141465c400786460da41d6800718d90c8e1918ca486d313f41b48641186513f627e863f183913f626e863d180d)) (q (ReplayFast.packedGroup 6 0xf7448c878c838f20bc0e3468d931a1dac2d8412f994e3304097868719d21a3467e86911a221b0469386c7149e22d44d448ff931a1dcc47f45ad931a254c3bf85ac91e33034288854511e1171e4c284850b8d22664a083a311312a464c58343066126d64c38991136a244a547cbaf0b122ec2546c897147e2262545c8090da20532122c82b1511090e6638cc9048a090a544c95903f61b5c3ff4a8790122a02258c2bd0b850d2e4a9808f011a12c41a54a85800a089223cc95308f226ea471c9890f7a238a541c9530b492a0641484728b3b16742cf81fa8623331c1888cc894ff260c0da83f094fb06844c0865c94f730b43308c2a858b0b145ce8ba494f3337c66e82550eee262253bc5370d4629d64318a3f10c929ce06b822494e311c44a34a6f8dae2142252c867144e21aa250c4a1094a07ea536c44b088529ae67e8d931a2236146938a4f13d529a65c4856513022ee45dd89031736144a1fdc987013e0684040c98701020fea4f7c2a513dd299e1288a2f13de2622004c93b001129962a489cb82f60892412c25105260a822a1cd231a4a150c682865489e725fc23884f303761484412897c89e725fc33484f309d5269612a87731311238e35086be8d031a6441d4149860a0c1c52641438286052415343d98cd60f6233ec6810cfa2ffc6008bf713962faa442c3610709158612a824d0ac121fe404877310051f162648101098d1e8e3af83dd07aa180c29e85f3110a21fc20146c592fe1e8c3d046c3874a1f121e0c3c10d890ebe1e086c286e30dc41d7436586ca2ef2162c2c5177d1b164d286c4876f26946bc408b8116347c69b43b5876a238c1db8cb094c70ed465649a7876a32aa045c08b134d0efe69d83be949b028c5264493892625fa256c4ad12fd19864c28660895712ac4bf4a4b8152292a52bc81914ad15fe131857e92d70d0c4b5477b8d9e1dea0d3c1a1034e236c2b9492d925a261248fc64b123d22de17988b68f07123c33384f3082d1c6e38d89868dcb1e0c37247038b3211343814623908a188a382c59b13090b4e1048704801b003416948398f0220e2425c7871095283e507898694c31644223846108851eae3d589868a57165c29585570a491c9e3b8872694bf165431581908acb19e42b24a5d86fe19ac2c34a5b860a0c1c0fc4a598b36162a52bc45514a52956207871494a71a8c3d446118c222662528c93107b5127e3ff814d07f6127a527cd39077d00d602b8034949b02940fc4a4b8e5a14d44334a498a5e1492523c8a90d62226a50cc37f032123e64c28a190b5119764c2865d0a6e286447c46c18d821b0a522c6d90db628ca520cd23147b269c69a808a93e3132c4f884cc9467168c2d081fa946313dc4bf49d98cd625fa3a8ccc70ea23322336ccc713b233221dec66d077928be3bb8251131100ee36b803a871b26341c389e1071927a64f48982945725fc41784e09453125c224859108dd286650c84228aff09444c487770afd28965f5854517e630224bcc981082625e2511c0a30e01287e27f88b5934a22d250ecd9309fd281e417897e9003200450387f68a63261432c8530943726142fd84bc94271df43c081fa88df1e04237844294230034104804114011446607851117d62fca507c197136a0642501c65913e928060fc83d7006927f620382ea93f708f41e549f5901e104c26449ef90161fe2309cbff0c2630024f6c981034204624f5c9a51aed27a61ac82fe93cf193446185b293cb05944e849cf939e09fa257c4b1095e07ea4f1c987096227324efc53910c5274614f89d1053926be4c48283135e09f2014c9870f3e00a24e6c091011a27344c349dd8cd617aa4ebc64b130927563258455098d27264c0834313912736324879f0bcd1f4e4338a1110d916962d2893312110ace3e9872d00060acc11149c9809a045a26dc6b70c090d2e1a588290db6136a425c84b137d270632787ea937f1b543b040e183f61bd407049bd9022202413d43ff88260ffa4ddc8431262242208dc5390235193e324864f023126e62878cd0936f1c5c42681d9044920e625188389237261c04f891a936726340aa83c89363093404f82f312b90f9e27783e69357045c035811892fb25fc20b89ff09d11c96368880f0ff5093e12781e70e4925ae4c08537119615ca497c0870c2922c658d828c903f12942ac841f0f391b2e34c837884f3262413c89db04f51afe4c4892f0b7d18c63188d870d9625f445843c38c62207c4b58cd719d2334435f42cb87862e744c189811712240c1658ba5177126a631888b08ce318c433846c1903e1b021dec96b103e0ef225fc631097d022e40f808a8cf30f0c33c43bb91c60eea1d7c8e3075d0ed647183b48d0b238c342436587860d921c4c3c305950b0616083c307110b161e182c486470f0c47182c10645001e16083c311c6001a31cc3c3058218e226ec3c305821372282c2c111c60f0c282436985820f0c471836919c5153616083c30a9913f61e182c109f90ece1e182c107650eae1e182c107550a361e182c1051912de1e182c1096e2fd233dc00b0cf50eb61e188e305820eb2366c6310d9908ee318823a8cef18c433b450b8c62142a27fc63109fd1b164b586c48d8725ac36143bf903e0efa1e0c81f1a7e0f024d3c96b1ad526964b58d6c81eb03d42dc461797aa2f7a309c6170c26) (ReplayFast.packedGroup 6 0x29a456f4b57930a14d443181890b852cd6247866b16692d5629c85c296a71514604432393062e74481832293df024c4f743d98b1a12841ec4b518ebe1ebc1124b4f93fe0aa2121c24b04852d364c08b291697047c29c88649693261c507858701360dba5a3c6610391267e45486af114102c604e806301611e163c2886a89a702ec05580b5133d06a633584d2827304e40d44b45876e36125a1c19d03352d0649589389633163c58c4b3f883a25f2583cb07098d2cf64c18b9d12061372596cb891302260c5ce890316592b8e4c383d706f526e64dc8ae29677261c04f837a967332ec59849a99966143c4d44b2b82ce2caa59bcc2315292cd62c6864b0bed06fe1f983e7037d2cce5dc8ade954709a45514967889a259a598ccd115c52cbe02689ec86930d243964b2d8a26059a595cbe106392ca6027804d0e1d27be24b89ee92cf16444b3423f847e07f2243c819090d2c9e2d184948aab14f445585350bf61552592c16717c107ae03882990d7607aa591c97f163613dc25b4af582ce18da132c2a704c9152e2328af48113152c0444b21995232ea4d4ccbb07850996151829f03ba09921b8cc1f06e1078e0f1829889fb2c144bf8b1b09ee18e21ddc4fd077522ce36389eb116626a2243c3d5090d2c7e20787108eab33ec68685430eaa348a0d4c1a902312c6629f8a488e0712840fd83f7883e0baa1f0c3f707c1122e24581f88c8307ec2368702800f001c19186410482327a31fc63f0c812c5e2c7859103f521be350886e89af261426b46ab92fe20cc23884e68d271aac3494b0995fa2c2239ec41d0ffa1cf21e4c26307912c56351842a925324a44cc4b1386fe283a588cb0f1309299e1318a66961f14dc47c4b0d892225fa580ca15160129964c28455099e131c0668a64961720bc3ff4b0996020fca583c0cd09952c0e22a82ae907b0dbc1c246b38d361aca059c455107902c605980b091fb08ec2a588fc960302ac05a89f087e7249c1f94aff81560fca058c0b1022d2bf605480af13e11256225849483df1a8c0f74afb8cc2065a57cc0a9015e14d44c94af78d4218f257ac0b5015e0f9c27589f7124d27c639688a109aa1abc29e822490c314f426a448790c2103c24346578cbe195c4cc443f93e2133420a8116887314fc21c843f03f60f9c579c41f12f92b6656c822495cb2b944c34af1800e1902577c49b0812131a45ac3d511692bb63d782fa95d71d044fb874495d3103c1124ae7882a046a572c19d0362065a562c41f0f4d2afe2c8849494f71d9c41487fe8eab0fe467745d58bfa17ec46b8755044917462ea85d1112d23f623e808911f9122e12f848a8ceb19d40444a7990161d9c4bbc49110561ffa097ca79158a04ba18eca79158a0c72318cac50c610f0e53c8ac50785161655f858512ed26a656289a88c8329e4320468f94f21a3a07dca7901f50b062c282c0800f161455f80068c73161455f863889bb161455f84dc8a0b29e455f858514f614122a6c5850a9913f62c28abf09f90ece2c28abf07650eae2c283aa851b16141464167957e059a25bcabf0b0a12da33dcabf0cf5002e55f800b17a62fa21d6ca79157e161453d83ac88fb2b1423e4089958a0222571ca7919cd2b8655f8bd095bf2afc5e74add94f233a256dc819082a131a41ec81910792b66357878d13ee1d0256bc833138f107c39d44318d7222821f0c43107c210b21c3c98d0c12271c1c3442f891e0f9c268425b84b610ba451c5fb11450da64bf848f106620fc1f94323957e29e42c283230c8219b41b44acd915a14e42524305959a0c144c54ad58a5e2192566c4ab031a027c04d8097159a25fc4178724959b25fc4178953131a262c1d08acd070a26240ba8a8a90a32afc2c2854d02ce25b41d9441988322142569c6370c7718ec1b84ad1905e2a2a52cc98d14b12b3e0ba877305012b364c683a104a22212565c6a310d90e7e17c839e959311ac36c4305860e0c141eb4ac7931a1dcc2d3466d8cda32ca562cddb127e3772561cbf90a212b064c287490e9e0f542278757885e133a22cc0a90176053c4c2864b0b521204227845882871d5c0a18292899f132c4f984ce82fb06240be442f8b5210bc2e24abf978a16545e34abd93160d0c1984abb93d6361236cc6d90db607ea55cc0b501561cb231ec8a910d9094e31e83ba80eb021c1298074956f202438a4ab58936203c36b87fa956722a43e94ab18d5e1d02557c8c9066518160fd8a130c092ab62c2897f163613dc1d548b1916216162c2897e95572024152860a9553269c65f4aa79312206422a842a954b293c50f4aa3810e0a62550c5970b3207ea51bc3d706f516fe4c4842b146e16fa54fc98b15312a7623887ba95372934179891895330d0c19943098612183a516c89d145a227a54bc49b0f4d276e1b88c09183d0a6e14c89db053529ae4858a3c939714e408b4937926e26221cbc54713950dc653d8370863b29ec33e8bf9063a30343428c230d160e5c07d89a70d2232fc3608cd50d8e33a453589a8877729ec1dd4a9594f60e5a341ca7b0d052a4e53d831c864729ec191400794f6001a1b4ca7b06d10bd61268299053a0bd414949418922203c40143d3853e0a7431686bb0e890a0e3f5899280ff0a0c13f81d500fd09561ca83d282eb09543bb898882e305d40b882fe92330b6c12682d6916b)))) (q (q (ReplayFast.packedGroup 6 0x2a6a17ec66b05f9149e29d8526978b0d6417b4bc185e60b5a45bc74f116d2e8e5ea8bdf174626125dfc5a71486162a5dccc09152928562fe8482913b228450a889c96e724f45b94b8f934e2e3a4d4ccbf13512ede05485350b952ed620784f1099126a668289a8972712645c94bb395ba14fc1e24b9f92fe19ac1f94b998a7e1432563c93909cd227e423853f113d26de40c89b692af1b442c68956954f26344a98ac6946b28d45534523842a148a5a6ccd50d1d186630c897e89fb13f45a3454b8926152a5a3c2530a8a261231cc9850c72151412949a9993e143c6538cd50d1e26a2597cb2f13012ba6464834315131a8c3874a658d461c6252bc72d0f29289633081a108aa2bba4dbcaef05491d4e659850f0c7d17563a985d492bf262c1e58a90929f0dc448dcbdf1449148e109852291d7202c5868a7a8c77202c585461f976a2612228c4510e5918664198b688abb0f541374523930e0dbc59d451788d6138224bc5450c750fde54a83b4838b23ac4db852281031a8c4c588d5130220244c183590da2188c24b8517109207140408985149625fc254882f12b6200c229861914a62a84314861f01fe0fda0e2c32b061e0c3442483590da21a8c46a8981038a02744c28a4b123616344ab897e838b23541ac8353130a0714545882f12fd145e24b898b0da220243518981130a145c040855d04c6163430c895f0426085438f8843150515764c088090da20204545882f12fd145e4c284971316260c1ac86d10d4623544c085170aba16344bf882f0cd61d7c4ad876508a90fde4a783f692af20bc335875f12b5246e48d81930256255a212c4a908491866368880908a6294c4bf810f01fe0444254882f09ce171430c880292b70f544ad878c92bf0cc45d988c911ba0f524adc41d07b91576368898712362cec0ad815d06fe25fc2ca87010ebe20bc19888b51192237228bc98b11aa260c1ac8353130a125c0e28a8b105e25fa0e2c6230da220243518981130e06844bf860b105e259c3ff849f1512129c1bf81251632163c423875f0aba2d3445a81c511861ebc28b895f1276256a48fcd23077d125e4c28a571772262c4c1835310121a8c46a849710920c341878a4b09a6247c24e857513aa043c574491f89a611544048987149a2e7c5e0859514ca247c1bf897f105e0fca24bc98508aa2ee44c5898306a6188c368880911aa26045dd8497168e192c2c689d5134605ec47c840f044a2e642434b478c461b445dd84970d46261c5a3815b02ba1c041988bbf14c22eda5e1c987149a14525e0c1c912fe19841f384ce973321642694b4788aa2024351897f12ce2efc10982d5168e2e640e44bbf866223243d48baa977b22fc452886c9777081c55e47558eaa0efa5dcc6d110122c2c4bf4bb791920d0c46e848697670cc455e8bb287f7298c65f424384860c42040c987034202041fd84b8976b1154325817a835706ac12a448b86c2122a0efc1df09c100264a8883100112e5e3b189bf03f52dc61d78b968c8f191c5b84bb391921c5a3d4c8c9068604b2228c4510f7e1ea25d6c0fb15be2d82177c40f05de13325a3c987044e2bbc1b78b4697531cb429784a4897312b45d4449788aa2024351849b092e07ec297858f055e170c25c84850e292eae0fd87630a5e2192585c49116152ea650387fe974f20bc1ee447986de06840cd434b869611e25d1c63516a50f3e0ac83ce8d371a6c26d4ba18ec622822e5c58d1146172a292c5290a492e7e248897e95fb081c05180a506c22a42218c97f1266134c3358afd07e50ea6498843086fb0ea41be4b01823616a2269cb0109a52e6e49683f2973307ec330858f055d2e5e1df8b5e959325fc5648a2a95470e945514b95944a0dc25c9c81908122752581c9850b2e192c5814b91851a144a5c7ccbf171b335456f4b8b84c62e2a4c7c98f130d2e2e1d08384970b294c0b282ad13a12e0e64f8a1097030944149829e96ff210c5414b7d90522a2a56ec93d0d722a32562cd131a4d2846281850f166101fe4c482e700fd152e2a5897e8613056c009830893df02344f7448d8da6123456246838022003c50843b58d060ed2549ca9307691a16341868488fb2a4c34243a988fa0ea2347cadd0d1d2b8656e8cfe95bf2b7467e436586ca2b82162c2c515c12a566128a9495372eec56f4439887225fa0dfc1bf12fd07fe0ff8a9a88f31dfc23c43d987b2261a1e9c9d107a52216442898c83df07bc4c441a98352261a359c7690d652b2e4648aca96f72a644c54b7986862324351847e949702bc5254b35966a261a4b3c77512cd2c664238b18957f112455f40b38166262254bc6d7152d207e369881e933b26744c147838f0625fa23ac5a1108e14fc23a4059884201623aac75512152dde404897496eb1d743ad88d696e714fc4eec47113b92dc60dd872d08a2133a157c2af13092dbe4bf866b06d1191e32986470a412db62c6864296b3302431d426f84de1cb45ac822496d714fc2c785ee96d325fc238893d124e139c4a3872d145a228429e86b107cd2d9e24b849b03f52d962f684e10a7e2d8e06181fa96c31a4468886c11a4e293c5afcd7f1ae205e44594b5d84de295a0b3c1670c692d6e6918a4f147a27ac6ba8d851b02364c6c888fd89fe12fc47e4b598d621a843004907920e0efa165c2cb15bd2bb65768aea94d3) (q (ReplayFast.packedGroup 6 0x1944c2859512a6260c4bf84a9005a1cac325402d842a084c03288e7130600f44a9897f095216544c287b1005e0c945df8789050a260409d8135005a193c018403d92fe01940b689530dba12a4417887f00ca0b3c16487b1007a16544c482a702d6254c14f877f126a169a01ec20d042a084c03288e7007a26044c287b10b2a254c36e897f09521c6c0b1882f1306254c613855311aa108439f8c2d10862efc1f187dd13ce10b201ec215042601944c2864911ce1ec42ca895301e21c0411689e3118e14dc37a858b01c21fc401e428592a61e1c3f8879f0bcd03c64c2853700ca165410a821311ce254c4c289e3047a01cc32487b11442169a032c95300ca26142cd89ba80cb0adc11e82070dba26142cd82851896192429b88c709020ff44c182b7047a083438284af130a166c4a982850c921cac29b86dd059e0b2463089890772231c07882c710860194195830f005e309c52c8865054e19321fec6c30fba01cc20583fc8d87210c324853712a62884617464d8d4a2b3a142c9850b361b7416782c9041a0adc4a989810f2e210c032830f126616ba032c9831086166c11e80df0a72129445288a9114e0a143f2807300ca25fc337841f0cce0f7407e874f0c9a1712142c8431505019611e89830e0a12bc078853900ca210c25288ab050a210c2cd89530d7621d461783db00e61b0c20f897e850b0a1446a8133020e0cda142c5390b361d1414283d48f2f341436e8983041a081c15b8c6113120fe46788cb30a1e2f5433d8b9d1302240c1b28be30cfa327c5c48389174a2ccc5fc86850d1603ec34889850b3608f438284af12a60dfc0da872b182a25fc58d864d166e20bc14689a7165a32fc5d18cd506e22b7c6538d111976349c598890b077e0f043cb830f060e36746e38b5e8f2f037c29c828512fe20bc42183e5183a1292142c797050a170a630c9530ee62024212897e8e0b1ad442542b7859e0b5436e8701010e16dc15e897f045a254c41784a910fe26244978705130a203c4a0864b0f0e2bbc15b81fa98bf052c393877d131209cc14f40fd885a03f41ee44639a222cc45b84445888a118a12dcb0704b514a629484a498bb210c3e74c5b977e26325b8cd7116e131664c28aa10b51179e4c386490b1a179a62bc24b004d31564a3822496e3341432d890b16e12f2636e8c3e93eb231c1a389f517a20f9a5b1c6f510c91bce4c3879f179104a60948b62857f1be41ea86f30f890ad668d82b5057d314e4bf83e7044a119c2744bfb8b3616ba2a3c547130927ce4f987128a8f113c2a3405593060d640da801b026601545fd402f826600bc17f44c98c961324265840f18a3113c3964c4f8a820bfa597c98106862cba626c98b061e0cba625c9850b36261429b86490fd53126424832e988f19ac4698008988b14dc4354a21944217642404c438dba2c2a620c8d70b1a17d261fc8c9066130f62be8350848b0244046808f048930ee49f89350709136e34c84da9873203c4204c378d761ae414e4c35931a164c49983da98670af413f4b5396a62612618c4b706e10ee615e83b90b5130be2cd8908985b19bc1f24c2b8a6e2192614c0790e11158e3878359184e0994153823313a2158c043857c80ff1c3403f4c27826e309a19ac35904020cd249bc9890ee624da613c0ed02653096427822498130af42d4411d8a7214dc08e49bb8efe26ea332c9870c8a19942fb4b758cd617b2387c98306b21c3a4e7c6d110fd17163f5817d04490e5e067897c862f30243ad831680c326142e28b75072d017e4c383d71849012e02f804b053d0176030805d053d06564c381a1032909f64c489cf04f9243633c8983173a2e944864bf997be2fe44784c25930e06842c34b0f930a19645874c2388aa202c265456f8a721984027856f022d12de4588679174a2ccc5f084b716a6261209cc13913011e6e6c984ff0f35308620988c70af5307e4c583530606153a60ec97f0e5a0d2420e84169837262c1a78c19867a0cca609c34f066526a66598a63135129563a78a548a2326044c18b8907120b144818b9d174a2ccc5f28bd517be2fe42888a9517462cb458d828c892f137424b4c119066119c3dd4753993e1d4a3cdc6770cea0df2231c46308851d864c487750f35052e35a8760828b2ebc5d88983029605122d6c98d126216b2607c2a7135d302e14f862d0e751c3e09d8055003515ae35c88330e7515a62b585690e1d302646b875d062d2db62548b6c898b206420984c496ef1b445bb4c07807625022c4c589086d2df63b38b7c97bb0dfc5ee4b6d8cd62db2602c6070c29300e3b98b7e980303ec3484bff819e0c02068c0d106012ff63b9826a978b0c3c5e24bfb81da088a5fac98514ed2fc64828a8f044914ce29988ab10d5224e0d8889297df1d9c4158bc68d37211434d414d8dba20240a648e191c2066a5f6c53f0a55135e22a84d692f725ec0fd406d81e62674036813091ff26342cd895311fd29de4638a7697d326342cd8bbe9413105c075834889c713a450484e297cf2064209847e828b051411141418282265a320c3c50c812f762a082fe921b24345edc96d16652f666ce84fe97a70d1c1124bd18a6622ac434483b807620ea5e7c39d132d0d2645288a706912f361ce839e979710842704bc98c922a842f34bc7901200ec3ff440186861002486c565121a) (ReplayFast.packedGroup 6 0x12ac187830d149a25fc4158067901e26b2015c4ab00ce00ac319897f10561c92015c98b0b5a0c3c186897f0b460f5c1818067005621242558245101e01ba122ca490e7a09144bf882b0c4e20fc4a8894b0c961f6c50987e9080e235460e8a2c880f0ccc20388c910aa0162122c97f12ee203c122497783f61adc4df473d9492168c4158c07156a284a203c98b06662dec4b58407130116b642485ac80df25fc4158541031612ac03788d505fe10840f5406f931612ac4bf882b0a8201bc21081ea80df0c3c18683d70c9612ac4bf87e11056062c35c806f0e5a27a439e406f8606212444e40679092029405185ad06c2262a02cc8c90f9d00ae4c5832b005621240c584ab00b216b41b0809712fe20ac36e880f0f3230e44bb87fb0e5a18cc033842100b612345094067952e284c29784a480b7313c5244059865600ac03786dd1092062c25580a3149a0d8411e8067131a0bfc498842100b601643d3843a946f33545d64a2584520c02510c989054e09f250bc44f099d281646a833693e7113c11249ef93021e7c4bcc8c70a6e25e24f6c4211339051e0a3899690731adc44d44c78892131a2d1c449107110ce36884328ae7104c2b9446d88da19ac49e85a302e521465ce8983160a13dc428404784461c2402389ec921f289c3884737890214e439b890f0b7103ae075841713c70364112407f80fe04624e7c5370971219e352872d1086219a3cdcd850d921e6a4e1ca170ae1078639d81e10e8526b601d87fa934725fc41981ea8a030e84280491d841224724cdc97f095220bc07544c5906e196422a8a05098925ce046803b09c525365ba8b130bd925264c5857d10351efe229848888d311a43df87ba85f71d7c3d782fb15b125064ab866b0f5d246e4c5857d05ed010604d80410069239e4c18133135a04d2472c97f08e220ac33584a909cd23060aa88b9930a2f5448d48978bfe1f2c45c828690ff21b4464833290eb20bc36889408fbb232446a83368f3b1a943024797919204f23a3c93f126a0192395ca1304ed1c6e5f5854515a51c161e28b5c8df305942f646f58dba12ea377c8c9183d1b4e4638c2a8d87001438445e78bce2632329c34307960ce2327ca270e2919361a78357132d191e4c2844f134518ae3a783dc8c07125c19b88d5112d179e1818213042a0dbc0b145b3895225fa2d8cd9d092e2d7a2c5c74f11c9154e4048a888a1b262c106835080b718cc315805a89f72fd40b78980886f0d242908583086d13ce4bf837f08e21382274c54113d10386070897f038d0ece51e80e387f2348a070c6db10521dfc4c5858b0fea03844bf841f0d721cec10687470e921d3c498897f076602bc0718333119231744c243b3844a3044233810f09d1038e39d8359130503862c587f51292253428689871052262c498822711aa0ecc06180e105aa028c47480e306c205241ed893109e503864bf850d0efe20a44c5858b0fea0ecc06189831292253449884fb0186261c35c8829044e084c2a980e112fa11c43dd84e1021e0dfc1ea860314be16ca27dc6ef0b6113ce27d84f30bb613522d8c93108e213841bf81910b6116ce29e85ee8b63235447480e3070616c21d9c3b3083e25fa2c5c6ef1375154e36d820d0e86107c4bf450d92a61dfc4988843185e2612271c5590f3903de2a080f70bd512be40c8413118e2992230c93f074214fc26a444b893a206422586f913aa2612225c74b0e9e132c24e86a3095e252c323886d108e1c9c351849d08962e4c4c2444b83f60a9422585a314da11841ea8b5689bf24fc1d08a8c895f1b444f784af0ec62e4c4c244af8e96132c24e874f095e191c351886c899712744a8882d0e4912e64c0879f0ae512de4c58211133512be40c88c30ca616ca24bc98b06a60c0c19b425b93121274405864b08aa096c2ba4447905e273a221c207035510fe21089610e7510ae4c1835312e5100622481fa87fb27cc38b43e387322f3a1e7c44708be110a1dcc15702b215f21d9c6d30f4d0d96209865109a10cd619a830f07060c341b288490ee62a0a1b2ca37130d0cd64c08a7713090c9e1ea83dc807b043c07f803c864b16dc29f866b0a190c26330864b03910bf61b28baf058a0e245c48b8713862ec2174c49713090b3e1d984b6856f0ecc618406d80da260a15ac80914490ace05d8bb6850b1dcc541414b908a052a13bc84509b5083e5e2898a829b08340a641f18ece2dda0f5c2fd12fd06ae54c898a82df0804200416d85d206aa004c66f001105a61e7898c82c72e2c4c640f1813e12e2038cbbb131501964c684df0709016e4c685af1476162a02cc16f1319012e19a898a807b138c4bf4031841e2302017c00f061100b615a8d18803b00744c5401f8996198421f401d93060b54109821501c2083410a821313060b2416782d50dba00740328169005900764c6871f074a1ec4424832706560d84181838b010e16dc62f82bd005e007400f897f130a00c4497898907d2202453b86a30ece2604215829f0276011c159803c805f26341d2838b130a021c2db82bd045a0e9401782bd1306202453b86a304ee260421583e90f5a012c03881eb0e1207c400d805b00b100be4c4892f101e192c57781fb154200ba070c98711ce244a01ec11b094900c600183ff0f32203c32589810e5a109c09d8ae7094900be29785c0805b))) (q (q (ReplayFast.packedGroup 6 0x6aa0bbc20116f505d642488d5062622820a1c8490a820c6c44d4137924e0456396889c820f28244bf40f9854e075411f40e98a022632025c04b1305019e4c6898b0a021ddc0334061931a0e84032404b82ee12ac03089890da20a3c4a9818d02ee01844c48809031612ac0c2828f093e18bc0ba8bfd070a2fd4025898080c305dc083818d095601844c5881b0da2261407489810a6e19244638953109603e43fd84b90dfe102c5b140e9931a0e3403281bf005624fc1ca818b06b22f341288985046a08dc11884e909be0fb40a1823d0542189c37c4061831a04dc03081770956254c36887fb101d018603289850b1a012e4c2893f02ee041c0c584ab030a262c40d86d100961e5c105823d0c4e18744a589510f5e03a4407849f00c226140c683d712fe1cdc18b83fd0e221a7c2078b5080c321543e782250d3e076c09683fd022a0394030423d89561fec4074137820e26140c681bf12a6210c2cd8137005612ac0c681bf12a615840c5898b0ac6206a0dfc98d136627840324177919a041a09bc93f074a16ba076c0ed026e239a0a6c539022d041e4c5818d0956041c04d897f037e0bdc474823d029a0c144bf84ab108a11b20a6c177029a107c36d87b6829b041c0fd89850c962a84224817b0da205320bbc177115222ac5cf446d8cd609b444e44598eea1252215c651130a2a8429b84490b5108f6083809f07dd06fe0a781070dba05320bbc98d047a211c12f8461070905364bf809f09561c94313892712b623540a64107831612ac4bf866b124e10ac0df846d085605dc4c5818d0316116442f83531446041c19b446d93021944255817712fe19ac493898b031a062c42f83530dba288c19b80f30c1e27b446484130a721d0c2b8846d07a906fe0df8933108609b4474889b0dba150429e8245064d11b62c08132820f03cc0834459895625fc335826d108624cc0c6818b037e226c46a88e9140a15040838a2284db22a413641078266041c2dc442b895605dc4bf866b124e06344c68263070a10ac16a88e88857137c29e86d112b50bfe1e4898c85a3317427780f482ef12ac0c68185031625fc4c5866b124e0b4446a835302ee06fc004898d04d626cc128857f1312252c4058b27183a127c44e88470db105de4bf898b11aa0d4c0df817700ca24fc4c2858d128105de0bb898885a30534392862f125909b645583f2837f210c218417784da202c4c58985125a2c0c325825b13aa15243ba82a5017a053436c87b6829b0cbc17b83370dba232440783d5122e1d0c062871081ef10743154049809204ec08c40f58c96285a015c0f7131200ac5be4067931605341a8402b81ee019c015842b11c500ae25589a3037e25fc0c6802b01ee26243b7876b070a30ec0bb866b014a019c0c584ab048a03d420f823d04ce2eca0bbc54102ee277207bc4ab031a00ac0df874705a2062c4bf89a30842260c335847101ee0bfc1a9898a8753203c540434b8ae62602168c3a9031a00ac3a381bf031612ac4c5897f0cd611c44ee82d109d220ac5e542d185a206fc1d4818d00561d1c4bf89dd111222042a0866b08e217c451f8847108a019c0c584ab0d5620cc4d1810d018e107c11281fb069611bc3dd81d103b226143a285bb1792218a168c97f05a206340158747031606fc1d4882b08b21ae4450445993ba1504255824503d50b461d4818d00561d1c0df8067095622a44bf866b08e217c44bf84710cd60b421f8c0cb0e890ea61d483f0885725fc1f388e487e3019c5b743a98752063401587470d5a02d4055818b0956268c210898b07e2265442188a90b590f36421899e878b02d405587cf119204f21d4c18d005626341d280648697107c5098245113d0c2e325864685a32394415810d18a906fe2c6898481eb25fc2388989134606fc20f86a10f7a0f1435f406780ce16344c24067831a019c01580f513121d1c4bf81738cd611c40b940f581ea2df2136c62f148a0a3a07ac98b00ce062c255897f1346108420f826d0b4228cc0008a4d133a14f407a426d88e219ac49e8172829f26142c6892c81eb22ac236893d0ec620e40fd406780ce053c015818d0316260c42f898b08560d4c2c08337119209b4051870101ea14e44eb8107059b2604209857084db20a41f7414f805606341e683a31312260c42f86dd059a23aa033c02b00ce22ac05780a91262210c4ca83a9029e1f744c9406784da1ae4455802b031a260c03382d505a21b44466897f11d20e1456b893f1741019e414826d115600ac0c684ab00ce14d44c24067861614ec22c862f00cd0c2e4c688290d720c2c36e88eb1312019449f8899113623543ee88470ec60cbc0338409101e18cc28c82ea8617263435c8c3f11d221ac44c884700ca1b64475898884db02541a586b9115600ac0c6898304da0c2c39e85391262210c3f4426d814a00ac0c68977127e24c41c2826d131925de015898b045a1c0447486b9115606344508843079226321a5c34b131a00ac0c6818b030a20a43c086d1101e0f2424f473d8e7a25dc015818d131a0e94032497793121b4447547e990d61f74450473d805606341e4898c874726341d180648a4b14ec2924581827e16044c0472b83f600ec39545ad9142150412244078d3e0892015c9850056262a122c42111aa0bfa037c7fb14721fe2015c02b0b3626342cc85970c5e) (ReplayFast.packedGroup 6 0x192c4228a91097231621a3c4e905c210bc2cc853085c314dc47886ca85af227c288898d1316081c170809f14ee262412c82d7118e21244bf848f101e192c3688875116e0d1c478844906ca13bc3e74347918e14dc1a384130c9606cc38c8bd111fe0f5238cc6d50e3123fe227842e84ef1b543be827691e31e7c5b648eb8da225d244fcc15113e2cd458e828d0cf20b144258be515262cdc5ea8bf8913f243458d828c8fe312644e64511913e2dfc475889f12a62e7417e800b17aa2f8c33e859b0fe21e1c3c4897f163619ac14687c3121a14445fc83b4913f227c4868b1b051923ae4bf81c691cf260432489ce91cb210c61a48e3905e012a44fcc17173a0bf44258be515262cdc5ea8bf891372f5444746518cfa194244ccb37152519463288a9291030a3433c485192ce202c15286d916150ce6181833886272fac2a283129097002c5f2867c907b2f945fb88f090732fac005867f0cfa15145eb8be2853b0a744c047e9969e0bea26ec4dd168d1f4e6598cbb137101be407849d00dd10b6216899911a21d123e6c4a912fd1ef61ea864f0a751eee38987110d4a26f22a1c6630a8509ae3b9826a8f371b7410387fe8f2b262c1a981aa850b212414244478952254c223477b9312094460747719a0a242a38cc80f08261c622d5c5ab141a13923b7c83d1319038e67889890cc6038a3b5c9850236270239ec84318ba0894359ca271495070e42286b303861dea39bc3b502910fc61f8873a8e3721241974703930a114c588463d88261f12300c58d0cd61d7a2bbc9031305147643c8aea86331b443c3814a862b28bc4d2898c8027005c0078013131a0d841f64307927a2a7212bc6dd041a0f54381871b04ae129214ec9c30aed098634f86010f9a0ab44c442578dba08341ea83dd04ae1cc44ad897e84af1b7410683d507ba095c20e897e84af083436e83d513060d4c38d870307ba108410a8225000a1a7c55986010c7a26044648337060e0c6418a851d14b61c241308225000a1a7c36e820d07aa1c6c559898113060f7421083530c7a232419b851d0e12085452d831506320c1c1568257053a08544c183530dba083438d869f0c7a232419b8a5b07ba08b424b898d0dca261429781fb083e25fa130c98904de1f34130829c8a5b14b43e987258d3207ea14ec08305391c6e44588830e891c0e43d88730e8914a645585288c6335c46ba863088e720bc23946ff889e0ffa37cc49d13a91bde4c688ff14862a9a266c94309991afe297879489732604048808d118e102c25c46ad927e24c40324477930a196423b46a993d61e6a1a6c34d18311a261eb868783f215f401f803488c31cb43b184608abf157c585465197f22cda315c207188500de40780368c4b1e241e74617931202cc3518771025a08fa307c04b105e25fa305c6a3101223740e240ed81da260a024c049130116ee62b802c868b068c1a282548b5f1a1c344866d197d123658d828d14d22cb424645ad84a228bc05945a1905e1ad436c873a83c707e412f81e28aff1a7c53a457393160d6448d45139162144a2b1c98b0686125a159c64b08aa0aca28cc5fb090a146218ec6170639158624e88290e4914ee1ea8519963e245a28bcb73142514064c482a5016513a634f88a910d9139e52a874f081e243a26fca13075113260dd84c886e3261c60b88c106e112be35a84a089572e9459944a192fe128428b81fa893f0a945454495966e2a544608c14891b26145ea8ba306e21c6c0aa8c1488df262414989ae88db08140e7446391aa0bda07cc07b0b6d008e3bb82630c150086011802101f1112e0aa898e835f06bc0db89968863212442189b287db263438e83c88763189431387f687471aa434a86048637202c53d431397ee3032182ccb30a1e2ce2150c98d02aa0e8a122c4ad0ece2a1a11fc761175508f604689850c962a8422485350b5107564d282510b4d053e0a7898a830b0d8440d414f86c22332097c0a7025d052664f89a703a9040633384e681cb1154268404b809612ac3578b9f029d012e025884912fe05244c6898b061e0c3452683d7030a12ac08080e4825f02a457f410188961b44257823d13090396255802b1a0a012c0a4898b131a0c3c18683d7149a34bc1818d7f12fe36740bc88491ae203940a4898d005612ac682804b13160c3c18683d7149a0c0c424898516360a3433c82c5001624345f2867d12fe21445f08ac313122e8c54a83b507f233c427b8b051a5e37245ce89831b3a192c392862f0c661234080898b06b208040c683331302104c4b5410183aa298c11f89811712240c5ea82e881cb327c392880f0da204bc317863316160ffc20988c70d0203940808702847f192c29b83ff118e27d42248699020207ea097cb1b051a19e4162890d17ca25fc4288be11586002c33e868513120fe467884f7160a37245ce898313022e244818b2316a62a544d3812f17aa0ba211ec80b0c961e6422a88410e5a2b6c2528059139506360c6898a846f33c46828c9f0a1e329c66a8cbb15be118a0c5cd1116e105261f7898b009605244bf8849031612ac499866b124e10c413688d50286226c1d882450a7a13845cf83d508d61a7c4b7887f041a1d0a0edc3e701e907566b88cb30a1e32fc3458a3683971bdc3a24101901e0ffc3cf8651039614b40808525176a2f4a0c6c3590402)) (q (ReplayFast.packedGroup 6 0x204197457f8d9e15fa336c77f0cd91bb63b989088d532e344b887f0877f344434e8d270d82293c35440e38cc6038c69483bf075e1aa2372c6b507e10e3e1cc8393071d1ade1898bd717f11a4e4c5835905ed109e4c5820d041d039632580e486170c2c4c240df83f6284c35b89be801f003c38e80de808b0af40228309084d19b640788ea8be70dfc33581908be3151c4f845ef95f6151a261c7eb0902130c112414b81420244039814a8a871ddc3b9838481c7150c07145bf90220b6c3ff45b597ea00c44c0418b99e234142818a110fe2062a2bfc6990dc907be40c81ee8acb17c45ee85ee88bf2d341f4868e88b72e343f883e98cda32ea1a5c04103f10ca601d869303f50be6330864903910ac61d28263053d0a6e3b9831501d1099e4c088c7069508ce4c587010975084e2b28a9b173a144a0b1c1631309073657a8b9d1721058e2a289da829b19840a640e7844a1cb443740dd8d3e2aca05fc2a704fd01b64bf8b1b09ee1532035cb3312da0a32033caf512da189a00acb2f00d62722004c0bf1316210c4c6888d110e21244bf8213130e00243b180dd01ce0ac400a8067077201841f440679086260c25d898c802b212400a897f02c620bc44586dd1306210c4c68845108e256405f80090ec6039c3ff888315d6117c4c284971192256c37688dc802b260c4c5835305ed00264bf882f12fe00244c58883108e222c45888491086263410989870b7e22dc10080bf02ca1b5c23880150ab203044c08983092e0cf41a0879700da154c4c440159106211c44588b11092210c05f884512b2005c4c686d7111a084c4c38227110e10643cb80150e3a26144c389ff0b1a17cc2728b510b6a15fa00ac06100ce2622004c97f017e11c442488431106223405f897f0426261c445898b0b7e211c4588329065e0054113884512b205944c68887147e0e8412f82670e3e27444c2859513fe00243d785f30f2e08cc061845b025a073413042338dae261c20c81a916a2252c18b826080db07a41d082510536274417c823300da0a4a45bc4bb130522c604686d9138d0ca642488831116262c2df822703f21b5c17b820b138d084e05f898b108626344438883147e2124109846b017d084e3b182270b7e084c36e885f1305084e1d08213131a094412f8989066e232435189df005e260a109c38513661dbc4178595130a27fc23287af0426082c4ad421390be260a0b1c98b0652084c10a820d0dba210c05f888b110e220c424816307da26142ca897f13fe2bb23e3c981118e22da2dfc35313050ca6424885f13050a864ec85f6817f22c442482f712fe0a8442288470b7e256441786dd017e0c5440487fe817f1b74421898d110e222c4bf82a1108a211c4ac882f1162262c4468883109203a42ca898506521d8c05f841f130e1cec1dc8b74854325fc41788b110862634445888d110e220c424898900c216544c282a1108621244c68989130a01844bf882f1162262c445888d110e220c5ba898309761b741dc873b08421f1a150c987054205740ad85ef12d20aa417b82e90dba0fc42f3c48515b116fe45888431092179c458884905ee210c4bf888d110e26145ba898b109216fa2f3c9871316179c17b45bf842a084c4c6871d05fd02fe36d808d131a0e8405f898d0b2a05740aa815b0bde26142fe85fb07aa1d144a48982817f0e140328163062a262419b832f1192154c5e380bf07d104462898af48207040c08885be916f102c47345d58baa228a38bc6a310121c5a458c98b06a6260a44fc98508aa2c3a44cc6dd040220a41f8484b8826203c388483d97e62ee2146c28d15362e745c8409981320d8233dc67b131115de3128b250aee2e1a33dc6a3146a02ca328c67b0ca120e631a86370cfa0c4c44c405b908e016a230c09308c114662fe85188583220416047f199ae2b7a3b4ccd715c11a3e66b868e8e33335457045af94c616ba34dca63198119e64d385ae85fb0bf45f1400b85fa002a162c2c517c518de1628be48c6b0b1400545858b0a18d2313c5850c6d18962c28be08acb22c42b245a1916219e2146c28d0ac90e8e1d181fa8a5b14b4252452981421682215c08d0855096e12d898485d330f44c542cf859e0ba2292c7f1130d135e26b89848a232c544c444af841a26c21a6c8470a5108f61a6898a812b025411e43c9879226320bbc1771315128e25186248897112c4c3444397f62632101c443131501061018040887f023c4b9442595fa262a1a2c37f02ca13aa172c2e5068900860ee802087ef211c292414b8d9e052a1a3c7690d350b5e16b8b9d05f90b5e1a382d7182a0fdc5ea8bde87ef212c5f28a9315862cda1a3cb1b051a243216bc2d712c2012a16bc34705ae260430e86330a6e231c1a54347930614444c682d7031a1b444c58343009a18cc313834702b605744af83cb06c22c6418687c11402089c2108961095e10fa1a3c1a103362c6c1468679058a002c5ea8be30cfa06d418983f7121a22e2170c6d110120a9421242d785ae1274407843312fd0b5e4c182d717120e24162898b113e26040d0804d07ea0d0c103809f0a2226343ac8beb10720ccc5c48389058a0494165819b118220f41fb42d79316081c16b82e111960cc2170c2d712fe104c4c58207101e192c29b834713160b5c103853712fe192c22482e10ec62a4425c4347868e) (ReplayFast.packedGroup 6 0x1ad42fa85550b0232cc2358baf163607ec4408bed16322e241658633172218dc39440399312094420e8039061e1804396841f0b1a1fc446a87230e62030c0d583430432086c10f83cb045a24b4252852d044a046c00282610e1201e4140405b8d0a052444d8bb880731634185892d0f9e08943ee84d2806f0fbc39a86d1101e254c01b803906aa04a432140258b1a25fc4fb841f00b605c4325898904a21fc4368801d004a2124218876311d217dc04a87ef079e256a012c05b003a203c4bf8b9d001610744fb84f7131605c4659864b02f235c4287898907f233c46bf87f10842009448180b1193e04ec4a98d9d1b9205fc5ea8b8905960bf45fc867d0d0a1a2c07d80df02aa056424a848d182a2aa42928ca70d3a32ec11b8b310b4633e40868d1301c60d843a98721160a2c6c26e40df99e2143c0b88cb312fe2e74005898904a2262c02d87f1074a27dc20e801d101e009409d895317aa0bf433e80b1193e05fc1658bf90d0a1a2c07d8bdf171237246ce8903083e0fe41c58393072a037c128801d0c9606d4471875903361d5c0ce8aaf0c9a0b6417640df982a2cdc5548b8d0d3a2c6c5c8816702c608dc2d180df107e2ea209dc6d10c9617dc3ac87990eae232451387c11496256a058c98b00b625fc4078025120600743688b9d083a13dc0b88cb3074a143c4c4825107f233c43f8842106861f04139813b12a618cc6ce8071039637240bf8c15061a34145ea8b8905962c6c17e8bf917be2e443288b3702ce1a2c0b180fb07f61a445c68d1116e22cc465d8ca909ba2c1439080b106c21c74497413b803a192c2fb88e30eb224643cc87570d66249202dc58d13120944368880f12fe157c219894b083e132c1d2864b00b621244228763070a0e1c224842b18b2217415c898110b20f842e683fc80b725fc5ce8989101e2f5417e8d9d083a10cc0b8898b19e2192c012817f17120b2c5fc8bdf00b618cc60a8651166e143c659868b01f6240c368880f0abe2f546e48b9d1a5e35c41fc813b0da2203c585841d083e168c26d84df0f6604a4297834d148e172209dcd050d221b045af8a4f1a4e34445c681c107f5016e4c482510da2203c4bf855f17aa10843f8898b08661074012817f05962f7c5ce82fd17f22e24481800b0cfa37246ce8b0b083e34bc0b8864b07f233c427281b502aa238c4d98707124e144c02d81670e0a341409d873683832c6c5c8818782ce058a0bfc80f0826231c274842f0fc5009620e864b084226041668413118e0094274842f02c2061c5e8817f03820ae422489ee82e3203c325898b074a262412884210e721ccc1ac897f083e107400d82cd0e1a05c445b8a2913a1099e1128a4a81871804325898104ce104c46385370186031439685cb10d213a434c88a3080227ba2e5c5370c9621243b1871b05ee112436e89210b950b3632589810826231c29b82cd018a1604217869f1152218a217c64b13e610ba101c0a910dd01ae5d2806a8397080c46a81ca9117192c445475789d21d5c22787ce83b702d40ed49298842150409a477d927a24a406f45bb91aa0d643a2410d901e1b442738c3f0b761f3c297844f0572037c05e810c89b71b543be84da925314fc26a48bb8fba22ea065c0cb163d249e4a58951101e1274264488b8f3e222a46dc421027e006a3f1c0a9015e1f3a015c1550055120e45184828fb705d419945c98fd608921e3c113078e172a200c46b0be901ce0398b7e8447192c26980c911461ad420085c882770e944c48251093a1fc432584210b56190c13981b502aa00944a987db0fc623541c2804b189a01a4424819b124e14dc29a88db130225fc09d81ab0fc20f2c11281bd000a01e41114273874a2624128849d0fe2192c2d5864302aa254c1c5838504e6281c025427390920e944c482510c9610844948981123a0d8404381bd04e630dc0644929909214dc3f5872d118e21aa493c2510b82246c15e87c1037a0f2a48dc7eb00b100ae0da802b0335245e2cd895313751c162a28bb883971ae441481cb122e01c20f9c1f31251187e581861f0e09245e424864b040e0d0c3e083f10e8a1d2437d86fd0de221b4455872d089e10bc4bf490f841a1a4a486ccf11719120e241822492172cc43b44909893a254c33648ff8d462eaa478c6470f9d23be40388d68d530fec3544525994e1492475ca310c49190620f86408b7721ac0eb85c4828f346468d85bb05860aec0a348e7964a059a465c53f15b923064c0879f12f522e61c9838a81930c2c08a40c5819203142b845258d36116a014c8c70a6e149401487798ec61a6443446f3931a1de45f444c78826131c37948b78ec6191c08a488d97aa2bd202dc6b90f66284c0ba805a8fff1f743c6426784ce26022f1c98b0e721ccc1ac8c49113917862f185e1151912ce4c583030965099e29b82668d9f212436740e5862a200c3ff895304c62632063c0c7018a0392445c53718411fe6463884a8e5f212455e45b18d3a349c3608a4f0b611ca660a8b2a86ab254c1aa872f0e5223ba397c9530ff61fe439788ee910f28a406f45cf8a6a12922e6c98b02ae05641b584bf87962af2221c98d1086110a044c0891b3a12fa268c5cd0b9d04360bd84d1021a1ef22e7c5cf11461abc546405d80ba1c22441c0a9015e21be05d873c8fe319ac4bf414d857212f40a685c28d9f))))) (q (q (q (ReplayFast.packedGroup 6 0x2d3434882378da2203c2738dc919661274325858d046e2e4c03c826b12fd08de11b8009021a1d5a217cbd5030d101e39783dd0df61bc443643c7966a25fa1e1c4e90449062e0c588c712fe0ace2c68537093a192c61c8134854312741ff880f087e1124392883a8317062c4c6895305f9062e24e864b0b1a062c4a982a084e72624059845500f226da121c3150165062e2c6864b080e05e46b88dc9160a16845ce8ba5058e18dc4c089031712144c5928ac30c6a19f460a8b37076a063464f86791b3a262c1ac849d1a0a0acc1fc825112fe13dc59a8c390f32249c1398d7f078e0e940428bd50486061c58d8ca709ba1a6c22f85030d220f0c0c58d2e880f16ac335897e878f26040c68799093a30e42c685a1174a0b1c31b89031712144c5928ac30c6a19f459b83b5193e19e46ce8b95194e1a6c22f83c707f234142d08ba5058e18dc4c089031712144c5928ac30c6a19f459b83b5031a327c33c8b95194e1a6c22f869117d615144c583590316094c5ea8af4878f34bc17a845b19e21c9c5c9845900f207ea139c10d04e50ace407849d0c9626240598761172611544db8763160e0f1a0c5cd9d041a143415f818b056608920a2c905151e0512200c823100a1fea0edc48f015e076a0f1cd05080105ae1d2815902d6078a1a6c92b0fa20a1a188c62d05e60a3a05dc34d01760c441218b510a360aac49f89e48803196c1f48d1087fb341435e86911a220fe4677852487570eac03343e98e320fa43b443bf8b5e0c7407d83be87df0f54558822487db0144510431d99660fec18e4085810a0aac4e843d3986e302a0efcc4103be13aa1e7cca9197626e21b1c50f15e101fe4c48981009a01fa1aac8a30ac90d3605380a9062102ee05a80bb06210ca64c6859b12a61dfc49a85a6863b143c5c642ff821624a217ec98d1266110a17acd711a0a0fe45b042cd9ae234141fc8d110b610b2625f898a8127127c393809311fd0b1e5ed8212857f0bdc557884909d109ce00487ce828b2a140a2426b92ce1c9c0fd42618d760bd210fcc9f1706140c3b44185931605740c2421b879a130a10cc47500e5085640689e6838b05940e241cb9b921dc451e83b70c61071612882a713a1070e52781c19b9222ca0cec3030ca5060635c889882ff1a94237417b87f236746e4831c82e31f6c19841038c1e1c1a071c761074a1c9c351842112fe098c0718447083e0e140098aa103f60c341b0809d0a5e01e40de872d057a040c2e141618d461e5c46e88090d4609ac27d86d10f2e07120a4c7270c02107c4b3872d03f61d8c35f413b89f61b443cb85528097012c383413594ea248c3f58406813308344878099178104663b689e70a4100e65098038822718043e7410d9192125a077c4a503ae1712071c2150e41032e00584b30976125c36e88c9101e16343258647125a14ea063c76716b902c60b08224812b002c32584b30976125c40786dd1192032c00488f080c7018c017400b893a002a038c98d12621a32005c00b00e225fc20f80951032031c300872d00f20acc11286af01620b8204ac07112fe180420f800b1032031c428872d00f1020e152832880e3002c22a87f10c96038c005897f083e01c43938aa080e3002c4c5897f010629dc4c0841f0842111c009809500e20c3404e80df02b2021c30a8b030a0101c6325845505fe1ec458182b90e420fb4000807103f603bc30640958016262c4bf8819018e020c223809514ee260432586a304c60e9422a8adb0aea27543c7872d00e221245258bbd0f16016415f83e711861ba458080050d5e0cb43e5826112721c24469808507a5038e4c6859b12fe107c4a986430de6044c2d440df86c21c04390407180e20bfc3d8817b187e1b44243409583862c0c3204083801625fc20f89f71606127a03cc8470d7d00de0da81a10c1e05540cd400b801626344218c34804b24cc17d400b893a025401b897f083a0094300872d00f20f5411286af04c21a7c00289890016107c4fb898b04a2203c368851f11be16ec1fe898111922abc2a78215059221241b0822d0efa129414f811b01061c2204ac02512fe180420e8079044a1abc1ea800b1316081c04a4037804a25fc300841d00f2089435787f10016107c325858d08c2038c06f897f083a0094300872d00f20f5411286af04c21a7c0028989001627dc1288421006d038e05885f68187030c2694037927e0f544c58989101e1b4429d88df0a3e16ec4648981155e153c10a82c706c6050c1b0827f185200da06fc02512fe180420e807907aa0894357800b1316081c04a40c389d223243e040b18fde2afc5cb409593ee16343f8880f0da216ec5bd80c280f31fc4012897f083e1074300872d0b1a146c29a846b0ec6129202dc2df013a08345e0403994c207ea01bc13503020462005c6d1101e00942c687f1131625fc20f89f7083a002c424876308d617d424288a30d5e16ec197833711921462005c97f173a002c01286d1101e2c2c2c6841f0a2e34146ce8601083a10cc6b881790fe2192c01b8dc91a5e1514287898907f233c46bf805b12fe107401286010e5a203c4c585e30072255c29a84a480b7327c03c8c9f17d615145ce800b0cfe36743008dc913120fe4678873900b61074300872d0a6a129202dc53b118e2e2416583890c6e0c4c02d407989a6045445182250e66) (q (ReplayFast.packedGroup 6 0x27604e89891316008c4c68303074209444bf866b095207a404a8a2b02ca0a6411a885e813b008c4bf898d021a1b44404884f0c0200240c540878d4a122a018cb9517aa2f7a011cb8907122604011803100522f5416282d702f235c46bf8903182a341405480871a5e367458d828d17f22f7c59b80a1173a2e42043c97f0152263404383a51316008c018898904a20254103809c815326040c68030810f26344bf8023006202f460a8b890712262c4c08343131200a45ea82c506262cdc026813905ae0fe467881791ae235fc6e48d05010e34bc6ce83bf172a0b2c5ef4087895219ac2c6860113160d0c0148099012a081c515872f0f820594269808701521ebc08a893f1836098205ec18d130100c64c68095004625fc01880bd131233c464f898d074a09446bf882f0da20f740608989003a0272060cd2f0e9e1d243098b8907122f54162850f196605e46b88635182a3414165817a817b00c44bf866b0b1a18044c68095095220bc3688c4707ba1d3c3a5874d0e920f545a885551256014c4cc818f12f9027625486d1105e0f743a580530d8a1d243a6866b188e12144be87a501d628ac29e85550bd2063c26a80fd10920a1c47482ad07a5014e4a582148063008c6788c15193e2e241c48635131626244c6805317aa0b1433e847d0052260458d828d17f22cdc33c80fb074a25fc12884a9012a372433580311a5e20bc6238a2b0bd2179404e894b1b3a041c17a84d50a4a21242468064813b262c254866b145617942f48c47105e0d6410a810709aa212425b871f04160bda04cc34102d900c64c6825105e600c4009816b00b60c341e44053931a008c4c48029131626046788d9d00a634bc64f8c1505962e241c486350a8a2fac33f847d1b9218dc1898b370cf203ec17a8525172a2f545ef405384a200c416f8098804725fc4c58981131a00a4011834300a6025404e8727105e12a44c0804d0d4620243688a8b08660f743ba895112961bec3a786fd0e9223fc1f088dd044a0bac2298629029902764c0898b0d46008c103872f00a60d0c3e0898d012a25fc41784a914962ef4368873f12b620543a5809d042a1b12043c82f095219ac07586d107b9014e0118981031900f64248a4a80471a8c4bf898d1012008c41786d1007a02f46ce880900461b444bf84a9105e03944c68149074a1a8c0bc8d711afe305400e8d2f0596014c4248a4b012a0f7404383d4817b02f44248a4b0276025404340bd92962544368882f0d46163461f88e90e2e23744ad83e108a60ae4325409d88a6252c4a8880909521fbc5298551021e03fc08040878cd6266a029c50f1966327c5c483890c6a18dc33e847d0d1637244c6838517aa12345fc8b37135100f640480230da225fc254882f01ca1c9c0a486a3131626044c68029051e004c00e803d10920c34525809d027602f446a832100a6089c390803f1542049c3b54053814e262c18686d1074a202435183610e3a021c49780e300a60f4a05ec727101220bc25486d110061dd4147801d0d462abc5448a75175614bc06083d8807b1c9c404882f09521b444018775051e0074072898d074a1a8c4c58387070a0cc461f88e916f2237453a8bab12b614bc11388b1017a114c38e86bb039e00f413a8510827706ec46a895a804726340a483a510121a8c4c5835900461b7436a86d7155e23fc11f844d0eea18341288b848047262c1ac898d02920e9440486a312fe16340118951129601e44248bbd0276262c0a4898d074a01e4187857d046a08c4551413b837621fc2fe8465114e13e43df85510c8a152203cc359131a0bdc1dc806502c1008e2c6898d074a202425486a30052262c10a866503520c44011824d051e1004418811900f22aac11380c10276154c38a8361117e0c5c0438999069a0a7a126c98b06b21a8c2da820d121e02640dd836105be014c04382b082931a8c4bf898b13022634300866b12ce05244bf89670d46262c1ac824d0dba1b5436b8aaf175509364c5835912fe259c335858d0c02202425486a3130200a40dd820d058e25444a5824d027a2124525882f07aa1c541328849183a1afa132c49f0182106413242c7841a20242548432829320bc3688c47166a252c1268149140a212452583d507ba02520a4cc470da220bc335858d0d46255c2c58a4b02921e8a132c5ab0ade295a126c58d10121a8c4648ae90e2e23744278945044a1d8c3ae875b018216ac32289991256225a0ddc6a3155e0afc46e8c248367148443640ed849a0bcc38780ed04c9062e57b872d0f0902866e4898919e20fe421783be805300a44c6895305f900a61638029012a0ffc224844f093a280c463843f03161d8c05085970aae13a42938a731115062e29b849d118e10fc493877903f500a6163818b093a0ffc5018215089200a41ff8449118e1b4440786ff093a192c04a843f098e1d8c31186b503661f943a18bd107a900a626581bb0b1a00a2163c49d0c96203c22c818b196616845ce8ba5058e18dc4c089031712144c5928ac30c6a19f460a8b37076a143c34586d1131634141fc83c712a637246ce80951ae205e4493842f088e158c6bf8407101e192c22a86f90d4601e438589b70d9e21b2203ccf1077e34bc10387e7080d11664c48c2308aa2c1c139c98908aa203c1398511021e1cb2223c3f90a1e32cc6828c9f1552) (ReplayFast.packedGroup 6 0x1b9444e86210e821744410882d114a036c62088c50539030624e87630db2038a05ec5370c921b4425c80bc817712740148023131a09444d984750b1a002c36880e3017a02ec4bf40bd861612744638413101e212c340892103f6112429889e306c902a6054884312a600a407285a4815302a44c684b3018200a44c684750b1a032c29b8649090216a422480d1131a163401486490a6e16a422484810bf211d405480cb093a262c36e820113a6038c50281fb0ec61ad411180bd065d034661f8a7511821a540cc81ad1146103440d829d08c6036c3a040c18052263423a858d0152032c24e85370c92262c0b783430da22814071832f0b82120422485f903f61d8c35a8223017b1edc44e87410ffa20b43dc40a9931a032c24e80290542231c20986ff0da2203c2cb8557124221541fb82248127254c3248b6d0ab20862043c97f105e1282025c93305f61f7462e40298046262c4c085b30da225fc014808702de20bc054804b0046054c0a8895e8097012c04940a992fe26044c5808702de20bc1a18a050052254c2cd86d10b660bf43358095122a0f7439d86af01d5021e014895312fe260404382fc812703dc0ed82d104061ffa043c0870da2008c04a8155012620bc1ee80f700961d240ed873c8127021c01185b302061e5c61c82d0810f166c4c586d10c0224cc04383370126262c2cd8933010e008c2d98337067a0bdc36880a912a60bf404a893301de254c17e802302ba056c2b940a992a6300c4c481d505fa0254300820316fe19ac421860f0f2e0f1462e8c3903420264257819b037206c414980a90faa13844be80eb02ca03344e8871306ce05fa054c989037206c414987fb109a18b4352846f06ce0e4c4b18b8101520b8c11480d10689024e464809318b900a64bf89810da2008c4c6882f005226cc0aa8251062a012c05e40299302262c0148343131a03041288315131202042ad40c192fe260401480bb8cd616344c5816f0da220bc4c680950686281439d86af0e7e16cc05d802302b6057416440bb870a24fc3d780ea805326344bf8023017626cc1288029131102ee029898d012a25fc36885b30c02163433580c112a2041c06080bb12fe19ac4c58023131a02544c086d10b66183c3cb8693027a12dc1058341067a11e40dc81b102021dbc089839907c620443eb880905e213841cb898902ca0a4c51288248227262c01184b70d26082c3cb897f0cd6163430086d10ede24fc3d7853a820f20bc60e87a307ba0f5429a84a48203094418a860b131103064bf866b0b1a1804029898d012a1b442d981010182203a080c82f188e1e8c1ee8c1d07aa14d425240c18f2e25fc30086d10182262c011897f017616cc257843281832624351871711ba0f5205dcb89071218d42a28beb0cfe327c58d828d0c6e0c4c342897f0cd61634300898b0046263404a8dc90da216cc6828b051872192c27b880f0c4a03fc3968bf307f209445dc8bd50cf20eac5ac8ca70d36117c34881010f2e02ec08386331b3a233406087a71a5e03a4089876305ea259c486410792fe1b44466847a820326346ce82368183056c0ae80c081ff26241398c228183139c496853b0ae6030207ec227083e30140fc40ef8b1a20bc33580f716a21d241ee40e5893a166c3c487870fe21f0a071c55913f903063ee83ee817b096c24e862f14cd02a644988e081431abc3a4832c801f0c3c007409d993e32cc2878b8e8047008c4bf89531669024e41780f6810f23541ac89408053098c3bb8ad08047263401484b30b1a008c32489230a6e1fac1ea88c70da2212a014c58d00522634011864912fe12a429b8481012a19ac2eb8a2a80532634011897f00b6008c2c6897f0cd612a43d5894b12a219242d58559131a262c04a84750c0200a41ac88c70e3620bc60e84a10d3221b2014c0230a6e25fc40f80290b322a843b186ca8053008c014898d12fe14dc3248481105e1b44242809507b900a64bf8029131a008c53b8989131614dc463864909520d6404980871092014c33584750b5617dc04a855912a203bc36580a7094a07ec1a48964810f26341d28065096e055c0ac808714e9024e46385370c92165c2cc803b14ea1a64550879f09c61f1c20588db0af500a6011898d12fe00a402dc8c70b1a19ac300882f188e1b44029809507ba1e8c3a787ce8053024c5c38213131600a44c6897f0cd6008c2c6809d1312192425485f70b56155c2ac8093170e025402d8d2f1b3a33c460a8c9f0a8a2fac1c486350cfe11f46e4863706262cdc33c80fb05ea14945ca8bd517bd016e12884270fce016c00084a0813b008c4bf881f0cd6163432485ab1012259c368855703f61a5c2b485c711bd024e4c68095004611d4463897f0cd618042c68649095216ac21f85670ada1554368882f07aa1c4c34c84a080f3329c1824023931a262c4c0802300f20d0c24b407993162634011830317120e2431a8c151a0a327c04e8d71014234bc054897f01422634011810d092e024c4c5898d00460c0c04e83a100f1024e417800901262b2c047887b10e622c2054c98919e20fe4030848d02ae05645ea8ca7058a19f423e82e919660c14287868b01f61a443608d9d0396293c0f18aa9166e0b2c5fc40a1931a008c4c5809d04c6004c0b48232813b25fc4c68023013a20bc08686f50c02002404a87e3064d))) (q (q (ReplayFast.packedGroup 6 0x11c468289d10d220aac36081450d8e12ac071837106fa149408940fd905e256407e81fa833324f4682418f8bfa1d7c46c8a5c83070e541c5417f857a05ba0bdc1b9073d05be4c4829305c60a020b6cb1b110100b6016821282d709c41ef41698a7a0aa42ca894c82c3262c0ad815d12920c34344413b827625645b241278a16049a0acc98702ba056c4c582c907962a7c026830d140204ac02f4157930e05544da414d89220ea2093c0df024d05264aa88bd0ae1051e41984a7083e13ca08dcabb02f2046a0a0c98702b6283a09fc31d119d04661fd8ca707fa32ec3608b310d8e078c08c40d58d7220a4234402381aa008a094c73b02522a3209dc8c7034e2c64205872a82730ebc48f81c081b7036c3dd411b8d8e046a098c6a50ef500b64b684aa8007051c001802c824f03641be407f851a25b403f41238d22233c36081c28237038c6c9811b06f904660718a4f02320df208eca1d01b1046e27f80d88233287c06c4113919e2a9406c41079966143c345402d9a32346c01682c305760502045cd230115040e1db8d86820327ac36440ff9a2634a207ccd110d7903be31a867e81cb18d433e40e39b921b3206fcdc90ced03666e4867481af246c4c240d3861e037a029c01b00a5011e023898081a30a3447540cd921e262a065c251071d03060f78988811b02343e3408f811e22c205ec49901c5006610880188177021c2c240958b3e128a049c6a90639021e109862480ff0b04599407d90a6251203cc0fb0d3901de64f807880eb001403a8095065101d6002897f0952268a039c8330805018e419874280b7203c29d405990521b44193405382620fac2a0837f0bd901164c0841110e1010e29785c2806f25fc25481ea805307cc0a1402381b615c200acbeb0a8a20f2002c029000a262c18188491869001600a80051312166c014898b0dee0cd400a859b000a26243b987cd0c9624dc22a880b18461a845838239021e089429a85c0800b001400a809312fd0016002801512a60bf2002c029131600541c0836d1302008c00281a1050a00dc1a1807e806f00542cd80230052262c186830f07ae0e0c383897f0cd624545bf87890c0224cc0d0819b012a0e041b685b31092014c01b868700ee003403d8325180a02ec0b2834500e600ec4188823080a310406c88bf0f7500de41786d107ba1d24075400592fe00144bf85b3019600542cd866b122a1804014898b1092018c61c880f18ba1cb455784a50dba14bc03984090f790016011898b0b66192c1d28155005202541878849101e16b461c879901fe1cb402c84a50a6a089400280371302262c01183590c1e021419987090afa046c0de8415008900de41786d101820f7200ac98d0052005423a8095109200dc4bf84a90cd6010c02d80230052262c186830f07ae14dc324809510922fd4463818d0696262403a826902ba03e4300816509d61ed202dc82f095219ac20b8ac907ba03643d08a2b08d6311c29b86490b1a038c043852900b601f2054c29104f901f6468853710d611744628b4116a1016e49184810bae174c2ec84ed09aa22a41f34043802a25fc46382b2806f26342c680150052008c04a8475054225fc33580430052262c53b898904a2008c186830f07ae14dc324805b0952008c014898b061a0c3c1eb8095109200dc343815d00f9016e02d81550e0d010e42488c70a6e192402184a9087e19ac463853708220a7406b897d1062208c46385370c92034c2088633053a035c2c18965023214b2021c58d02690056011898b130216cc014898d012a0c34187897f0cd602a41a180bd07ae06845978015027e1554021818d1301010e4178043033604940918a9f05a61b741e5825f07ba01dc0758005008d02f6014898d12fe02a44248095130216cc05e404393020d0c0c1815d06de0f2c48e80430666049c1fa40cb8052212404a89810b6602f63cc8c390e5a1f3c0c688150dd62e9a054c97f0cd600a44c680951092032c011898101520684014898b131a0c3418783d712fe19ac2d98095109200dc343860104d2057403b80bb019a186c30e8b1914de20bc17080bc819b09a4116866b0b1a01f4297803b105e1d3c6028417131203343518ab6819720bc36880f707ba266c060c72d0b9e0f5205ecc05131101f602984a500fa22942db81650c0e20c40ef40bb8e5a1f3c2528059144e04743618266815300a44c5898d12fe1e642d98c390e5a192c2c6809510921f3c252853500c62abc36e80a917120e2431a8b05042618dc33e8c9f12fe13dc4c689811636189456186850a8a192c014884913161e642d98c390e5a129402c8bd50b0a2ee433c87cf0a6a018c55782250a5e03fc1878dc9041a15f4697822d01762e4c04140bb99e203ec1668525167a2d62054c82f15820f72031c80f10920cac06186d109ce0892014c98b01520d4c03189530052002405d809500c61f34014843f043102ee2218877188a232419b40a980c6002c01482190f9a10fa031c06314ee00a2031c98900521634011898d012a02a400483a10a6e192412880610902018c0ae885f05d21b74252848510e621ec3a040a9805202a453b8988815300a423a800b01522114060842a8153008c4c682510b1a26cc05d802908ea02f424e800b015214dc324898b090216a42608449065e23541ac86d909a6038c45181fb0d6a) (ReplayFast.packedGroup 6 0x55c4bf80410da220bc07b8001141e0dfc01c89330b2600940088b50807301d40008a0f06fe2624368897f105e03dc46381570a6e0252008c8d5057d000603a80410da225fc41780f7118e055c2ca80011266052c1c188e90fd2256c4b4807b011e21e44448c44800301044c5800102f235c4006850f00ea05b44c5815717d615140778c17193e11f4659868b19e203ec4c483f9130e2f541628313166e027434e815d02b6165402086d112fe20bc07b84bb1afe231c6ce8849061a0dac1b080c307ae0144451801106fe1d7c396822510da092c0984011930e056c1eb8595131209441fc8cf11692017c3308b8705720af4109837100ee33e456283af0d8e038c1be80d909fe364c55d8a4f123e34bc686895d05be02a4682400185ee0d5c29b8075130e16544c4825113160104368897f105e03dc463815705ee032c1a7800106fe06c40d68609072a004453a4001808201d44c388e902f235c40068cf1182e055c0b68bd5058a0c4c59b809d0b2a2624368897f105e12ec6bf850f17d615140778c9f08fa32cc34580fb07f2367405b8075130e26240658041131623a40bc8d71001a33c460b815702da2f541628313166e027412886d1097635fc2878beb0a8a03bc64f847d19661a2c07d8d9d12fe11942fe80bf00ea055c2fe897f08ca00344c4898700821b4425d8d7f0a1e05b45f5854501de305c64f847d19661a2c67880fb07f236740cf88351692027c25680011a5e048c68286b9127a2b5c5b58038817f02fc0d283950132161c5a48609170e027c2568b1b000224fc1468d2f16d60dc408c86b915ae00e205fc97f1316165402082f7069e14dc4c482510da220bc07b88c7002229d205bc95b0bf605a4682812311b234bc04f858681530a2c13f404180ea055c4bf86dd0082283c1bf80b70b261d7c41780f7015102de03a8041141e0dfc36e898902ae25fc29b88c7105e03dc04a40a9918e317204ac093001a262412880751316231c29b80e91afe35c45078157193e32cc6ce897f14ea1a6458b8147173a341405b40938ebe024c42487ce8127019449f8a750d3e2d4203dc93308ca02542fe8b6b03f5010636e897f105e03dc46385370b2a04d432c40118d4a1a7c45184b102dd003603a898b130e25fc0088a0f06fe06e40d8800d00820d64100881b031a0d845578333019e212404b82690a6e0cfc0e482f900f614cc53e870301ce0af43da80c50b6e0d140b28a0b0291003653b800c80f72624173829300f60a043528864801b25fc03a898713160044507837f02ae024c2c9875f122a0f940d881b91312094417380a91316052c49984b3017e262c4e98205041223545028c4d06c20f5c116800d173203f205fc8430dba24cc41783cd13e210741ee88af01d6059425689590c2a27ea054c0cf01520c34187836d07ae07240d2865d052630ca054c8431316262429b82e704a230fc1988c4518560cfc45288a70d4a0a4c237828107260af44cb816b11f1024e53b88c700ea261c4c58093019e004405f830d061e0f5c0e481a51312094429b8a0f036206e405483930cba29d415e86a502dd02a603a89871316024c0088a0f017e0c3418783d7039206944c5830d061e0f5c4c48251036206e4054898b02560ccc19d822108dd02a6341836100f602a400640cf93160cec60940bf812626240088075130e262c1288537141e06c40dc838d065e30fc0658395069e29d4352816f057a2c3a049c989002201d44c3898b04a205e46b882e707f233c46598a0f163612cc6bf81571b3a05b44bf8c170dba082410382051a5e02fc424830f06c20f5c571822d00f62f540068b87058a0594146831310722f7c59b87510d162e5407d80930246341435c893d028e0a544a682810a7e1e7205fc98b040e34bc4e986dd1312004403a898704a205e46b8853705ce0fe4678897f105e32cc50781b103720dfc2598d7f02ae36740b68c17071a0e1419780cb140a0e541a78125173a2f54326875105262ebc25582c510722fe45ef868b166e2e5407d80930246341435c818102d2051c56e82970e8a14fc1248a1306020c1c06781d90d56089445184ad02120be42114011931601d44c3815b02ba0f2c0088041030900464bf8075130e262c417815d02b60f2c2ca815714ee1b444c480f704a2004446385370b2a210c49983830da631144c9896911d21bc428e401180220dfc0dc81b10ebe06b40d388490c120cbc19888e901960e541a7822102fe02fa0d3c8c70f9d004603a8987131605740ad8a77131209444bf882f0da203dc1e588c70a6e16540d4884900ea261c4c58a77131209444bf882f0da203dc46385370b2a069c0088b490cc204d20d4c98b066223a409a822114ea19843788b4903522baa0d6c595127e0dcc47482fa83531aec23641a782ba056c1e5836f06c2074c23688e90d760de43788aea8337026c108803482f720ac538416988e224f40b44145929e149206ac93d01a902fe25e8a1b0bcd02e61af817a816f01d40b6854517d603bc60b847d02f226241fc8cf117aa0b143a883130d162cdc07d8aa90d222e3446783af0d8e038c1be80d909fe364c55d891f1a1a33e45988cbb194e2e545ef8b1b00d502a6054838a809f1d7c027882f12b207ec235851b128e15e2034c98904a20dfc52e8069016e02e405f4113931209441fc8cf102ca)) (q (ReplayFast.packedGroup 6 0x1a4c0b0813d0416283c0e488c910120f5c3518b2914ea14e42dc8121023d00c603a8c1702da00045c4898116360a344c381a1089620e431b8313166e009464f86791b3a262c00c8cb30a1e2aa45a68809006201d4000802512fe20bc07b80191012143c60b816d1712260458d828d130e068422588390c6e0c4c59b8c9f0cf232cc5548b4d1b3a16542468d710d4605e401c8009021a21b403e887710fa25a201ccd7f0072006403a80010d4616544c58981130e0684225897f013e148c0c78c3f11d2237445a40399a5e04643b3816901aa1572018cb3b039234bc12280f1053635fc6b8817902322e545ea8bde804b262c4c38025130100460088986805f20bc2488b9a80331b4400c402582b22cbc5078125065d006600c884900ea261c0008981034225fc4c5815706060c341878d7f1ae22d241eb8ae314ba05e42ca815d02c21d7c287882f006203dc697852301a604ac55787ce803326241288075130e00044c081a112fe112c012802f012e12b400c89330b26210c01c80b9078a262c349857302c204f404c835902822b941c8833d06fe0e4c44982e305262d44178817b05462e040ee822f04520594180805d00a500e6000898100ea261c0128019108600bc04b898904a206841ce839906ee0d9c5078ae5131615cc09e80990f2e0cf4237829305c61a9413f8865015a14e45a581210b71006603a898713120094000898104a200e46788075182e05b40008b8913022c6c1468637130e06842258313166e20e44c48bd517be2e542d780fb005e05e46b880cb013e34bc01284ad012e00646bf83f9073a262c6ce86930ae605840c6813d013205045728c9f067a0d6c1bf852505260b8c17881231a0a08ac5ff86aa807305841c2402f80ea261c0128001130206840b081c8804b01d40008981130e068422580191afe25fc287802f013e34bc41780f7004a164c6b881790062283c1bf80358ebe012a018cd9d19e201d460b816d00022e244c08b1b051a18dc4c381a108960c4c59b8839020e03ec659898907f2240c246815917aa0c7403b8c9f0d3a33e401a86c1158a1b1c5ad402580ea261c04f8d2f19e2305c0b680011712260458d828d0c6e06842258313166e20e408380fb0a8a2fac6bf898907f2240c5ea8bdf172a0c7434e8d7102f21b043638d9d01c60df406c8b9d09fe2e446c98af51576094c5278ca90fa60092017c075000226044c381a1089600646bf897f03922974417859517aa1d7c07b804b19e201d460b816d00022e244c08b1b051a18dc4c381a108960c4c59b8839020e03ec4c483f9091a0c7434e83a70a1e32cc4818d711b3a056464f807719f22b1401a8138803301d44c383a100320d740f48031005e025c174402f801203cc0178acd063d00d62a28beb0cc618fc0e68252806301d44c38001130200640d08161039100664bf8075130e006404f882f01ee026c00089810342112c6b88009021a13a43f187cf114600c44998593063225a403d88951122023a018c97f00ea00044c089870342112c2328247001205e46788cb30a1e305c0b68b8916360a3441c868b01f618dc1898b370a8a2fac69783a1131209441fc89030ede00c45ea831d0d3a1b045ce8b9115ea094c65487d319f22b145278101006a079c4c489810342013412781d3043a085c02489ab022e011c153853903fa22b425240358ea6198c5208d750206364c0938d910dbe0ef432a8d05029a0f9c22787ad0911006603a8987000226040ca81b506fe06844bf81c90b2a1d7c41780f7001204343e7401187ae064a006c82f09220fca000ca770da201d44c3898b0022283c1bf898904a200340ab897f0032164c3af800110920c34187836d0da62b8c1eb8a270a6e072417c87cf0cba104415e80db0ae1000603a8001027a23244bf8011141e0dfc0ab80190b261d7c0068289122a0f541f280350822107438888050a6e210c21b84a4806b000403a813d119225fc0088a0f06fe055c2c9875f18b9006603a8987131600445078b1b06fe00044c484af1a5e09441fc8cf106b205b40ab8beb0a8a03bc60b800d193e11f46ce897f01d235c46bf81790a6e231c01a898b0002082c1088075130e00444c48251118e14dc0bc80e91afe35c45078b1b06fe12bc69783f919e205b40ab8beb0a8a03bc60b800d193e11f46ce897f105e00e4187836115c60f5c1168b8717aa0be430a828d058a00640b28bf917be052459b8b95012619e4292858f01f6048c3958d04807325fc4c58075130e0004008898904a2231c29b817901d235fc6b88a0f06fe12bc69783f919e205b40ab8c17001a327c6ce806517aa24fc53a869900322c5c3af87af00b500d610782f7061a2b8c1eb8b8717aa072417c828d058a2fe45ef8b37172a19e429280fb024634144158471127a09dc0a4894d012614fc2c8813a804b33e4562401997d61514077847d058a0c4c59b867901f62c6c0a38b9d1a0a01ac0a2812280231b444bf80751316055c00089890b2a261c006835902ba056c2be82bf12920dcc0c2809b0032015c1b5803500d20044678816d17d615140778c17193e11f45ea82c506262cdc33c80fb0ebe05e41138d7107060ba46bf88c702c22e1c2578d2f07f236741e88699009e084c29f8371173a14940898123033217aa008c75f16a2089449e824b038a146a000ca7700ea) (ReplayFast.packedGroup 6 0x35fc6ce80131a5e34146b8897f09ee2c6c03f863701262cdc33c8047172a329c34d845f0246261460b8b1b160a25fc27b807f0b4218dc0498b370a8a2fac64f8ca70a4a1a6c678821f14ee094c5c48bd50c4d011e5ea8bde807b26144c5801d1afe36740098d2f12fe124461c84f71636261c60b8c9f160a16844c48cef016629dc35187771712084c0438637158603943428b370cf203ec01e8b950862292c4c18491010500f64c486a319de05e46828d71193e1494023812301d600f40af401d860603a40308242802726144bf84911872203c4c3898b00221fbc3f387f304c602cc06a801d01b60f241d2801308620c340c18a4d03220c240db87e10e5a1f3c2528aaf0a6a235406088b481ab260c0088c171a0a262c13180e9130a1fbc05983f917aa36745f58099172a15142d082c515862cdc64f8ca70d36014423e867908be1a440bc8d7f1ae2025a060c23d01aa2f02055c20d06b2233455788490f9d025e4bf84f71636341464f8b05173a01b41298b8303c60ebc36380e306fa036427f8d93157603c43aa8cf90646025c678409b927a1a7c523812d0a7e221a04bc4c51711012e4218593126617c2008c04b0022071c4bf408b8da2203c273809f0a8e27c43ee805a8023012c4c280111306242400240738d72192c4bf81db106601ec03983dd11aa1b7405582bf044900fe05380b5007d00460258985110626144c18987131625fc00889910cc2244c05280a306c201aa03dc74907aa0f9c50b406b8926203c3f080968023012c4c28039009625fc035801080bf164c4998b4f122900e62c9892c80232614060804b17d6143c6598c17193e2c142d08983173a00b431b80e508fa1a2c1898b3715522d3458d897f09ee013c2bb8b9500ee329c1fe81e3007235fc682897f09ee36742a28b9d1306305c6b8809b002205e41d783f919e21b1c67c80f11a1a2aec6c988fd00f635d404586550ea6094c5ea806c8073260c24b88c90dea2614025859300be016a012cd75077a040c36f8039004a365447e405f8a8e1984184805f032d026e4c484550135012e02580f30ac226140028982815702ac4bf8369091e2104333866f103a1b9c40b86e303650426396822502ea0afa079c9851306012c06080f313160424005811280fb35c403e41138b1a192c491830b00b1042632589830dea00242c686ef09761f8c2a382570fb214ea07ec9830b422e740168bd517bd03ce4c2804b000a260a049cbd517f1012e025880f0da210d44bf404b982e261c0258981006a260c4c482590126145405180a513160e9444240938182260401a898919e232cc2878c9f160a16845c382130c6e039423e868b01f62c6c4c280d115862cdc04e80a912fe02dc32c8d71172a01dc67c80ad075e3674079804901e220cc49e84710d72203c368849110ea09dc3c0809316ca04a442485f305aa23a2079c98b006a262412c80e88097012c4c580fd009626245ea80990b420b146ce8cf11ae2305c060850f1966261464f8beb0a8a03bc23e868b01f603cc4c5804b1312096407440f386262cdc04e80a9172a01dc67c80ad075e01244c18b9d1206013c57a82530ea6198c07940fd9312261c12c89b300260c345e1898281e70fe448f40f19a0a0fe4483404b931603c4060804b12fe12440f840f1930e098c4d98013061a2f0c4c1404b931636744bf826301d22c1401a8b8909ee34142878cb3182e327c2d082130c6e039423e868b0d6e2cdc5548b4d17d635c44c18b9d12062c6c15b8639194e01dc1fe87530095020e4b3898708aa263c33082b5184623e41f3852f010500566ce8c9f17d616842a280ef042618dc35b868513062e7448180050a262c9460b8015172a35c433c8ca70d36117c1fe86c10092293c0f18a11111a094a075c7970c2d03064bf80c1101e124421940e78d8233e402480ad149d034e4cb835b01a5035616c80d481b70e4c1cd838a81ab06bc5a1899681a70b740d182548197103c42a87fd0c9d030e31e82248183262c4078985130625fc2138359041a2cd417b8aaf10920c34526849118720c243f087ce817f28a439540b9889210f205bc979130102c633183b2815b0fe456240a987f21a7203ec8cf123e01f204fc8ab10c1026e4c48773018102664bf84f716362c145ef807f1305025e36882d5187e016a04aca790dc209ba049c981118e104c31e8bb508fe1cb434f80b109a9012e0f1804a80fb0ebc024407b9afe05e44884075888210ec222406d960a2c6c027806680d7124433640698dba217a02fc37f0a9501762788b3e80a71e2443a4051858a0392027cb0500d901366ba8103004a038c1be81790239012e1d78755009335fc08d4047993e32cc28781191b1a22b46c74041879e33e201fc97f044a314c23384931432115a01ccd750dbe05e46c840358d46231c5f3403199660d8a012c1790201006627784ce8023210c2c989330dd9000636880251092006403a8987000226044bf898b02ae0c34187801107ae089c01f819b006220bc13580f70e5a1afa018c987031e16541bd4011861a0c3c00840258da201d400080251302261c0d0844b003225fc0188593101200d40b0813d141e23241bf884f0ebe317201ac01900ea00044c080310ee6261c0d0844b0b2620244bf882f01e203dc52e8034806301d4000898b0032261c4c081a10062)))) (q (q (q (ReplayFast.packedGroup 6 0x261c008804d02ba056c174809300750056697812d012602fc00a404d808e261201dc985006e261c4c18359002205740ad857d155e1a8c53a852f0076053c06682271092221a01dc985006e261c4c18359002205740ad857d155e1a8c53a852f02f235fc6b88c170b422e7401686370d6e2cdc1b88c9f194e1a6c072847d0cf2117c5ea854517d60ff409685011b3a025a01bc037131500e64c4807b015233c467c80f1078234145358d71009900de04a8057130e020c4c28011006e1b7410683b900de00e402b80950106260c01b86dd00220ee44c3849d130a192c40780cb06160434004803b078500e601d8038806f020c4c18351130a015c4c3800b012a25fc4158036812b015c4c28987000a260a02bc083012a00440ad815d0afa260c1ac8aaf130a0554051884906060d8404d8057127a02844bf40a3802205740ad857d0d26260a050c985002216542488c3908e20d5204ac083002226241fc8d05130a05542d08bd5058a0c4c6788c9f012a2e1c1098983092a001460b8371194e149464f85a100222f54028898502aa0b141898685170e084c24a867901f61a444c1854502b605742be8beb1b3a0d4440d838300fa343467c8a1100da094a04ac9890106024c6b8801107f2341464f85a117aa01444c28155058a0c4c342854517d633c44c18b9d000a00b460b8371092a329c33c869b01f61a440bc80950022056c0ae857d06a102566bf8d9d012d024e008815d02b60e0c2be86931305021e4c6884314a1020e023898480f734141fc88ce80eb2c144bf8b1b09ee189a036cb9d130625fc27b806c80e7240c088406b89e225f2031c07b00c50046008898480cf01d40fd4061892225fa02ec49112fd0046008898d108630d2027c98d038e25fa023c98d11c9004e02e897e8023261400880130c961634491403b8b1a24f40b9897e8023004c0088985009e018401cc93d101e28344a8894b0992260c005806b0c9628a4506880f007221243b186d10f2e1024023403980ce00ec4c18a29127a262c40782250d3e00e452386b10dba14fc30284090f7901ae02c86d110521ae407a810f0bfa142428382870859011e490804680cf076c4bf403b9452203c50689511296132432580cb007614bc2524061930a013c33d80110026254c4c5830300c1013e0098985000a260a01ec6b90c9625fc419807b1306002c031840300e61b7442488e880730d6415f401380222614009803911e623dc29a84a5031205f44fc85c28073004c01c81c712fd00e64c28039131625fc4c389831322244c33080a501460d840354039930a00f40098038808f1f1442a8224807b2614008801311ea25fc55f88ed11e623dc00e803d101e124401d88410a5e1cb4252403d901e26144bf803d0922210201ec9850022004c47b88ed12fe007447988f5007a10243de403d844a2afc35381fb0a5e22a4252401d90b60dfc2f74019889e0062009c985101e004c4c08659003a261c4638537161a20dc501863d131206fc42487b4803b261440780131302104c32c80b9009e262c023898312fe11c401e83030da21d1c340801c807b262c0098981008e305c64f8b050b422e1c109863701ca11f44c28313166e19e44bf84c519e203ec5ce8b1b01a22e5429280a9194e124461c8a03101e196431e804f08e220ac20980b9002202dc6ce8983118e35c45f58987127a09dc5b285f309b200f469786c10092293c0568cf9142213f44828bf10836028201ec7f3014a028c16a803d0ad60d84231404f9316004c4c08047002226146ce8b9d182e2e1c682825107f203a44078c9f160a1684109863701ca11f41898b370cf229dc67880fb0d2205e46bf88c71ae22fac209865912fe2c6c24880d10c7a2e546538525024601f46978d0d0fe633e44908a1117e213f2023c011130a262405987ed106d00f605280a3029d00762488c39101e002408684e911462dac0fd8409099a13bc3e740139306305c64f8b050b422614009867b131600f45ea805108fa0b1404c8ac3166e19e4128898713660c34187801d086225fc6b88491187213dc58d880f120626445e186611a5e1f8439687cf1b3a12944638535171202545568cf1030e03ec2928ca701521b040248a4f015a33e45088b9d09b900f600989851316007433d83f91ae225fc27b8b1b182e327c58285a117d615140778983173a11f4481807f0c6e024c0238b37172a19e4653869b08be013c5c18083193e261460b898b12fe2c6c2488c39003a004c33d8b0509ee260c03f8047172a329c5f58b9d009e2e0c2a285a101de11f431b8093166e19e434d845f1ae20d64033898712fe260c4158491187202ac4668427007a20fa033cd2f1b3a019c5148491101e1d9c53c86a317de1b74228884710fd019e678852500cd020e10f8753196602a467d850f015a0ebc6ce8049123e198c6788a7717122f541d640678152039a027c04f0a8a25fc27b8b1b182e2c141298bd500cd00f61868a4d0be5004e4c18c17193e2c142d0803d1316020c5ea805108fa0b1404c8ac3166e19e41288987130a007421883f902f235fc6ce80131a5e34146b8897f092230e44078903132219843f0872d0f9e12944638535171208945568187194e1a6c22f81230a4a33c4050879308e5020e4c18c17193e26142a28b050b422fac077847d007a0fe44c5801d02f2) (ReplayFast.packedGroup 6 0x1040788abb00d20df403180d88123262c4c08009068626144c18005130e0ce46bf87c10e5e0234172825102f235c460b8b050b422f541628b8904262fe459b8651020e32cc02e8ae501220c34187897f163613dc41780bb02c6004c1fd804d011633c418e807b035600bc006804b0716016c1c98d2f0c9a0b6c04940958012260455e4093949a0bb2017c97f0ce624ec584400d92fe20bc26989850cc2197c0cb837f04da00340178b090a6a15542ee892b10d607b4563408b89a626144bf882f0026228c22a808a81232af4004408d82f235c44c28983000a305c58285a117aa0b145c4821317f22cdc32881071316261c6828009131233bc048820704120814697836f00ba02343b9829b0a8635fc424897f163613dc41780bb02c6004c18e804f00b6233c68d815f0f22292a048c983131600244c083430f821cbc19c84d3130a262422a805d12fe20bc00988a3011502364c4880b13160024315897e8117010c36d841f12fa1cfc27a84ef07ce062c4f8853503ca24ec49586570845022604188f711f61b6c40040838296167203fc98b00120dcc0ae815b07962a4203ec8e702c5013668283f9009901164c0880f008a030a011c981004603142068588809b143c026406f99662c84037404388aa1c9c1358b170085007e11283e7003d01de2c98a15132501ce29b865910d61ed4396840d09990106659804080a702c45a2806300a60df40448d911ae2240201fc0af007d01be287890a80630fe4018405b949e0f04363805b06fa2aec03180d8802307dc0fa8010805b1684016898280d3364c06f40679b2608ea031cd9317b1017e654869a80b7367407140539b3a19c2027c0fb01f101365a6869080631a3c34e4007800e00c2017c02f12fd0036006897e807300e44c2401781220232007c017001d00de0138b9d0a9a15dc01b898280930ed4083403b8ca2041a01bc16712da02ea01aca1310521b643fb402780fe260a012c6590826203c05c40119272209c2de4009802200242ca892c802b24f404f4009930600940048985001625fc36880148013009401a898d004e260c004810d09d21fc41b44035804e24240124015802a009c35c8985004a192c2478062804f261401280051305009600880250b2a24b2012c035002226142ca80250da200ea012c6d119e201241ea803719e200544c28011130e013c0aa8c1717aa02645ca807719f225fc27b804907aa013401a880f0ff2139c5c48027004900de01b898080772064273803a8093013400a8011009e261401a8595014e02d401c8027096a19644c08b89091a01dc67c8025802a143c6598c17193e2c142d089870022013c5ea805108fa1a2c4c28155058a0c4c59b8aa9169a00d433d809d015235c405683af1b3a15145f5815b02ba2c6c0128323130634bc3318233123e0122026c035002a00440278383130e26140aa859500a61b4402640538afe24d422785fd0072215c2e1866106fe14bc2c3849300ce25fc41984ef15e50136407882900b6139c45d4039889e2682012c015182e26140088987009e055458285a117aa0b141898b37013a00d433d80ad149e143c6598c9f00a211f43458aa9169a02a46b886c10a8a2fac4bf8b1b09ee260c5ce8323120614140588024806b2614008804d130219642ca8923009a260400a80351312327c6598c17130a00444c3804f02aa16845ea82c506262cdc5548b8704260dc403b8ca703c633c467c80f11306143c028847d0d162d341fe8d71075e0fa40298d9d00720122026c04d130e367402980150a1e32cc60b8c9f0b4200440278bd500a211f4345898502aa0b141898b3715522d342ca8d71006a1234653807707fa078c1d7806900be260a034cd2f149e01244c186d10d46115440c898b092e04343d485190b8614bc152863b12fd017e60b89850022261c02781550b422f541628313166e00542878cb3193e014423e868b15522d340268035091a0ff46b88077194e078c1d78b891b3a014c682854517d6056c0ae823300921d543a9805704a5013602680110b2a24b2026c9831a0a00542878cb3182e327c2d089870022013c5ea805108fa1a2c4c28155058a0c4c59b8aa9169a26241fc869119e202746ce8053007201f46868cf900ee03f45ca40399b3a262c0ad815d0b2a08cc181810d00d234bc407804d007214642278077097a123202bc983173a01ca00fc44f16aa007a029c98b00be2614027805311ea00444c381550b2a24b40a588f311da0e0c0ad815d12fe071c55f8701187e13a43f3808b009a27e402b405f930e0044027815b02ba25fc0e382331305014e4c580150da2203c027814b0022261c0aa89330706056c0ae89850b2a25fc0e3805f092220bc0298701108223a43c680b5089e015e21c8968809f011c4c2404d8da2016a01bc6d10ff1005600a8011130a00dc4c086590b2a135a00ac04d006e261400a8b930c96115440c80110b2a1274583861e809b261400a80051305005600a898a807711543b280c6802b00444c3801502aa013c01b86a3130a00440aa898d02a605442be89c513060d644218aaf15aa214c01d80370d46261422a8819002216543fa83db025a1404177893f018e03b201dc037002205544c685950ee6316a00ac011130e01340ae815b0afa260c1ac8985006e1a8c44f8aaf17120ba453a852f002a)) (q (ReplayFast.packedGroup 6 0x24b429b803909061cb435787c902e100164c28005008d00464c5800906861f02006cbc3038d001600689850cb200442ca84d719e2341402183f91306001460b85a117aa0b140278b87042619445fc8b3706e216bc600898702aa15144c5800902ba056c1e58beb02f235c403a825300be00841208b8d00f612cc40d8d7f061a0e0c0ff806e804326144c18005130e00440aa8545182e2fac0278b8717aa01d4129897f0922003432c859509ae33c4682804307f2168416282130ca22fe459b83710b5e30044c5800902ba056c1e5853702f235c418e8041105e01ec0788013075e04042598d7f1576018c033837d01b20e0c61f80768023262c4c18985000a261c02e8c17160a16845ea82c5009e2e1c1098bf9166e194402183f9001a14dc0bc8d710cb23414004897f163613dc05d8545113e276c67885af180200441208201118e12cc40d820f1afe212418681ff1a5e012c4c58985130600144c380090022080440d8849001a231c027804304a214dc32c83a5010a2c3c435844f115a1cb43da802100460152025cbeb00ea094c02f8b8d00f6016c2c98c2b06da16a43f586a5057a01cc4088278802326144c18005182e2c142d08bd5058a013c5c382130ca22fe459b8b1b12fe13dc05d854513b616bc682804307f2003444f8cf11802017429b81791ae21964004831d105e01ec00983af096635fc36380111306262c4c28005130e0024006804304a2013c2598d7f00ba25fc4178013113e33c460b8b050b422f541628b8704262fe459b8b1b09ee02ec2a289db063a01ec32885af1a0a0fe460081791ae210c4587844f0e5a012c1038d2f00c9012e4c58985130600144c3804304a210c4004805d12fe20bc009800d161e113c39687c9009e12cc6bf889f19e2305c58285a117aa0b145c3821317f22cdc58d84f7017615144ed831d00f619442d78d0507f230040bc8d710cb201a43e0830d061e012c03f401197d601d4129804101e22aec031806706fa03642c9804b125a210c03b84770fd6234c4688225118a17fc46b85d515660744403801080ff2f0c037cd2f00b501a64bf8985130600144c3804304a210c402e800d0a6e06fc61f8af903ae0f9c501404f8012260c0c68983130a0014006897f113e33c4682804307f2305c58285a117aa0b1458d84f7004e19445fc8b37009e0dc42d78c010012262c4c3815d02b60f2c397819d1afe19642ca803909220d0c12881791ae20c7441787c100f6004c02584d300b6228c1128abd1a5e0ae4125830d06c20dac52682bd07d9013e4c18985000a00344bf889f19e2305c58285a117aa0b1458d84f7004e2fe459b849100860fe40bc8d710cb2262c68280090a8a013c36e8207040234bc01d882f1802004c2598d7f00d2260c4c58985000a261c004800d0086013c2598d7f040225fc248882f0026227c6788d0507f2305c58285a117aa0b1458d84f7004e2fe401d8c01040e34bc2a28b3704a205e46b88431006e2c3c4ed844f063a1cb403d806480d32fac44789db063a01ec02d85930096157c23b88d311a2204c477406580b624cc2c984d50ba611da027c983001206344c18985000a00344bf889f19e2341402183f9182e2c142d08bd5058a2c6c27b80270ca22fe459b854504a2013c5f5888f13b616bc600898b00120d0c4c383391afe2b9424882e502f235c432c831d105e1f0403d80130096033c55e81ab00b60c3418783571a5e0b6c52682ed07c622e4069404f8012262c3978343067225fc2488985161e113c0d588d5105e134c00988a313e2177c23b404d930a00241b68089181209f2021c00d130a29dc4c4400d930600244c0818d001226144c18005182e16845ea82c51712084c3288bf9166e00341d2854517d6223c4ed85af008601d4129805f009a05e46b883a11afe26044c5834300de01ec02782071a5e016c4218375140a01a2027c043130a00341d285451306001460b8beb17122f5403a82530b420b141098bf9166e223c4ed805f00de01ec4bf882f001219442d7804d092205e46b883a11afe24fc4c0898b0686261c39787c116120dfc198807f06ea064402d84251a5d010e4c28983000a305c2d08bd5058a2e24109865117f22cdc00683a50a8a2fac44789db0b5e0e844c0800900ea094c0c6897f1312202c67781791ae235fc4c58d0500120c74020804f1a1a03fc02186dd040e34bc2af805a808725fc248898b00120d0c39787c1011500360048981130606344c28983000a305c58285a117aa0b145c4821317f22cdc3288107196626044c580091ae205e40468043040e34bc00683031afe25fc58d84f70176058c1fd804d167a2d1c037807b038e016a006c9851316260c0028987011a00240218209040a0dbc4c0834300ca28140064069801226144c18005182e2c142d08bd5058a2e241098bf9166e1944083897f09ee2c6c05d816319660fec0268d7f131601741038d2f07f205e46b88d05001a022c02d8cf1027d0036421898b13062614002898700120824102836f00ba25fc4178013096600bc006804a808702340bc8d71130a260c0028c170b422f541628b8904262fe459b8651020e32cc2a28981131600241a1898706721cbc3e08d7f09a602440aa848d02ba2fac1fd804d012a0e0c1b0822712fe01d4248882f04a6004c03788a300f6010c1d78cf10d8e) (ReplayFast.packedGroup 5 0xcac35c801b130606d40aa844b007e042c099802312fe003c00288290dba03da011c72d127a050a00dc9830842002c00d810b0895003e586800f11aa2abc0118985001a262c29b80030606212401488ab10d500a601e8004804726140068659009e262c29b800f11aa2abc001804b161a260c0da88d311a2008c0148b9d160a2c6c5c38bd512fe13dc05d85a1058a084c5fc83031afe0c3c18680050d7232cc0bc8d7100aa33c460b8bc300762cdc0b18d2f063a0fec02d84dd120a24f400cc019021100a64c2800501c2020c141402392fe196400288290d72103409784f10ae2133401185831026201c3dc80290265003e00286b91052000c424898b06062c3400785e1026d012e4c1800913160d0c3e080030606001441486b9130a012c00584028097000c4c58303001a00241a187c1130606d4002844b0216012c4948adc8097001441486b90805003658285a117aa01441628b8904262fe44c289811306240c5ce851311ce1c14024898b00060034025830f009e0024104825d040e34bc1e586dd00c20c0c6bf8005196605e46b8805519e225fc58d84f7059e0c741fd805d0066016c26e8c170016268a02dccb300b500ce116800510522614004891702960384041877f06da14540fd85bf006614bc13d87eb10cd01764bf8005105203da006c003130201844c5800906861f044c288490606003400780050d7225fc02e893d000901764cf88a111561cb41f3844f099d016e0208b21015a00c402d400f800a20a435c86d107e1003602589828007055400288290d72013c4c2898b00121ab400186590a6e003436e89d3140a060439d842114fe003c0df400d801a055402e804f130a000c29b8c3f11d20cc40df89850cb2001441486b91086038404180d713761fac1f887df00e5003e00286b9130a0384041821a801b000c0aa8005009e1ab441486b9130a262c004834300c6281436e89830e760cdc0da835300162a3417f819680070554002804f0d5a20a435c81791ae201546788b050b422f5402882c5130a262c004898117120d0c1728213140a2fe403186dd040e081439d8d2f08420cdc4c18b9d14fe06d41a7890306ae002c2898d7f151a239c3828c17032e24a4024807d020a000c18e800f00f225fc58d84f709ba0104056800d00b5018e548800880bf25fc062806a80ab261402a806300be227a031c98508aa00144c580090dba081c1048205068e0dbc18d849b095a2d9c58b8309055d017e4c5800913020d0c002876701020cca02ac98d000a210c2c98070809f001433d898480971984325844a808700243ca8011161100864c58009108626142c989330cb2))) (q (q (ReplayFast.packedGroup 4 0x1c32c8005145220a435c800912fe12444c1801309660cbc46a808f15ba1d8c30c81150bb600e2003c985000626040068cb30a8a2c142d08bd5058a0c4c5f58b890426223c5dc800513160c0c02b8b5907f60154678831d1306240c5ce8d7f1092014402481791ae2013c004897f163613dc1dd8b21008200c405683af0d8e003c1038d2f00b6293c48b8c17000e014a007c005105225fc2488013130624f404f898b00120d0c4c286b902e200440218ab915ba00bc26886690bb61ee400f400d931626040048343140a26140018005145224f441486b912fe1244047898300261d8c0068209040a0dbc259860316d204542ed80c90039003654880088007262c0018b0d060600144c28983001a002c4d1400d80362e1c004800f131625fc5ce8b050b422f541628b1b09ee009c5fc8983006e000c586830f009e082412e82071a5e0f2c36e8985001a14dc32c83031afe212465981791ae201546788c1700762cdc0b1831d07f60174019805b09ba2ebc48280dd118e011200dc009001e001441486b91316260c0da8003061e0f2c1168b0d0656081c36e8985001a1964181884900361cec0f088d3004600ac3c180bd021604cc2a0852b14260e8c01a879b076218bc4a5880708520da430882b88047003c0028829130a262c0018303001a) (ReplayFast.packedGroup 3 0x1407080870afe1672001c98512fe001c424898b001200344c085370cb2260c00188c7000a20ac248805f04020d641998985131600245878c510f9100364c5898300060d640bb8008800f00244c580030402206c4c140038006001c02789850012262c00685a117aa014416283130a8a2fac0028303173a00b44478bb90092260c6bf893d1092027c32c88290d7232cc0bc8d7100aa33c44bf806d09222d64009831d07f6004460b825300320014414897f0922004c4c285370cb2003c010401980b634bc10380188023001400589a2801f262c1878009041209741038005105225fc35c877f009a0ab4183400d930a)) (q (ReplayFast.packedGroup 2 0xc4c3400b8016261a009c98b00120d0c00288290d721cec5028849002a0162008c6dd12de1f0446540078006001c4c3400f800a245c4c6400b801212cc005400d801a000c4c3400d800e00240c68982800f260405b8557130200140128006800300044c14007802e1caa000c001008d000e001898d130a) (ReplayFast.packedGroup 1 0x2614000800f0006260c0058005001a28a44c380071316260c0048343092e004c002801080270c2c009400f801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1004a00800a000008040002000000004000010008000000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1004a00800a000008040002000000004000010008000000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1004a00800a000008040002000000004000010008000000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 87, 100, 122, 157, 174, 183, 205, 207, 219, 229, 231, 234, 244] 0x1004a00800a000008040002000000004000010008000000010040040000000 hsat ?_ (by rfl)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
