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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc962d885af02d90c8e14788fc8643249443a82eb133223042bf88e2863f18ec511864086331d344608710862b138450284e2861716ac2d4816c8613194424784c685ff125c26342d3930e05540c842b7901e0b4c32882b6826b04d44c142fd8bea28842f642fb89220bde41787fa85eb19644c242ef81ca040c0bb42eb8e961d344cc42e1909e0cc2169c987032a25fc33182d1898e281426241218cb22612073c0e7051205dc090870c859704840bb42c38e7a28bc39d42c18ca20ada15fc9810ae21c440848288832306444c342bd8efe20a440042bb8b4a24cc2f542b98d9e1a5c38742b7901e127426342b582ee0a2435687428567260c07b835303b10a161048284856314fc0b642a785560a9c0b942af91aa0a8e0978982854300244a688d3125a25b214bc73f14561d0a147c85110a605b2144c74f0e9205da143c4110e9e1c4a137c3a3070909b6136826f02d50a16102816a84ef0e941c24275870a097e134826702d5097612f825d02d509c67028e1483c30784631426583c23182130c1e118bd096e0f08c5c84af078462d41b383662de2127c1b316ed092e0d98b74849306cc5b9424783662dc20e0c1c116d508fe0e08b68847b07045b3423783822d9211ac1c116c5070e0e18b4c8463070c5a5422f83862d22116c1c3168d08a60e18b44844f002c59e422382fe2baa10fc17f15d108760bf8ae6842f05fc57241fd83922b220e8c1d1157107ee0e88ab683a7074c55541db83a62aa20e2ca9b03b6071454641f983b62a220fbc97708b507ae4bc81ea81f325e407c408992f202220fac7f914661ff20f9c77f10521fda0f8c4ff0a0226620f6c69f115221a20f3c69f11521b320f2c17b089a1dd422141e398ea1aec63b41e198ae000462c41df8bf217ec2fe85ff02ee1d843b1899883b304b44c141d592f2150407c41cd80f601d20e5cac11586071e22b898483872d040be8b4283832d7c2a08b60836f2d3c4de8b5083672db40c28b6e81532cbc5968b051375002e0058b1b1655002e0ef80a902fe2bb40eb8adf03aa2b3c0e88abf038206dc0e181c7039606cc0058e131c22293a005c00b14b906ce0d98a6a8397072c53a41c7838e2a0a0e1c1c3152506de0db8aa28383073455840a982fe075c0e481d103a62c045818af115d62b6c56e8ad315962ae455581d9038a07045458a8d150e29ec0548a7883b32a6c0ec8a9683bf05fc0eb81c9162e2c6458281dd15fa2bac56e8ac9158226c456141dd960a2bbc4db8af083b7076c53b817914f1076e0e08a7a83b313744bf417f95c205fc57141d78392075456641c983ae07640e481c503822a7454f8a9715162a345438a7b014e29e20ecc1d31559075e0e88aba83ab07540e981cd155d07560e88abc83a72a940018aa683a32acc0bd8ab4839b06dc0e48aa0836f070c0db8a908387071c0e18a80838f072c0e38a728397072c0e68e111c1e29320e6c00b14b5072e0d98a68839306dc0e28a8e836f070c0db8a7e8387071c0e18a70838f071c0e48e0f1c1a292a0e4c00b14b1071e0d98a66838b06dc0e08a7c836f070c0db8a6e8387070c0e28e0d1c1629220e2c00b14ad070e0d98a64838306dc53681c1038638247038a448387002c52941c1836629820dbc1b70382382c7048a468383002c52a41b794c606ce4bc8a5e801725d45284009801227bc00541af801227b400541ad801227ac0054199801227a4005418f8012278c0054007801227340054005800a26a40034185800a269c003417f800a26940034003800a268c003400180022684001417d8002267c001417b8002267400141798002266c001417792f625dc4ca417392f225d44c9416d92ee25ec4c8416b92ea25e44c7416192d6002a0a9c96100150546470800a829f236c005414d91b2002a0a4c83f0015051e41d800a82871b2c00341418d92001a09ec6c7000d04863628006823f1b0c003411d8d7e001a08dc6bd000d0456343800282271a1400141118cfa002a087c677001504362a980068217154400341098a9e001a082c54d000d040e2a580068203152400340ff8a8e001a078c545000d03be2a1800681db148c00140eb8a42000a074c51f0005039e242800681cb120c00340e38902001a070c47f000d037623e800681b711e400340d988ee001a06bc475000d0356220800281a710fc00140cd887a000a065c439000503262198006818f10c400340c5885e001a061c42b000d03062148006817f109c00340bd884a001a05dc423000d02b61fd800281570fe400140a987ee000a053c3f50005028600383f30009025600383f10009024e00383ef0009024600383ed0009023e00383eb0009023600383e90009020600183e5000101f600183e1000101ce00183df000101c600183dd000101be00183db000101b61eb800880d70f54004406986c20022033c2fd001101960e6800080c7072c0004061838e002202fc10300090176080800480b70374000405981ae000202ac0d50001012e0378000806701ac000403180ca0012017c033000100b60188000805700b4000402980560002013c029000100960028027000d008e0028023000d00860028021000d007e002801f000d0076002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x9c01b803d02f200ec4bf898101ae19644c240d78006035c40782d101c20c7a06bc9330006203c16883270652035c0658177051e046c09e869105610ca641c880f062a0ca41b7835e83ab0bac0ea899886d30d4c4c5436789e615f433f4355930604d44e082a2868f24cc1478325913628ac44f42b18562226a070c0d701c2260c17e854102620d4c4c5431f864e1a7c0bb4103820626020dec06b006e00f401c8981007619442d2897f0cd606f449982d2837b2604160866b1072123c00181bd101e05dc34f832685a7260407781030be508ee2968524837f0cbc4c541bd81ae037427341999b7a06646df4143901e0eb20a0c0d701ba13b2036c17705121abc368874680d700e401d8037006200f40158027005205e41be898312fe260400182d313060da44c0898312fe04840b788390006123c03589bf036a06fc098831f11aa08ec2ab806d01ae032c147816d0d9e1ad439d874509aa0a2408e86f3061101b64c0848f131620e4036834b0006139c1a384e109e613d40a088c1119a233c4cc8143066221541b388b111421ad419283888283037400182b706a901ae4c0898312fe04840b78839026a0a8c157854100d608ec407811d01ba06f4193810902820b0c0bb86b50202155c0b6844913090da64c381b5026a05a40c842d3918e203c16980f702620d4c4c542d39302260c09082d3137e06d4098898711aa047406e836c85a726344c08121026a0b4c1578541023a03741b4437d806e00e44c0812112fe00f440782d086f7261c0da82d286db0c9c1b480ef0d3e05da1b4c32713021a7c0bb8101020a155c08a816d089226121a4c6d10ffd0afe68c82ad1a350aee6c68d8f116622d40bb41d589ea21020dec8c1119a233c4c58331069e21541bd416f930603dc098835313150596128838a81f711cc4bf408b99d63402044cd59031e356a00ecddf06f900664c580270056260c0de898d0072260401d8037006200f4014800302f20d244bf847300322604463880f1306194408e80dd0da21c4415f8289003a06ec09a82a313820d6c1b6401d9302263446386510202155c0778105105e0aec4c48473064e00740448473130605bc098835306d102262f685f504a20e9c2d3835d06d100764c18135054627041ad811502da11244c2401982ca0bd400c81bb105e0074277849109cd00764078981118e20bc18a836f003a03bc4c088c7101e007408281011302231c19384910da2132415f85f5019a03ac0b6811506a60c0c197401d85121b4438840198052009c018816508e6260c00f801d001e003409a82a31382075407d8019011602221aec30307090bbe4ee838c857f1c443a482ef057d045635a811511390aee4c08651064e0ae434e845108960aea1a4c981059625fa184c10501de227215bc0ef021106f60bc80030052009c0158037007a00c401c898312fe26040de81bb056e260c0dd847306120b844c54309930604d415189c1055e15040b281910b5a26144998449089e17bc14785fb0612225a0dec1bd105e25fa184c6af02ed0b864c181bb05460d3c1ab832d026a27041578541101e2604328811d01ba136c26c82c30d6a1abc0bb82e1101e047426d848f0aae18840b680d306910b861c88100857705b40bb8557020106f60de898a82cb261c4c181b5026a05940c841bd806e05e40018029004e00ac01e8031007600e44c1897f08e60c5440782bb06ba203c4c18981036a06f40b7898702621944184811d06a60d641a7835b01ba13cc27a834b05c20e6c46088cd119e050c4cc8331109e0d9c45888a10d6a0c941c4435d873e0d841d4835d0a8204c41ac835b0a7a0dfa1aec039130200ec01e800305fa231c1ae42bb88e60c54407898313020adc09a82a306c215044e08357069e0d6c15d81650322047406e839102110eb624886d10ffe0eae51e82fa86ff203c1bf83a981ba1244264439f901e2604168865913090e6e077832905121b443a242e193020c2408e80dd0ca2042446088cd119e0b841bd43919182233446782e106f7047427a84f306960dea084c32706520504084810502ed0aee15d8933032216b42f54389930e12744a9863c870312744a986d10ff50dfe14481770d5e1b443a241ad835a37a21bec1ad1bcd0dee190836686f3229c4528998837719c40dd898686ef12442644143925a24944cc413d827a050c386411d8ca2123c264411b8236047438643718bf617d21b4c3271302194433880ef020a040418a855706520da444e836f8e561c8c388436d8a820c9c4c08651020a04042ab8369113a1ad40b6844913090da608a816d089226121b3c651091e0d2c26480dd09e613d40bb89990d5e249445788a086c312d425e84e686bf000c1af844913090d7e4998327051e228409e8177089e26121aec103064e1a7c0bb4355901e037414486d10e210d2e4a7892d0cde25b2190c34b13320c84458889e8697042444b88b1125a2662080c9810aea04042b943498da2200a082c10513010506357813d02132264521889c81c7038c0a041038212040c2b84347896e12fc2734141828205da077c0ef1301042e2458442820b042c08285708597203c17a82d082830b2c0a0870c866b0cb44c542cb81c60b2a196c98306b20a8a194c71d0e521c42193c70f145e1c320d6cde3035a379218ac31512fd03be07780f10ae1)) (q (ReplayFast.packedGroup 6 0x30ea154cc0d17fe272c60042a5998e1d4466442a1895218da147c42112fd09be1a98226826704cc4c14245922224344cc4227866e274c19741dd84de26320ebc67512fd07264c381a101ad064e4c381a10326070e0ae815b02d5070623884e0837b05e420041bb930a17245094065930a245202dc05b00ca05aa0dbc53d0bf617ba0d9c2a9054a265a0bfccc7048a3322005c1b7051e06cc0e081d116ba070c0de81bb001607240eb817f167a2cfc0ee822715e22cbc56184b2844f2b2456e822715e22cbc56984d312fd089e5758ad915d22bfc5898b1b164d06ee0dd8af9044e02a458741bd844e02a40de8b131652002c59f428f96f62e120dbcb99172e0a3c5c381b717110a3e0e88b59047e093c118cb7b17050746118828f043a2ca40e881bd16290a3e59d821d16362c9210ec1d116222c3c0ee81d3838a2bd20e8c1c503762bea0e2c21d051e0a840e881d304d60712150c1cb158d0a3e0b78ad684d725fc54a8421152d001e6248007189508e664180051909088e64886dd1925087e4bf8d4d1072353a0fecdab119236a20fbc0fd1ba507be6fa81af1bed07ae6fe80091bfd06f60dd8aff044605bc0eb8ada8377087c0dd81cb03f906ee56c816f95a203ec5694167965a2cbc288850b02ed04be6608cd519ae331c6648cbb13b232ca096c6d7101e1024387405d930604b402e812e82bf104c407832682a703f4473838e828717f42fd8288827b25fc07c848b091a05b2090c869145104261c5898c820326041a1811881fb248c4c240f992fe139406580ed89e205da075c097013605aa073c30f061a05aa06cc33d0682265a066c75f0eca05da065c97f09ca0364270406b8a1a143c4cc40679156229c45288a902ee141c2848998807b36344568d8e80771ffc50688008073262c19b89d5066100de410882d133100c62c38583133100ae36a816c80531e1c36a87f8804f125c3c487f88043194431c401f8f8e1f140bb401b93060abc1ad8019937e04c2001c02b00d626344c1811b130600a40158037007a00ec01c8981004e0064033897f00d6263417a88c7101e00c40018021003e05e4008800f105e039c0778105019623541578a2b026206fc4c589bf01f20c4407e889b0212006c49f893d03de0a6436881eb0e4a1c42065c981131a231c17a82cb01ce03bc40783270d320404081882f1306032c4c0898d118e0bd416580e7101e024c1b6837a8197057c0de81090922132406581bb13fe1364151813d127e0a6411c86bb0585032e08180ef0196040407580ed05a60c2449f86bb0531032e0b680cd019617d2084c26b04c612441a440e7901e039a036cbb5179501ae01c806b118e2602035c031007200a40138037007a00640bc802b000600ec033806b024225fc4c0815300da032c4ff810906aa050c32c898482a700f401b880f007225fc4c082d10cb226120a1c1c70126260c407810102ce040c407898114420e240d8836702861244368894911ca054a0b3c2d30b4a16a42c9830b057207dc22e83e70ac2156a0a9c82f1005042629e893302120d1a036c983130201b4077810302a60bf40dd835480db19443318987032a19d40364153926614f408181050bde16ac1a34143924e24bc17586d10e2104864bf8981024205bc08080ef101e0b444c183270d3220bc24886d10e220c640a184c90e96032c27984d7051e05b415085571316261c0da82a3055e0d3c19089851221050e40789831302048416882b1131220bc0a1816f02ce024c0a94167862a09340dd8135066a0abc16186bb0d720a640b3819105c2262a158c4551309054e1b782b680d700dc01e803b00722604035897e821b11942f8406d897a12d41b089f709d501ae090880f01cd019e0148037007201b4015803b003200c401e802702f201ac0868981131a260c4bf82cb023626044c688c7101e0c9c17a8101020603bc0af81bd0d32054c0dd867313fe04f44c2892b074e14c4224816d01da019a0a9c981118e0bd40778105101e0c9c34c810302020ac4235816d0a4e03ac2b882d30afa24ec495815308aa26120a9c1c710720c9c0a9898d131209443528397058a09ea0a9c6d109221fec38882eb02a50ac641c83270bea03ac066816d022a0dbc18a41d593160c0c1a881be8237046c4c540679302263417a85710afe15f441c82af0612261435d84551312094414e8067055a247c0ea41bd88e224f409e415f9302231c193866b0aae057c235869902d9057e2fa858d130904f64c385ed0bde06ec0af819082370c0c1a981be821b260417a88c712fe203c073c6d109221c4426484ef0511038e07180e7098904264c08105021a194433185f3130e16b40c940e1901e0e0206bc193130d01b60368039118e2602036c06b006200e40148027006e00f400c8983007600ac0bc81bd12fe01b406b81bb13fe04d40c88541130a16b42fd89330bdd035e4c080d70cb2261206bc80f064e261c4c1898105a20414077810305fa032c238834706aa06c41b380d7020a03bc1a383271072050c17689df1306249c497893706d204c44c0898b065e0c5c14e85330d4615c44c4890f0afe0ab40ea40d78be61a64185406d805200dc01d8027000600f40188039037a260c4c3897f1072203c4c080d7037604d415181950a8227044c2866305a20abc227810900d9035e03580310072) (q (ReplayFast.packedGroup 6 0x10d64bf84ef08ce0c82219c989124110a6214898a8863104c463870e885f11b418f442d9032104c22a8659098d10ae4c3819f03620652214c359037d031606480c5099105a6277844f0995058e0b1816903b1027604c809d02d5109e46a8332884b05640ab83e4884714f42f943e381f60c42068c2890c0e0f8a067c0d1019e265a10ec21d142e0df2210c4090379106e2ac855702d9105e20581bc881b061415344038952192c277844f101e132a035c55700d50dc629e8370880305dc14483ff8d5e1d121fec845108e05b21fdc699070d0fe623285fd07ef17d450a85f087eb22a4455817684771a6411d40199306006415143f3840e02741f44059807e027401a405580b201541c243f1931a0e941c283ef82b2055c0b54137826e04ec15343ed826e04ec0b943eb836a06840cd43e9808200d21f3c4a1063d0f96109821502d50f8e175860305110ece6938d29057e34346778cf8876335cc6c1424b9ad2351412543af9a3e34c21d6ccf51a1d0ea667a8d08874f3334671439f994632da12bcca31979088e12b82228737301460d4397980a30821a5c22917dd0ac65ed8bee84e32f6c5fa41fd83fa2f2a0fbc1f7174d09265c68ba6848f07dc5d0422d971a2e820fcc1f90766342a0fcc1f9076233da0fcc1e3075e33920f1c0070562333a003c007049232e2003c1e303f208b40038c6c83c7078c65241f9847e07e41d68c32847f08fc1d48c1c847f08d41d38c06846b08a41cf8bf0845308a41cd8bdc845307f41cb8bcc83fb07f41a58bb683fb07dc1238ba2839b05ec009825d039907de0fb8229171d07160e2823e8397071459081cb04e22cd20fbc1c5046a07f45914199833207da1dbc199076d09ae13583b687c3362c6cb43df9b12365a1eecd6f1af90f6e6b78d7a87b334f412d43d79a2e34b21eacd151a590f4e68b8d2a87a3345469543cf99d6340a1e6cced1a010f2e6618cd88793331466c43c7998a336a1e2c23d195d078661381e0878730a40f043c197fa30421dfcbfb18210ef65fe8c1287772f4c5f3400b80162f0a127c00b178108fe5908234838b08fc0e28af6847f2bcc58641eb9bd607aa118cdeb1be107460e88baa83b707445d4400b83a2002c5d641d383b62e420e8c3bb0462093c11f81d303a22d6a1ddc1db17290ee60ed8b9283d737bc0f541ad9bc206b20fbcdd103ed0ede6e781f68597373416543b59b960b2a0cccda7033109ae6d2819884cb368413542619b3e099212dcd4b04c1087e6a4825a8113351c044821f1aa502260448d5e876733cc1d8cce1075f332c158ccb50493078c650423d98e6092211ccc71047908de6378236844731ac11641e3800e088c11c8c6903c631e211cc239190d088e1118c9483c330e40f04217986e085a0fdcc3503f5095e61881f8800f0eb412b8007185e0ac461f4007800e31321d6cc190753300c1d3cbed073f2f641cdcbc9072f2ecc1a5cb9f048f08a45c542359666072a114c2710696091c11a8b53166208a21a5cb7b16f909c658f81fd95e62c220b7ca8702dd07be542816e83d707f40f581ef1bf507ae0f58e0283fb09c40fe81ef1bf107f60f58e00833306646dd81fd1b6106660cc8dc484d709ac6dc81fd1b5d09ae0cc8dc284cb09946db81fd1b5909960cc8dc084c3098410f8d5684c302246b1425b84b6087c6aa425b81123582125c24b043e3542125c0891ab90926124824b03c63202125c239191d09261118c9c847b08f412481e318fd092611c8c8c847b088c64d4237846e08f40f18c7c847b08e4645423784463262116c22d046e078c63d423784723222116c223192d07860f0822d0562311a116c00718a9085e13282170562311210bc00718a507ee13081fb0562310a0fdc00718a107e612d81f9056231020fcc007189d076e0ed824b03a62d5c11e41db96f62e020e5c1cb049208dc1168b5483972dec5bf416f842e05bc0e581fb03b607e413542758a722612129cdb311aa36d208ec98d074209d2022c0410086011408e423b80021b6435a868e80d705f411d4067914a229c035806680eb05ec03d825300e9037e0be80f301bd042e0bd810a801300241a541e7800a079a113c22713150e464c285c913f90e3e4c6838e871b0e344c64385870a26321c5c38f13190e262e4898484f709ec4c4438780021a3a1c0c0050d990dfe0d783d286fb18f44c3436f8c72261a0e7c001039d0db60be80de84f309e44c4427d84fa262213fc27f13110a0e14189888603063c1804281850226221b4c1850aa90d9e0bd8074806b05e401a41318262260a08cc11913010cde19b898a86630cc44c543338666262a1b0c17d0a490d7e2bb898086b715c44c043518ae626021a3c00912d90cd647e898c865f18fc4c34329870e26320cbc197130d06560ca89868643139c4bf431f82f6110a18bc4eb12fd0c46270897e861713a44bf430989c625fa17ec641130d08be272897e843b18dc4c3404f809e105c4c041d3845e087459b8b39015225fc58d8b211616074c17acaef095a2bc210ecb1b0439007e68c801f1a35045e08b898085c3082c108816a823b04744c042d388260472168c98b066d09ae1358a98843b087459241f783ee3762165c1f71bad072e0e58ac482df05bc56a4241998e090466442c597fe180460042b99a321f0468d42b78e2a1052158cc3d03ae) (ReplayFast.packedGroup 6 0xf4468883d91a4e0f7c2b782bd08850cd64c689530efe0cd223dcc0d05520b1423d45ab930a050c1c845a9922a2612273c98b06860cc2242c98709ce26d42424589975e16245d845a7912e28fc44c45a590121b4401d4243905616920bfccc7199205fc12145a5896a05b436b87fe8b3f00140bb43dd87ba08b21a4c8290691033666380cd1991167661684ab185507460e88b9d1749165666f8cdd04aa1ddc4c4458b930a2452252c0c702ed128625084a502d9161e67e8d931a223614693856f0a410ea65c4824913022ee45dd847f173608b21a3c93b068d0ae66918d25057234141d443c184aa1dcc4c443078d3210c2182c305060e158a1dec3c1077a2ffc6008bf713962faa280c0e7070911e626480dd098d0f764bf8b1b05ea02a2068c3f9052e0a24068853d0be6221443f82c287b70fd407e8a13124221a40f686a502ee1034141425b84b60f7211bc25b07b507ee0fd823683b7076c5de41d183a22efa1eec50107b908f62808d78847308e423c823d1961161611c8cac8b0708e4655421f9a76087a2b1c0a30ac512b6256897e895726143304473895625fa229c34308a5069e0d081a708e60d422bcc913131915de247866709e608ba1f3c599089a0f9a11dc84504750fa610483e8839b00340e6442f8f0210ba2a2c545130d111e2c8844708c20c7a10ec21d130d14ae2cb852b0aae0d822bac0fd11d20422124c3b9049115ce0eb866b032915c620787148adf34e410f456580ae00d22b1c0a502d514be29783608a0722a4358889a87b30f641ed40898a0634d404445618b4616840b6455f89d625fa2aec6a510d115462a981f5101215422adc66b12fd1556663875119910ebe66389d91991092e1d7824a8aa71ddc12889888aa309444c4402b8dae00aa1c6c98d065227841c6451f8a3e260a2a4c97f105e0c4224bc497089216442a4454f97d60b145f98c0889c7260420984e28a9b028c1f2445184ca0af6280845083e707cc50382bc8a971df43c0816c8a931e04237831e8a8f003410480410a710aa660782a917d62fca2a2c197136a06422a1c6590a4914e60b580eb0069149e20381bc8a4b203c20984c88a4726040d081188a4314046bb451f86b2076228ec9cf04fd12c64c384b10a25146e14f89d1053914664c48283135e09f2010c98708360082289c07300de144c4c345178cd617aa28ac64b130914464c083430a21144e324841b06dd144602681168a1f1adc1c3450d8daa0fea160c4130581128e1528cd0885f128c217450b931a055413b4505849a027c17984b681db13bc076430b92fe08bc4ff830a89831b4440787fa88a7260429b88cb06a1021e0438074864726344998322882b2c6c0544279894a156420f841684a7262413c89db04f507be12984c1082a335c6748cd108a5074e0f78b9d130626045c4847f03a62e945dc444384a6110a1ecc4c107b1092e20a84c10495098612982608113130404443b983de0ee2111c479044508de23c8236847311e411c43c588f20f120edc1ef03b507de0f781d282df05bc0f781f683a307bc0e8400783de11e40b78006869707bc0b7834a846b07bc0b7823483f305bc23c81ef03f1078e0b781ef08f2078c671424782de07bc123423f83de05bc11f41fd83de05bc0fe40a983de05bc054422983de05bc1148bf48777002c1dd426b84a609aa0ccc25303310ede12983b684cb094c13243dd882a0f721edc41507b5087e260821e84b7130469f825a8a0710546b54501882a35b207ac0f506d913fe4c2858d09fb17f40dd44fb82ee0fd4357889c89f323540df44f786a603cc0ec44ed93160d640df44eb965e13dc59641cb931233c415f81ca89d30fd4421832489cf261c272c1b5032d138e32c835089c305bc0f78b9d03f9137e414880289bb03dc09944db848232ec64f8ca689af17b450c85ea89a71b3c369816c897f16544c2424f8bfa11942f7400b83de093c2698b9b098612fc00544d383b6002a261c47f170d10566b288491acd07be5a7827516a105be0b7841503dd13066a18d41103d12fe0e981d0897b128c235831e897323e4477889680a7014c001803485c70b8c174899685db0bb416b44b785be0b5a25ac4a3094e05b2184c0bf018e0c2205ec321017a0c4221bc4f1081e10dc259c9f9099112be27984f51331127e4bf8177083a03e224ac97f09de119419040518006014401a433986a60ce2085c46b0215124e388811f0e1d020e021803480ef020c03b44578512115c0bb445399ce33fc688845289170a240bb869f0e2d1226499842288eb11d438b448788e217da121c24302e512164c381b50321052e5d7814b1761120e5ce822c839733e40e2cd0d1a4504361448143021902a60e280a9039511ce0d08473130912065d78581176111fe5d7813f176111f611881ea88f72f5c5ef40ff8be203fc2f5447998ca1a9463344778a4e0d82229c3d707660f6469c83db043e114a233c5f908cd11d64fa8714884717ec21144738a6e2602233c5ff1331117e6888d2680ef01dc1b3445d93160834214445b80ae016222cc0c301760c2222bc69f0e25114e1ef8d6d088611466bb844b9b0a364a221c26b04ca06b41da8231003a07aa220c5fd02ed10fe5ef8bf2887b262c1a981be8877103c38880c5019227e4266443988920c7a202c405037910de20784f10999)))) (q (q (ReplayFast.packedGroup 6 0x195e49e86568ceb160c33a46a1881e13c4264468d8da216343464637842a18da34eccd5079d191e323897e847f08fc34dc39b058a26121a5c98506960b141cd46298c52260234ac6a30e1d1a4e65982a5073d11f63a9847c8d2307ec2a7cbdf0a9d18de10986368b3b202c305859c8c8f20cc3234637930e070c31b468f88d60c421cbc2c5072d1a36417866b07f210061448401083a0a5a345cd23043d1a264c3856306f51a1e10385cc8b2b165410f417f8b0a32fa066c17f01991a160d58254828f051c188434792a220c41a345f5940617d2341c3fd0a1a05b233ec2370cf91a0604585f70c81182624886088cff03f4489838c8c0f070c0d0819a8a5309c431f43618a520d82302c2070146029407384e683d725fc49980a10cd6181408b41ad835a07aa050c607014119f610f85ce8bab25fc2ea85488cf7153c0fd467993ca0ca233bc0a9045919d665f867199aa17da333c2630ccd139627289868ccf0e841c24663993e151a330c8290b49197e49e86b90b4d17b66898d268a8f095c152862a891b36344568d8e88431b4c246842087870044007854684730f0c11c45ad8b5a08e21e2c3c3078908c62d683c4835b06b411843cf8bda0f3a2fcc5ed19fd17de2f68cfc83b7076c2fc41d183a217e22d7cc250b5d0af65dd85f683ff07fc15e45018a0226320d4c1a9130d05960b2898c8cbb16d44c5462d8c5a261a226c77508990f9e42383e68217112408545878dae161a13cc6d304f113de27b89828aef15dc4bf406b8b42211c29f806a8b2b16540e5465b9012137a32bc53f0a2f11c428b446988d2193232ac9211309194e4bf866b03c5193e60483968c9b14fc2c785ee8c8f25fc238893d092a0c8405e83f50b62228429e86b101d9191626b83110a7e180e056816c81f325fc076860301f119061e88d1107b2349c2b785cf9afe35c401e844a80db01b413842619a4615bc04485211aea36146c08d931b2200761328261003907160e2821e83a7074c2fb419d8b9e06721d4c3a90bed18b6247866b0c5918fe1628c08800f260c5ce847f000d18f61fc842302ed13ee4ff81b682ff06140bf42a1895e133a058c9870a8a065404d81c280ab027402a80b081430284048809509f506a633582a0827304e40d4463b847a361231cc15502c90f9e2c783e68c4b107418540c38186131a2ffcb891302260c5ce847f0c4907264c380eb0391128e25185fe8c6f261c04f81c88c6b32ec315461999660a9430c41e180da0782318cc230b5d18b62c6864b06f912f65dc85f6889b113425e462b99a217fa314c04d0a4507c60f883f48c4b08b403641e197c2078225ec59109790da629e88ab0a6a17ec1b4462380da2f8230fc97f163613ac114461d80da0ac230dcca91975186665d81ee83f7307c0fd423f960a25fc58d84eb0695088e11f822288970f7c290844b0885185e20787108b2b33ec68682b90b2a348a0d4c1a902310f9e29f852e837b12840b6841f03790e462988390874f11b41f3439f873e0e9a30ac58f0b2205b2309c985124118464bf883308e20c82165c6050595183e20e80c50e7909de13182768c1b075c2a2460b892225fa303ca150c0d182641787fe8597181c08b40c38186132a059c1c3070902c605980b0803b0664165801c8c0f024404a8600822f125424f40b18162045a302c08f01261802301ca01062d18061fa88a1064a1abc29e81768bcf14f419245d38bce05da0cbc197130d126e24d8409098d173e211810c833b1d044fb8744832f06740d881968843107c210410b8b22042a2cec76710521ffa2cac2bf19dd11f62fe85fb08ce1d540bb401d835a007423e43b5876a0072270c49110561ffa097c5950ba604ba0f0c5950ba607820f7c5950ba607ba17ac5cf05ea1382221c5d308850e9e2ca83a6879f16541e7408b8b2a022a0b7c2f502dd0d2e17a85cf069508d617a85cf046907e62ca85cf05ea16740fc424785ea091a11fc2f50b9e08fa0fec2f50b9e07f2054c2f5015101b62e7806c8453173c17a82288777173c1dd400b8b9e002c5e98be8835b174c0d6401d8ba600722ffc59519cd17e62e78bd08bef173c5e745ed8b2a33a22f3c6af080227dc3a045e39066178620f873a8bbf26341c589c70651177624780ed09a111062fd844083c725fc2478833086a127a003c5cf0b2a0bd400383a7075e078a20cc5cf05ea091c03684c303f9101620c84048bb30ac41cbc39703f5175e41785a48bab11ac2e443af875e32ca2e9cddb127e3772154cbf90551133e26589f3099d173e5e284bf178d17364c583430661172e2908d848b931b6436d816c87370e6c11145c78936203c36b87fa8b8b2324199438782da152c1c34415882a0bd617a897e82cb0e940b245c38b0632fa2e0c56f08a116fe2cb859902d916ee4c585b48b6f102436b880f0e290af62b182f3057916d61a183328b632274516889e8b0f126c210429b83f6302460f42998c060da210bc29913b60a6a0fdc59d03f507862ce83bd17f2078460683c518460f2c10b808b0b060f4465f83d919aa0f7c67485870885088e2ce82228b5f167410b43c38b3a0f0a2d6c59d03c1001e2ce800683c716740f143cd921612ba1bfc491101e200a12ac39506fd05d612a8777131105c60ba817103b10af616d824d05ad04be6538cc1025e0f1c67483cd19fa) (ReplayFast.packedGroup 6 0x147c05183e501ea09d428a81070a5f2604209835a8a3f20a407041dd805e06340ee84c91312260c21e86dd059a1672270c5e307f9121e3358486899326341d182ee86c314ec1b04407827e16044c0433582da00ac398431591421504121402f930a00bc4c54243851e23540ec414d942621a207cc7fb14721fe2017c02f0b3626342cc85970c5e11cc187830d0ac625fc415880f0eb100be23980f9005e18cc4bf882b098100be4c58335061e0c344bf841901d60c0c07c802f109211cc0a6880f0629053629784e1048625fc4158627086a25444a5864b0fb6152c3f4814d11aa1b9c2d8414d8666101c464843b08120fd426487110b62246c0a684ae848725fc28f880f0485147e0b686b70a191386297841910561b642e3854a880f262c199865d08a6101c4c0433590920cd218ac97f105615040c58473062a23540ec828f03810c564c5847312fe20ac2a08315051e070218ac30f061a03ac325847312fe05a4415818b0d720c541fa851f0c1d0c5618188490d4d03e642480a501460cd4073898a805f262c1958849031611cc017897f10561b7440784e10ff618cc313894b12a203e414787050842152a07cc97f1056161c11783150a961eac3d8852f0a7603e448d81e70eba12ba382c7050a5d00be01780a301ce263448a468199aa1a023b1c989054e14723b0c44f099d1d7e46a83368e0f113c0bb45a39302106c271c8c70a6e138a291c28f09ed11b635b889a885f11242634419889210ba17bc6d105ed0096012898487db11b4335893d0b4603fa0b9cb9d13062c14275841880ff262403f8706808f05cc1f680470a45032e51387108193032c11780c902ed0d4629b83508e071e1c3c4898708361c0a1fdcd8507c20fea3adca1706b51d6601587fa8eaf1794192475592fe20cc0e0435d87420d72041c2090105036e2f980db0bd513164bf84a9105e032a22ac42d0cb2115450284c4882f01bc01584168c1b1bac30684d68ea7262c17084288ea30fe4211810d0ba51d1e4c582e1037d010604d80410ac90c864bf8471105619ac25483208a9f05544c28bd50a9d1ace0b686b3070d0dfe41786d106fd1d0646488d5066d1cfe35283868e7b232401c4737927e24d417747318a96143a2eccbeb058a1762396c6dd02351c7e38f898c8e4f0d0c14283388e2b289c38a4725869e0d5c4cb44ff930a113c27f47218e9e0a5a38fc303042608540e184248af312a44bf424d849a15e44c4469590121a52377c2590bbd110e4c5820d03a90f5e67c8d1307ae0f641ef86ef08850c464bf81d708e20c42044c0890e3b0afc69144178ab2105a33cc98d0cf2042207bc54101ee17aa38dc93f074214fc19247199242261238bc93f0742169a384c49d12a220b426043519302106c1a8461999521862276c98b042213b235fc98b06a60c0c19b400991a6002235ec20708b5002641b800889bb260c1a984dc8d0f11240b646858e121c5a337c3990d7d055e0ab815905c1199e43a88710585196e1448296872f12ac32580d683b7076c5d781d103ee2e245c389c3176108a61cb898483fb07f4114406180c2260a0a5c8450295143e422850e8beb1af44c5403b841a00ea2dac7670cb507060e0897e88b716d44c542e985d21a121a3c66f068d1096333898c874f1a1c4c542ef931a0bbc1c242cf8bea17ca107c20f08b500963b683a680470094011814480cb262c1678065131a0e94212810901f919f61758296806f0bac01b8296888b344431581ca863f111418f4153927e054a0e5cd7103950f3648783cc8c0702f40bb41cb9a0a0ecc0e5867c8a4b231c0f685250a6603b21b7c98708360dba074c0e90c051c3e352827a8e1b261448a42a3851e0a8a384c9f30e25132e32584c90996103c22783f48e0f0aac13f47058a820762314c981068618a2381c98712a6166c258836e8e03262c18782268dff212411346f98cd6234c1a346f588ce16341fb46ef9b263614290856f057e349a2efc0fd122a177a35dc2e103a9090e039806f00e2090a287c6990a1d10de4078436853b1aec35c829c8c7f18fc4c24229845207ea03cc07907d91bae33584d68dbf254c2ef41df8dbe1d6c0ef46e9930e03ac374451d9312147413e44838772260c5ce8ba5090511ee5ef8bf908f51ba64c381a1032908a620a83b9174a12f45f082290c7e261209cc13913010fee6c9826507f515ee20988c70af51b9e4bf83f503e2107411746e593160d3c371c33d06651a4e1a783328ae31d3c2b84397846a0e5a30ccd050c31118e64f869287f70edc1da81ac863f118c18f414b8d6a0fea0a2cbaf1762260c0a58144866b263449883348dc30a9c28c456b8d7220cc39d45698ad615a438746df88ce1d740ef44c59032104c262465b8da2196a36cc02b06fd19863b386608d93075c36443e387c601d2180c08b07a1033e06783008d7b0c3c35e46d3930a2482295c4810b1205da01dc6dd101200ea098c53f0a55018607984f700c204c2366c22f019607c2365c81908260c9a0a2c14502e51b262a081d88907120c363c4c309791b166ce82648d8707b40bb45338a6622ac43446c1805610c235fc39d132d07c645288a703e10dbe32485bf06dd120e12484830579070633581c088ef14ec23b46bd86b206fa355c2f305ad14a65ea8bdf0a522612354cc090b5d1a9e4508a151139)) (q (ReplayFast.packedGroup 6 0x2a138c2f504e10ac617a82b0882b0bd45f04249882a09221dcc415077102a605482488907020424145618b921aca2a9c2851315153e35d898a893312644c3454d92422622282c20d0a090d361a6898a86270c4c4c541dd83ba261a29dc91513190936131824c84071af44c540418406010220bc071082d14b6302898a8a2726341d2815904d204221a2c1d701f60c5a172c2e50689052e367814a8a1f1b543be850e89bf1b4426f44998932144a1a8c9810c920d42294cbd5087d12861de84a08a4b18c42d644a1894216b2291c0a907710ce6181833882eb2fac162817486bf0d7c4c044fb89f61d4211ac2350d35147e6598cbb094503e6407849d01f1145e175899911a21d1228ac2890e2a108215cc3ad057113de4c482510dc10cbe1978a0d05f902ce059898c89d333c44c483ad0e390306060873a89cb212411344e1882611e226ec58d0cd60fe21e0c98d04c60e2a009c55307822632007c017001e004c4c680e703190d7e3ad835e8703245433c42ad8d3e0e043e682ad1311133634c816c8997113c16044b3896613321fdc52107f50d361a686e2899303ac01fc16b05c200fc2b244c187ea0ff438d43ab87561822250c47b0c61009e4078026879303f448a838c878f0024417897e81cb03944c0434583460d1412a43a9878e0f241d78cbe86372c6c05483a90bfe0c6a24acbd508f5120e41786b50b921cea239c98b06b21d1a116c415045911b64c583430d7d0fb62fd814307d9111624e8829098105ce0b9898888430a241f6c61709150f3632b854a86ef1a7c454814c86db15c43a7840f01950d8603384ca83f7261c60b854f03f50d765d284bc869325fc250868f02d90ca631885af0a9e305218dc98517aa14a40fd85d902aa305218ac989036614620e7c205039d09de46a81be845301ec1b341dd82aa13920dec0ed06ed06364c683ef04ed05d65fb8c0c82e726341d08251071d04be65982a50c69037e4c6815509910026004870c81a7034c4c540dd81ce10a2069c0e708b9009664f8583063500260698025001206342398a2b01be212406e40df81a606340ee40dd92fe19ac165893f01fa0422069c98d04c609444c481750b4900960c6898b131a0c0c1c680fc80131c6423980251a0a037c004898b131a0c3c18680eb0ac634bc1818d7f12fe367401e88491ae2034c004898d004a11cc68280df13160c3c18680eb0ac60c0c4248985163602a41dc81d10016120c5f283bd12fe05cc5f082a9131214a42d78239057e33c42758b051a5e37245ce89831b3a192c260862f0c66108406e898b06b208040f583331302104c22940dd8636161418a8981171211fc5ea822881a7327c260880f0da204bc31786330c120b0420988c7060e034c06e81bc862b192c29b82c1118e1494224869901ba05b2182c93f0c7904be58d80a9077207442418be512fe05cc5f082a900160ef41e28989057e33c42758b051b922e744c18981171211fc30f863f0b5e160c0978bd5045107ae18a898a831733c46828c9f054a329c66a8cbb0bee111208bcd1103950026070898b01be0c144bf8849031611cc499866b001207ac08b88d104ea090c18583cc864303b401d431b9ae232cc1528cbf07961a02169c6f70e89037640782c108361944169852d01ba0d8435086c2862b0d64100845a8627080432e42cd9092235418988a084eb21242a0831b113507661fa86a682771b344bf410786ba263206fc0df130500be4c6898b06ba1ddc01740f3931a0e8417740df831a03cc06f847312a61b443fd880e81e70e3407e40df88ba062c239897f0cd61254166813b01be0b340ec898b031a062c18a843d06a61534083833681bf2604328847303b225fc3358495131606340c5843d06a61b742a6833701e6037c29188c9082609d43a1835b06420a2209dc13b1266210c08b84f911361b742a0853d0486196a190c4070265041e0798106862b11cc4bf866b022e210c499818d031604ec44d88d509f21d7c2a081070a99045e4548116820f04cc083836c859b11cc0ec897f0cd612540c6898d04c60e1416682d509f10b3638b853d0da21002159c277131907660c680e1071a03f208bc8ab022d04ee42181ea81ef107439040f581fa0ca2072c0490276046201dc64b0ec100be4c5803b03a90096012802f031a262433f402588e6063401780f50e6e00940c5897f0eaa0a3c4c1866b08e203dc0ec8353131502464078348804b00940c6802f10860e3407e402592fe00940c6802f0e6e062c07a80911056039435c88a081cb145c2a0847304860702012c091031a00bc39b80f5004a11cc454897f0cd611c42f8897f08e219ac07240c181821d12048c091004a194a048c2cd031a00bc39b86ad012a02440c584730eaa0a3c4c582b309d2210c4548314859b0634017898d074a0bba136c64b09fd0396190882b01ca180a07ac58d13090096012858d130900960c68025005e03d44c4873712fe03fe335847101fd077607e832881eb19844c58025031611cc4bf8755051e107c0ee85a10ac200042b184f70a7a03d20eec4710cd624f407f40f591560fb449e83fd08da05b2012c0f501fa260c45585a90d7200bc0c6898d127a0ca412889890cc2029422e82cd04da25fc27c817d004a228426984e081eb0774017818d0316260c21e898b09ba0d4c20383371192) (q (ReplayFast.packedGroup 6 0x203c0f580c101aa0cac2ef40d5922a26344c5864b093a203c1d787090d721b444148445129602443be85a303d60304102820907de086410d898904a21c041138285109225fc21a86e701fa246c06f827b01aa071c03d88d1054103061a18427084a03043a286fb0dfa1bc40a683f500ce113c26842b392962544407849d06c109ce20d846e817f0b3419940b388d60fda053c3af0b1a029c4c081eb0c960cbc24e864312a6252c4a8828f0012020c05f86d1016611240dd847d07fe110205fc00904a21634424830d07f6039c0e1809306e2108c0ec80fb127e0a741b38273021102ce12885cd04da0814059893f0c020ff420f897e814f029c417897e814f0ebc2c6864b093a190c4a9825107ce14dc05f894b12a20fec113826d06b205dc35780a708920acc0dd871708fa17443a287e90871029e1d7858d0c960cbc325826d02ee1abc26d80a708a60f24198815b02ba154a1fdc64b1092028427f8176817f09442c6842302a621241fd864b014202fc22086b50d0e0e222afc989075e192c19781550abd15ee1d2898904a212741d7864b065e190c0aa85748abf09441d280de85a71ae441482d3074e212432582070686109c06087450e921bec37e86f1029a22ac1fa844f0bba25fa2adc20d068d144e31585988a23205c3a58710857312744a982b88197203c05380cb0b6d14360a680fd0e1d0a0e0bf82828933329c24c44e98abe105226fc53f0cbd0e4e1c98108817f09b40ec40bb817e02ec1ad44998b0607a2010c8c70a6e1264010842f87fa1a64434436f882610bc1b744db87fa13fc0ec43d7931233c41eb4045808a00d2263c98b0e721ccc1ac86ff0d4d12e642485de84df262c181826e8027004c40187ff12a6098c4c6449f931a144c07386de88df14dc2bd443d918e1682212c8490b99078660a81e083eb254c0fa84250e5212e2212c9530ff61fe439784b8857b125c15e440d931a0e84181838a83570a142e64139827206ac0d944059952147c0e543fb883e25fa1d7c66b12fd0ae63bf82b887471abc14e840d093d0a0e33884db0b39092668883d31a4e0f642b783fa843f0eb41248d29043e08dc1fd427d8506146413e81c7103e192c263439987320e4c1c7438182ea2f5c23d434793160d640df42f9931608342fa426d84da261215ec16d0a961adc286417381fa248448a81728573203c26f426783ae19ac0c84249857213a208bccf11a0a095c2a3859d022d091e07e8380846717c436485ee842f1a740ef83ce83d319c42ce81df875e32ea0d4c04102d50676255864901ad06364c583e5023504f612482bd173a08b208ec11d1309047e30e8b9d0ced0476162829a81bf03f448a810881ab24fc1d188a0815b0a9c13f40ab92fe2c6c275824680c312f426180a880bf187426182b0805f18a402f8510802f11bc1fe401592fe063441780df002a0ff406a819d130e005c421898d07422124128838b01f9005e2d28988802b25fc417897f002a262c441884711160e344248843131a06744c3855b084a080406f80fb0dae11c400b8559015626044c186bf067a0d0439e80610d2a262200bc883108e222c1c688491086037c42284b5002e2634446819d130e05e4443802f07de26144c389ff0b1a17cc17e85b8805f03cc0178988802b25fc06f84711092210c441888d01be25fc0ce89871116262c2ad8847071a099c113801502f2211425a80fb131a221c51f83a104be04741f8851b130a12fc4ff8347084617cc39e81a9015a04f4096811f055906a636b8987080a06a431e894b03be0ab2030c1e90742094410b851b05f208cc03081b2884b046c4c1438d80de17242f042679092220c445898b0ab605e40b586d7037e082c2f0419d81be262c421898d110e220c424819d08d6037a0cec3fd02f2067436e843d130506761d0819d131a09441338989038619fa0cec3850a1602cc41784bf130a27fc2328423033a082c200419d887a260a0c6c98b071a084c10a820d0dba210c06f888b110e220c4248425031a261425f897f13fe06721a8c981118e0d422adc35313050e36424843d13050ace1c580fc83cb156c1be40df8b5221240df897f01be211442382b3096a20bc36e81e5002620243ff41e58dba210c4c68887111625fc06f8845108e12d4417898b111a220c4248107097e26140f283fd071a107c4c3873b02ae1baa06fc97f105e16a4421898d1116223444388831092262407984bf130a037c4218849131a26244c280f312fe20bc2d4898b1116223444388830dd6260c08d86dd02ae1cec147816281bf261c06f815d02b617bc12781b7037e153c36e80c10286174a159c5a9108621242d785a9109206fc421897f111a221c4c286eb1316212415945af930e262c38f81be85670854109898d07de0aca1c6c6db071a263425f815d02aa056c2f789850bfa17ec14487450ea6260a1c6c38d01f916b6116861c86a3102c1a8447d88fa11022d4c98b06a6260a2bec98512410a66455857d05311686209880f0e2102a605482bd173a19da04cc09901cd1496490898889430eec25044c185ea15c41de81750a4901f603e84c087db17f41f6416f8a4605ba2ceccd70bed166666b85f8879f335c1e7458599aa17e21d4c5850751160e2c28cc08b03160c1d441db83b62f8a005c1db001507460e88be28ae307445f242f583a2) (ReplayFast.packedGroup 6 0x1374004828902ee1abc34f8989003627dc4c582510da2030434285c5042608540e180de80530df44c5858d0da200a4060868502fa195c2e283e50592037c025829e8017000c4bf84dd083a00240bb86af0512006c4c582070015009e001897f09ba107400481770d5e0ebc00d841f0c96163403e8049008a25fc20e800309ba0fd4004828902ee1abc156869f000a262400d89f704a20a3c013404980520df2019c0330141009e49f82891316262440786d1084211d415b80c1119226042e282d1042a0b1c1b1827501ce09fc03c8026808b000c4bf84dd083a002414481770d5e006c4c58207001500ce1bb88c9084d00a63f7810b0d05002e4fb858d075e203c36880c10cba02ca004c3af1312000c00d897f083e107426e83f51b3a2fac1628b9d00160efc4fb864b1316163412882bf19e20a3c13d848908460dc41b484071a0a372449f80fb08d62ebc58d83fd0a4600a45d280df061a0c3c030857102ea0ca411c80090c96000c2c683af051e262c4bf89f706e213544c48251084624fc20e84dd07ea122420f846b07fa037c014830d0036081c02282fd06fa305415f827b1a0a33c41528b1b0a462e745d280610ae205d45f582c500160efc1948239098e32cc1e5808b07a20da42038baf01f637246ce880f0fde00cc0a586a70836168c14e83a317120c6c10183430dca01240bf835701ca19c409c8d11047e1012004cc9f0b02022c1e8806504a200240c4815d03860abc1f2805107461a9a032cc1505fa01b446380650a6501b664f898904a22e2418d8ca70b06045c0c5823f00aa32ca032c6990835015616f809d041a1aaa022c0090386203c0224035888e05b2013c1350302046200dc6d1101e000c2c683af131625fc20f89f7083a006c42483fd08d60fdc0a184410d5e0304113833711920fb200dc97f173a002c00186d1101e18242c6841f079a34146ce84dd083a0bdc6b8803d075e192c00d8dc91a5e0b141528989057e33c46bf8027006a009c4bf841d000613741fa8b9d0da2203c304858d083e0f346ce89f705ee35c401e83af1316192c00d8dc91a5e0b145f582a5131209446788d7f098e32cc019868d03b2029c1b88369080e1ad4319846b175e106c60a8b1b01be2e240e985230cee0c6c2b8849509822f5431883cb0c3a05fc045839b0c3100d664f8065193e2fac1628b9d00160efc6ce84dd1b9216344c48251057e33c41d788d50e7202cc23f80350e72327c5f582c5173a002c1df828f06d2101c1578b1b01be06242918c15174a08c402a40358842231c5c481d303ee15c40ba803480cb02840ec844102ee1ccc35a83f706d2101c659846b175e2c6c0b6852302620f9c5c481d30c6619dc2b881e0806726241288029061e16341d788d50166116c10c821b050a03f406f803304a5009e0018beb058a25fc5ce800b077e1b4440786090b1a107c1e68d05083a13741fa8d9d075e192c00d8dc91a5e262412882bf19e224fc211810d0c7a18043578377055a235439c8027118e171405983631712074c23f81f70ae205d4032870b043209f2032cc9f078a00943548bf307ba188a02ac025097a18c42b88494806b0f1401285290d5100a61c580fc804f24fc21186d1101e23543918741044e0c8424583ed01961a6406d83f70a7e11840b6401b81c21cd4368880f12a6009c01481f501d2190a001c58d1312094400188490bbd000e01a8065101e25fc5ce800b083a13ac4c58171196600f46b883a5054a262412882bf19e235fc1d7828f003611fc02a8c9f00da254c6ce8dc900062f545c481d303b611ec1de83c50796022c043815502b20ca418d8c150932329c1e98cbb0c5633e43778d13043e039c2318059160a2c6c11a4087931209441d280de80db192c1be815501bd01564c5803512fe203c00d847f00ca1b445ce841d09d605c465983a5054a262412882bf19e20ebc14783430af602444a986331b3a0e9c1508dc9000630541868d0517aa2e240e98b1b03b611ec5ef8677094218c403683cb023a022c0bf83d10ce234440e5862b197632a411a8b0500b2015407383ef010d02461d282510c960df40aa80de80372624128801a806b16344c48251006a21242ef403592fe2e744c482510da2203c1d58bd503b637246ce841d05ee34bc0b88cb3007a35c44c582a5057e33c46bf83af051e006c00181d308f6157c3198c15094218c41e5808b006a0c6c0bf867107a60f5c1ec862b0b9e32ec2b78ca71a4e327c6888d050832024201ac251074a037a00cc06d0239000e407864b074a26241288413118e0ddc1b081850a6603f42ef80df0d4a1a6424f815504fa0bf409b82a7083600640018449065600d416080af016a094a00dc41d0c960a3c4c083670826231c00d837706c203bc0828533020604540dd84490b4505c6407864b13160e944c48251051e1ce4399835912fe107c20e801906ce04dc0b884db092e146a05dc377060a037a059c4dd0c962604463853701760fd41fd886906ee1a6422080b30b450fee42484e5037e1b74218885a86cf192c4c08413118e14dc29780bb080e0d841bb84b886c3192c38385dc86431cac3a0868485a72e9403042a184062354169427b927a108a139c64b04e5035604a8320818323541ac874481231274048877d0b4611144a58915131a262412888290da21ae4384864b1316))))) (q (q (q (ReplayFast.packedGroup 6 0x20c0218333024e0402005c013131624844c48251142603f400c830d061e03ac48f8579004e2124005803f09ba00340ae81cd0c0e037c1f180fb068a0a4441880e103e2146445f855c810b263448d8a1312fe15e4325880f123e19ac2c68027105e1be43688577045e0bac25788bf07da1c4425d8388809725fc4178348802724544c6897f0032004c285825100962622009c91f131a009c4bf86d10af213742c6866b022a2544009898b003226341a384ed0416070c1e44013905e1b9c068829705120214211801302a504564bf866b0b1a13744c680270da215e408c882f022a0a5c144842302a5046600c898d0792056c0ae8472822b09342a84113895e12ca088c179083e0f8c0b540ef8ab2149a05fc6af0e92079a033cc9f19660a9433a4019803225fc4a9862c8097098c3bb85d68033263400c82511242262200cc98b0032103407e40198b1a2634013801900ce2124025897f095219ac10e891f12a220bc2a484c50dce17a43ab406780322634490898904a2177a00cc98d009625fc02a804b0b1a25fc33584a9043a252c4a88649065e15644c6898b004e01ac26e801906b2231c272882f0dce0d2434c814c803324844c4801900ce12fc0b280fc80cf25fc05f804b131a03bc4248537118e07b441786d1123e12a4324866b0df2009c14b874f028606ec48d814105d6019c0bb40ef9242262400c898d04a2177a05fc019131a24844c4825113160e941ac80bf061a037c1f7805702c502fe4c682510bbd0066025898d12fe006402ac53709ba20bc37c86d1123e009c14b874d0512019c48d8036803303bc5c3813d131600644c6897f0cd6012c2c6811113121924254837d065e155c2ac80ef170e009c02a8d2f1b3a33c460a8c9f058a2fac0fb82f5077e08c46e4857102ea18c42c0808b017e126433d8bd517bd015612882f90fce015400083488223012c4bf82790cd61634324832f10121134368855702da1a5c2b485ab08e903be4c68027009601ac463897f0cd613742c6864909520cbc20b85670ada0da4368882f05121c4c34c83488167329c097404b931a012c4c589211312094420680fc810b1bb4379814c809725fc025898d004e0212025c98103d62634013897f0096021625486d1105e0a5c48f87490e9a19ac37c830b01920da408880371235012e4908989131a012c4bf8251004e262c254866b0a9217942f486f9105e0d6448f813b064a212427683f1041606fa040c34105d1012e4c68921131200644c5898119e236740258d2f193e30540e98b8903ee0bd41628beb077e08c46e4857102ea18c42c0808b017e126433d8bd517bd012e128820f05be012a010c66d05d5006629d80190042009c1608449089e12742a188c7082e02141fe80810b2e155c1bb8477094a09ca042c537093a231c20b82b3085e05b2033c53d0531008600c8085093a0b042a1891f089200841608449118e1b4440784cb093a192c013841706de0ff411d86b502261f943a185330511008638480670b1a008200cc54d010a32cc1dc8b9d174a02cc2b8898108fe2e24116862305520bd41de8c150c6208e415283cb0da2262c68282bf022a254c6e48d9d004e35c401e82b3003204742368d7f124233c40778d2f040e1f9c08c411d84a20afc1528cb31a0a327c2e1869d07a23724659898b1242062c20680fc80332f5400c4119884a0a5c37d86f102990456316897e810b12740428115131a254c2cd8703096226344a9859b06461124160411786ee05da08ac08500d6009c053898b06b208043698333019b0b041108225038e03f412940a7893a0b0440784170892133436040858a761274325858d010a254c0f24085807a35c46e48b0507722e745d280b30ae2260423f8b89045a188c15482f5077a3054318823903d6327c2c08d9d1a0a045c15f825112fe13ac20180a71afe04641d2808517aa033400c8b1b194e08d42c1821704ae0f440f781151a5d04664c081eb07722e94059857108fe2e24116862305520bd41de86310472327c2c08d9d0cf6329c2c1821702320afc68283b9174a02cc2b8898108fe2e24116862305520bd41de8631047207ac64f85810cf6329c2c1821707a22fac162811507362f5430e41199a5e02fc0f48cf11241045e4c48920822b367422181171241043648d891f13310276240858901390356247809301a9042e68283b301ea3442081cd0507aa0f4468882bf19de126207ac58503be1662077c3a90182022c12440e580a21d8a060ccb302fe0302042c0850556146a070c6f5028e0c5a06ecca91976128a06dc4410465032e4c6891481830a9433840bf9ae2341415f8640816b06ac4c540b38d8e04f2057c1bf0b8a21241bb40a784a20e844c58303122a03f41c5409d8b3e0512012cd9d1b92009204ccc9f0cc6095c2cc40919316057406e408781f60944153851a80fb15bc03ccdc9089501b6181872680cb02fc1984061880e0da202cc84901e9012e106855b01321aaa01ac54b006901262c6866b0175011646486be805303bc0bb40279242262412880031316245407e840c8007000c490401b81ce0f9402c400b836a06841e381550335000e001898d1229002649987508007127400d80030b1a262412883af0c9625fc20f89f7083a13741fa8009051205dc34f86af055a009c00580290016009c4bf841d0006) (ReplayFast.packedGroup 6 0x67c058806313120afc07e8173007e0e2a03dc98900e20b8c6b88251057e06cc07e8173062a01fc13f8d7f00c6071c5ce80c90161018625a8034801b003416740419afe05ca01fcd7f0a3201f41498d0480331a9400c402380fa02e46824019862a03f2008c0271316261c0088545037206c400c804106b2080421480e70666010c134833f1242262417381b300f609fc07e4019922a248407e8027130e262c00c80110a8a008c186830f01d6035c0d2898b061a0c3c075898904a206c40dc803f131604ac199833b04420c5201fc3c301ce01ec01f81cc8087262c19d8692804700441e440199312004401389871316094401e8d7105ce0afc6788cb30a8a2c6c1378d7f0262367409c897f182e1b741048207040a34bc00c8849061e039c07581c902f601ec5ea81cd170e074407d80a902ea13045ef86310aaa0f2c33d808b00c201f468286b9127a049c14a860d050214fc39f4019879200464c58027130e056c0ae828500220104048401192fe009c4c3898b105e05740ad8285097e04c449086d1131203dc12882e7122a00440eb818707f204dc00c8849071603f200cc921131209440ae815b050a231c080805107b500460138987131605740ad8921017a2624173825112fe20bc36880f7050a231c25f81310282212418680e7002203ac1e180510a820a3c09483db049e0a5c3338018802300440138987131605740ad8921017a2624173825112fe20bc36880f7050a231c29b84bf04de04c404f8195095603f41e0884901ce00cc1f98083123e246c14786690ce619f2008cd2f004e261c4c5815d02b6248405e898904a20afc4bf882f0da203dc6788285097e09bc6bf81311b3a04e401984410022305c5ea81d102ea18c45f582c5019608e4077808b01ee32cc01e8d71097e0614011817707f219a43398b9d06ba07ec030807d1a0a1ae4021874b0061004608080110136014405884ab01fa04240dd4141871603f209bc4bf127e0dcc27c87508213071c3b1410182ba039c1c580fc817b2624128898702ba262c0ad828506e60e741b2822706620d3c19f8221062a14640cf828d039e02c205cc471127a04da05bc691093102b60138139058a2fac0658c17046200f44c482bf19e22f540e8855502ea0f2c318808b0b860f44338845f046e0f7c05981ad010a09946c985cb0d16343467c862b1976329c33d8bdf16360b4a01fc03f0211013e1fc804f105e12d40b6846b06e202f422b405d931209440eb857300ba02dc05c80ac813b262412882bf19e203ec2388d050a360f4415583d9013a0f7c1ae80b303f606b424c8100822320bc25a811102d9020e1fc844107ea06ec0e38082827724f4682400d88fa003423341399636148a08cc119027903266788c17130e05545ea81db02ea18c40338537058a12fc25581a107122e1c2fe81f7045a261c5ea815517d6032460b8c9f04620a9465983cb01160f4c246809d06ba07ec30e8049073633e423185ed075a01e209bc53d036e12fc30641359316056c0ae8753061a1322090c121096a191205ac6690ce62662026c98702ba056c4c580b5050a16ec026830d0a7204ac3744131930e05542424115814e0452097c30908b20d6a093c833094e107c18841138b9600f40894125930e056c2a2410d82fe329c0818cbb07b218ac1ef810b0219048e2fd839081d31cec07485a68243231c0d383e708160cd203cc2370d1601e2089c3df0225047635284f68233130c1ae4115810a06b2025c0a90986012a03ec3d108be0f6403e41138166364c08981ac821b02cc2b7810d0359044e1328084821b1144042410188be170404240ef99660a941e540e1847a0f82068c23d1b0d033629083e081970bd41df40c987760efa063c2f5077902ce6e4826a814f37241db40859b920ed2041c1210a19006e187801a80ef02a4274407184a20e62037c06f06a101ae038838c80a70844029405580aa09c2030c2830181015609e8414809705bc25e4049993e02ca013c049004e032a024c00512fe12a43aa404790661d0a021c29704861d12018c91b123e145a017c80f0841006637d86f1044e21240a6401390521b4432d400d900a11d2005c97f09520702002c915131a00140358027001625fc006802f0032004c4c5830d061e03ac36981a9131209a40ae822900f603f401f80de805f20bc254866b045e175414b81490a9211ac37c84f301de012c2418030801b00644908989005e2634002897f001a015201fc2910a3900c6468810c805f26341288155074a037a006c0050016262c490820106b20334199400b8026263400288490032231c490898912fe00bc4c680050026262c00c802700d6029c4bf866b001a004c4c58019061a0c3c075800b00aa05541f5400d9242262442488c706ee0c3400684a9118e14dc208835f018e0c2c4188823123e231c29b841106be00c448d400d801a06240aa81c309ba015c0bb8061065900be02a86d1105e055407b800d931a094402480fd02c9001600c898b130215e4009898d004e0c34187897f0cd602141a1803f01d60684314802f027e0da400281eb13010016417800d0336049409185bb07d21b74142825f052e01dc0648005008d00fe042897f0af22634013891b123e00fc04281eb130100fe37c882f101e1b4414b86fd0e9a044a006c9810686060c0ae81c3050a)) (q (ReplayFast.packedGroup 6 0x4d40f58039010204940cb8c9f067a03640eb849903660b8c178807d1a0a08ac0678610803304d41c24011804e261c00680011302068409a80d6801b05cc0068011122900266ce8cf1004e305c09c80011712260458d80a90ae2261c0d081dd02ea18c426080ef011632cc4c482bf08fe0c6c0268bd50182012464f83d319f200241ec85ed07be0982008c027130e027c6978cf1182e04e40008b8913022c6c0548571034207740ba8631098203bc04582c517d635fc4c482bf08fe2f545ef867b01820f4c6b8803d07b20f7c6ce80b3035a02145ce82650cee364c30e85cb073615bc654851f0031003601380011302261c0d081dd02e635fc4bf80d70ae620bc25f8bd507f203dc48a8cf1004e305c09c80011712260458d80a90ae2261c0d081dd02ea18c426080ef0116262415f831b01820f4c15d82a5196611fc6b88d9d009a327c0248cf90bda01e4004c2c517d60eb41cf811f073500064908915004e261c4c580090a8a2c6c0eb8001131214146978251057e33c41ac813902622fac16280cb182e004464f82311b3a25fc0838d711afe00f429b88c7004a262c000820b0422009c4c38009131209444638537007a041c6bf8d710a8a2c6c0eb85051a5e0afc678813902622fac16280cb182e004464f82311b3a25fc4178031061e039c0e480eb02f62e1c5ea819d00ea02a40e8800d01f611ec5ef812f0c6219ec01185810932163c045807d066a3412018c009079100962fa81bf061a07240758b8717aa035c0ce80a903a211ec5ef86310cf6160424c808b00fa34144158471127a143c097860d004614fc2c88120803333e42f6400d97d60b14065823103a205d4318858101162c6c0938b9d1a0a0b4c05b807c80131b444bf8027131604c40008989097e261c008835902ba056c17080af0ea60dcc048809b00a6015c1b5856500ba0024678813917d60b140658c17193e08c45ea81d102ea18c42c0808b07f200f40bc8d710706153c6bf88c7026a2e1c2828d2f057e36741438699009e04f429f81fb173a126404e807d027617aa004c3f90c7a05dc49e8185010e0dc2000c921004e04c44bf800d0da220bc07b80010a8a075c01289330b26002400c863c804b009c4c3898b000215140eb80111312094400686d112fe20bc07b811b1afe231c6598c9f026236746b88024803323540574001922a00344c58001007a35c400882a5004e04e44c5813117d60b140658c17193e08c465983cb19e2022c4c482bf130e2f540e881750c62019c1e9815d02b612fc00686d112fe20bc07b811b1afe231c6ce8849061a0dac073803301d60144220801903ae0fe41fa8177029a061408e4019930e056c07584bf1312094415f8cf101621ba42558b870376071c09e81fb009233e42f6823707be02cc0d6808504ca364c2e5856f0d1634bc68684b705be00fc6824001837e0d5c01384bf1312094400686d112fe20bc07b813109f200040eb875102a50006006802709f204c425f898904a21b444bf882f01ee01040138987131201c4006898b09f200f46b8801119e2305c098813917aa07440ba863100ce0944368811b1afe0a945f582c50196327c1188cb30796022c6ce897f08ca17f400c8027026217f44bf8465002226244c3800d0da2046c6bf82a502722fac16280cb182e327c1188cb3079633c404582bf1b3a067c21580b1013e12b40008d2f00fa341435c893d0bc6193401a4019803206941ca8081032a02c41c58b87013e12b458d8001127e02a4697864d03f6043435c85e3006900664bf8027131604c425f83f90ce619a400681bf069e14dc4c482510da220bc46387250032063c48f837902a600c44348889049d010620084fb02a500fe145827e801b24540138987131600342a281d70dba26241288cb30022327c0988d9d12fe041c6b88d7f118e20bc07b8025804616442c783c9061a0c3c07581110a1e34145ce80ac80470f2442480ba801b245400888c7004e305c4c581310272261c5ea81d102ea18c40ad815d07ca34bc36e897f105e03dc4c482bf19e22fac16280cb193e08c4006884900b60c0c1bb802502f211046828471127a02e4287864d00c205da006c011007a0a940138139131604c45f582c50196305c64f823119660f2c678808b13120afc4c38bd503a205d4318806707a6056c0ae83e51a5e1b744bf882f01ee12fc6ce8d7107b200fc0eb81b903620fe458d8023008235c4463803d04a20afc0d783950716103449f8d7f0c7a1d4403e83770d3e234c4688881001a3412020c063067a2e1c05481fb009233e42f6856f019a02cc0d6808504ca364c02085ca80c7262400888c704a200640af402380220a94013813902622fac16280cb182e327c1188cb3079633c40458989057e36744bf86bf0ebe35fc0118400807f004415280270272262c0988beb058a032c60b8c9f046232cc1e58cf1011626244c38bd503a205d4318806702b605741f28d2f0dba35c401e897f105e12fc1288d9d00d2262412882bf130e06941ca80b107161034031803e80d301a44c48251073a0e2c07e406980f635c4008803d19e2009c60b898b026204e45ea81d102ea18c4033897f054a2fac16280cb193e08c465983cb0116262412882bf1b3a0d3c19b806900fe04cc2a0824f02a501fe03f80f701720a8c15a407f9a0a010403e407b80f6) (q (ReplayFast.packedGroup 6 0x212418182510aea24fc02040758b1a24f407f897e80bb26140088005130500ee287880f0c96113c24d85bf0a960c7c19a402b8022003c4c2807500ee009c292895301fa0592013ca0d12a2252c4c180030076192c24b8a0d101e00ac42483fd0da21cf42048026805701e40158983092e24f44c5880f02ee1a7c02e85030d621b7429f83870812145201dc0130da220a435c803b0a12141c48d8516804f124c013407981aa25fa015c4970b1a203c506864b00c2030c01583e70a7e18842de82ce80ef2614292800f0022254c4c5830301e501d60088985000a260a034c84909f101761ac80ae8023003c00888e8804f11e421d81768013113c0044011930a00444c08027001e182c2168989074a09442ba4027930a203c00889810826196402d8075131601a44c1897f08e2017418186d10e6e0c1c013405d931600444c08069182e327c58283b9170e04f42b880c7046226140ba86310b0225fc22a8cf101162e7458d80770cf612640268ca7092210dc2a1880f0cb2138403a84711056104c02d800f00a636744c188c71ae22fac4c3893d0a1e191413384d900ba34bc1ec80230ade013c67c8547047e120429580e3017d01763f980a501460b5402e856b01ce09da03ac98b00222604034800f130a36745ce8c17170e341412882bf020e203c64f8b05077204f42b880c7046205d43188581124233c404583d1007a35fc4638d7117d6104c32c897f1636124403b84e10cf6329c24c807d007234bc68687f319f2124c2a3852b047d01a64c2843280bb029405180d2804f124421b880f002a01143688377088219340b6840909661c4427a80ed06d203c448d891f02a202d426b4011930a1494008800f04a20e942ba4011930a262c03a8525057e35c44bf84eb1636305c64f8b0507722fac16280cb13062e74118804b0ae2004403c86310cf616046538583042e009c3318069193e261460b898b12fe2c6c00780750a4a2c142758983009601e433d8ca717d62e740138663058a0ee406582310ae2004431885810b06085c6b8807b130e260c0cb852500b901ee6978d9d124233c424c805e80d30264231804d19f6013c11b8d9d00461a2c1d68cf11241017e0268068804f009c162897f09d62c6c60b8b0507362f5402f407997aa2f7a03ac30301e610ca02ec263041a0d6422e82f905e60d34199830d0ac60b5c1a082d90cde15d200ec97f09d62c6c6828c9f160a2e7401a839b0cc6042c11b83df016606b404282651b26172c038859519f2001c00e8cf0804b24f434f8503025a14fc15e401d88aa2e22007c00f130a245200cc749051203b43b0400d9aea092c06883b1003200346ca801c801f003c0128445130a00144c1405987ea05dc16680ae804b26144c1800f00ba009403a80030a4a096402c40399ae200e202cc93d00f20164020407984da004a00bc93d036e005c02040758a4a0964123402993060ee45ce811917aa2f7a012c985001e00144c1401197aa11ea007c00f101e1b4417d897e801f305c4c3800f130200444c1898904b200941bd80a3014a262c1d28500804b01744c08011131233c465982a5193e2c141dc8b87027a15c406382310796022c58d898500ee0aa43188067009a25fc02986591ae219ec0248cf9009e08dc6ce8025004601c4419893d08e21ae440786d109220dfc287878100521914074884904ce0b5427c4025931600444c48259020d003e012898b001e00944c48bd5007e0ee40e88d9d19e235c460b805d054a32cc4c28c9f17d60b1406582310796022c03a898b004a262412c810680eb05d43188067009a19ec0248cf9009e08dc0118983173a11fc013861d0736118c1d68074801f26244c382590a16003c1868689130501d615f868a80e3341415f81c4804b262c038805d004a25fc24885b480e3261c131850b001e0c343448982804b262c6ce897f04c6041c5828011171213ac68282a51966305c64f83b9027a15c4063823107960e0431885c30d3a2fac6b88983173a11fc58d81fd0696329c024810308c6009202ec05d130a248202ec97f00ba203c24882f680d30f6467c8023009e15ba031c99701b20b740d1825480bb01744c48259130a0e9406f4061881e10ec062871480bb26244c5880f130a260c4bf82f906b2083412c862d037e17140578849061a158c2488437072e099c0b4817707ea14d406f8869127e1a6431e85b30936185202dc44905fd014e271898080a30eb4044404f857e17b2026c2bf07a500e622f868b0071010645585e6807f25fc2758b1b160a2f7c025898280532604463841309c21a8419383f50d3e00a419240258216009201cc237004500d65828b1b004e017a019c4f10c4900863328020806307440634027960a02aa012c2370b2a008e6bf81128037037467c40199aea0ec401e8d9080231a8c46386ca801b00f4066400989de133a000c9210da20034424898904a2009c4c38001130206844bf898b02620c0c186830f1afe35c405880eb039215cc01e8193097e057409a83f9054a20bc00480f71a5e0b7c31b801b00a204ac2e283da801b2454013898713120034000898104a200646788027182e04e40008b8913022c6c0548571130e06840ee81750c6213044c48bd517be19ec1d4808b002200f46b88071013e34bc00684ad012e05cc6bf82bf073a262c6ce834708e6) (ReplayFast.packedGroup 6 0x7445c4813d094211ec318802d074a0b145f5843f05360ea401c805d07360094010803d1ae20e846bf898b0066017c01b82071a5e008c48a40378072261401683a5058a260c0028c1717d62e245ea805d07360ee40e8813d08f618c421f829b004a00cc02f897f105e001c25083a90042124401e8d71074235fc49f898113160d0c4c38425084e0b2c0eb8331006e0dd40c880230a5a34ba01cc989130a2482016c0071302260c0f589851316260c002898700720944003802d041208140e180de805b00e401e8d71130a260c0028c1707722f540e88b89027a11ec31884a101de32cc16289811316001c1a18987067235fc01f815506362fac0bf802100760e0c02e839b0066017c490823719e20f7c00d80710b9600b40d68027010900fe4c2803904a2037a01dc0071302173201cc9851312248201bc98b000e0dcc0ae815b050a139a010cd05057e0a9401040339966186c019401b9966006a019c2a50a25007e15f801e804715bc12d83df004606b42e58027010900be1dc8119130500b66c980a68053364c0cc40279b261b12012cca90b05008e6ce80b280431a741e8401f879e0f4a00ec02913090066039806e802b08e4077400f894203ba006c04b1305002e32c8413101e016a003c98b001e001c0058985003a1494128800d002a212400840158a4a09442ef4011927a0102003c01d000e0ae44c6400b9306001c0088985000625fc368800a8023001c008898d003a260c4c28015008a0ddc1d781e28023007415c80068017002c00e86b9130a001c325848f0031003e00886d1000e26144c180030c96007449e800b001e12fc0148829123e004c14b842312360082008c01f13062614003872d008a007449e8023127a00444bf4023901e127401783ed08d200ea00fc01d000e0ae44c6401d930a001c0028982801b0c0c2ef40079b3a26140078987004a05540038093011e009c00582a51966305c64f83b917aa00c411883cb03a205d431885c30d3a0b145f5815b02ba12fc4c18b9d023207ec653804901ea003464f800b1966305c4c2800f130e00940aa83b917aa07440ba86310b86260c5ce811903f6012465380f51b3a001c01382a5006208c41e5869d02b6057425f86b9127a007429e898b07ca063402080690b4d0076697827b127a14f435c89830e1a24844558369123e246c09f801d021e1b440eb801506aa228c147814f02c200da00ecd71006500364c08b87082619642408123045a2624678861d009a33e41cd804f08c61ae429e893d04f60aec006898113160f940c688c7020a22640348324801b34bc40786d1105215bc028831904b6038400681d701fa260429886590826262c4c1830302360d4c35f88c90a5e1444203810f02660d5418e828f005a0b0c12e8161048a0e3a006cd7f0c76364c132811511d207ca003c98512421b44678800d05120074678800b130a003c4c3802502aa305c5ea803f0cf6012467c897f09d600341448039004e203c21e836d1712007c003401d803a2602006c0390016003c0128985004e12fc04680950052007c0b3865913022e2418d804919f2001e00582a51966305c64f8b050772261c007802517aa00c411883cb130a05540e881750c62170c34e852500ce01346b8804f046e36741628beb02b6057458d800d000e260c69783ad031a1a2c0114039930a2452014c44f09f900360058c17130a003c4c3802502aa2c141dc8bd503a205d431880670a4a013c2b782a51966327c01882310796170c34e804d1ae20f641628beb12fe2c6c2758983173a001c23f81f900a20032013c027130a2482013cd0500160a946598c17193e0ee44c3800f004a2f540188231079626140aa81d102ea18c42e1869d13120afc1e88cf100ce367401380570072343467c8049005219ea02bc98b060605ca023c983173a011a013c02511d200944bf837f11d500960158984803b1b4421e400b930a24844c58025003a261c03b8985001e002c36e820d02ae03e4013801d004a01dc4c1800b0dba003c0ab8987093a2614325880f00c209b4022801500ea045a013c075004d002e03b898303aa261400e8987000600944bf882b0015009600e8985130e00144c1401d80ee0074007815b02ba0b844c183590b8a26140aa807b10920c0c073802500ae24f403c897e80f7003c0ae815b05c20d1c4c14079930a003c25f8491086e11c406d401d80ee003c4c482bf1a0a26140aa83b917aa07440ba8cf1193e00745c3813d13060ca40028c1703f6329c24c8c9f0772003c5ea8031130a05540e88175078a2e1c09e83290b02022c1e88983058a056c0ae82e117d636740ea8429070600e46868cf90a8e00d41cd401d931201dc03c8d71001e0afc6828c9f07722f54018898502aa07440ba83c5058a2fac6788983173a001408c8c1703f60ca465385810b06022c1e8803d003a003c0ad815d05c2075200ecd7f1b3a007203cc00f02ba056c1c182e1068e260a03bc02b1309017e68282bf08bd0176582897f163613ac1584035973a260c4bf84eb0069011e23f85ac80672624678805e80330064023400f930a003c4c689148057263448a4017806625fa008c58d0bf614f4243400f930a00ac008800f00ba01dc03c852512a60bbc49f83a51306000c2c68423002e18842c340798a4a09441234077930a003c4c585250056)))) (q (q (ReplayFast.packedGroup 5 0x21240188015007a35c4007800712fe2c6c2758223001a081c697801b12290036002882912fe24f44c580070686261424b86b900ca003432f806b0a7e158442f4021931626040038b0507722f5401881d1130a007c0ba82c517d62e2409e843f0d520054659803d1ae21954678800f12fe2c6c02e84eb13062e74327847f018205fc1118021040e34bc1378d7f00362452010c4e7000d007e007801f01fa18e2004c00900b1007e4c28914803732cc00d861b009e007c011400f8a4a2612002c985000a00aa006c98b000e0d0c2134005930a00843098cf11a0a00b415f8983000a305c1dc8bd503a200345c3813d094211ec31881fb07520c044c38155058a262c003815d02b60a145f5803d1ae201741cd8025004e0904338805f04de10a46bf830d070607fc0074027930a260c0028987004205541628c1717d600345c38bd500ba0e6c3098cf11a0a00b415f83b903a204f4250847b0c6207ec1d48301000e00f46b880c10036017c0388237019a09bc6bf85cb004e00a40d68085122900864c58983130a00144c38c17160a0ee45ea81d1001a2e1c09e847b0c62128401682bf007a35c4682800712fe2c6c2758055058a15f414d8cf107520c040108241040209bc21485f51afe0c340ff8d2f006626140168251074a037a019cbeb00ba0e6c012867100be008c48a4021930a260c0028c17160a0ee45ea81d1001a2e1c09e84a108f618c458d897f09d60154162829b0752341401682bf0afa33c4180803d1ae2001c060805f046e09bc6bf83df004226140168251074a037a010cbeb00ba0e6c00d80710b96009c01481ad010a2452007cd2f00450036003898303d6260c4c28005004225fc2be8cf11a0a00b415f8c17160a0ee45ea81d1163613ac00684a108f618c400781fb07520c04003898b130e05740ad8285084a01b46bf8659097e0074248834304a200f46b880c1105e109c02f8017122a0284011844102ee173469781bb030a0c34073836b0ac6071c072400f93062614002897f0afa33c460b8b0507722f540e88b1b09d6003423d8631005a0afc01e8d711316341400382c50066081c1008d2f001e0c041378d7f006e26140168251074a037a01bcbeb087e0a6c060805f00462452019c983000e07ac4c18985000a25fc2be8cf11a0a00b415f8c17160a0ee45ea81d1163613ac00684a108f618c4162825100662fac21f829b07520c044c580070686261c19c8d7f032e0b9401e8d710182017c48a80430b9a116c011830d061e0d5c69782db0ac60bb4337839300c500ce4c283a501bd00b64c28921131100864c18007130207ac00389851306001460b83b917aa) (ReplayFast.packedGroup 3 0x143c29784130a8619140de84f50afe02d2007c0070012262c4c18359062500364c2800f122a03f431c4009803e00340078985000e262c00e83b917aa00c40e88175058a2fac0028303173a00bc21f86a9002a260c6bf893d1092010432c88290d7232cc01e8d710caa33c44bf80350922193c00b80c102fe008460b839b0b16006c69782070011008600280030ea900764c2800d0cb2001424b88290d72001c4bf84911306005c137822711aa01ac32f83fd0c8e07642ed801c801b261400f8981004232cc1628b0507722f540e8817517d62e2409e843f0d52262c18180470c9e05fc32a8cf10182260c23f8b9d1afe)) (q (ReplayFast.packedGroup 2 0x3e48a898c8007001c1378002801b00340048986801b002c00381eb1305002e4c080530aae2604002800b001900060008982801b006419a4001800200aa004c009131a261448a4009800a261424b893d1316001c004820112fe20ac248847113060d64006800f1302196429b88c71236247c40780af00a6) (q (ReplayFast.packedGroup 1 0xd0c35f8011000a0052008c26d0021000e00189868023262c0038343000a20a435c873b0ebe21240088012802b1b74269842709bd002e004800b130d) (ReplayFast.packedGroup 0 0x9850002003c0048983000600140068497130e002c4c58983000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2004a00800a000008040002000000004000010008000000010040040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2004a00800a000008040002000000004000010008000000010040040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2004a00800a000008040002000000004000010008000000010040040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 42, 52, 87, 100, 122, 157, 174, 183, 205, 207, 219, 229, 231, 234, 245] 0x2004a00800a000008040002000000004000010008000000010040040000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 122 ≠ false
    have hv : Q7.OrbitH7.ext p d 122 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
