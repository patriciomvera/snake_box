import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x7a0d416825)) (.fork (leaf 0x13623445883) (leaf 0x15787e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x10ae0e264)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd95ab248)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13e675282)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xba56d236)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a844)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf15db256)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x15deb4294)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1722dc5a8b3)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11562326a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xe45c124e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x14c69128a)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xca58d240)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x132e5e27c)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xff5f73ec)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14f8ee)) (leaf 0x79072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 25 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 44 5 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 7 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xee1cc33863)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x110619268)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xdf5b724c)) (leaf 0x1da2f45688d)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x145683504)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xc357f23c)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13c848)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12e82c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x164ec2298)) (leaf 0x2023fc778bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xb255d2b8)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11be3026e)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xe9dcc252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xd1d9c336)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e684ce)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1318b2)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x2022043f841) (leaf 0x1538f6)) (leaf 0x13a2340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 27 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 5 4 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 51 5 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 30 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 9 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xba15426845)) (.fork (leaf 0x15a2744680d) (leaf 0x2b9))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10d613424)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xdc5b1360)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x141e7c4f6)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0xbf57723a)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x126e46274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xf55e3258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x160eba296)) (leaf 0x2023e47a8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x117e2844e)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xe6dc638a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x14f69728c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0xce595242)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x134e624c2)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1025fd3f8)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x102a03) (leaf 0x1518f2)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 50 4 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 29 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 45 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be35c4f897)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13583a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12781e)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x148e8a288)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc6d8623e)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13d8ca)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xfcdf225c)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x168eca592)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xb6565234)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11fe38270)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xeddd4254)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x108a0f) (leaf 0x149862)) (leaf 0x1f23d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0xd5da4246)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13ae6e4da)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1328b4)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x1558fa)) (leaf 0x13e25c0f817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 6 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1622b41882d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x10c611266)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xdb5af24a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x142854)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xbd5732e4)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x125643484)) (leaf 0x1be36c6585b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x12c8a8)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x15eeb6294)) (leaf 0x1ee39c6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x116e2626c)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe5dc4250)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14d69328a)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x121812)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x133e604be)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x130830)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x1508f0)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 44 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023f44087d)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11161b268)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xe05b924c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x146685508)) (leaf 0x1e23b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xc4d82302)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x109159) (leaf 0x12ce52278)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xfb5ef3dc)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x165ec4298)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xb4561234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11de34270)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12a824)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1566a5290)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x123896)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1408d0)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x106605262)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x1548f8)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 27 6 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2444788b) (leaf 0x63e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10e615428)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xdd5b3364)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x142e7e4fa)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xc157b2f4)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x128e4a276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf7de825a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1626bd296)) (leaf 0x2023f4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1de3ac738e3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1378be)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xe7dc838e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14785e)) (leaf 0x1e638c69873)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x122894)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e664ca)) (leaf 0x1ea3b4728a5))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1035ff3fc)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1021fc3d877) (leaf 0x1528f4)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(finish h)⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 41 7 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 4 7 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 50 7 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec4f89b)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11462126a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe35bf24e)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x149e8c288)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xc8589310)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130e5a27a)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xfe5f525e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x10a177) (leaf 0x14e8ec)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xb8569236)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x121e3c272)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12b826)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x15aeae292)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x124898)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x13be704de)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x109e0c264)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x15226444809) (leaf 0x15687c)) (leaf 0xbe16c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 14 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 25 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xde19c17827)) (.fork (leaf 0x19623c45883) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x104147) (leaf 0x133836)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x12581a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13f677282)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xbc5712e0)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x124e42274)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xf25dd256)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x15e6b5294)) (leaf 0x1fe3dc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13683c)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x128820)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14ce9228a)) (leaf 0x3dc3f8780ef1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xcb58f240)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x13365f4bc)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xffdf83ee)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1706d929e)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 26 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 18 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 44 6 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023c440871)) (leaf 0x11018f)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x110e1a268)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdfdb824c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x145e84506)) (leaf 0x3e8770ec1d63886506a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xc3d802fe)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12be50278)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xfadee25c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1656c3298)) (leaf 0x2023f470881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xb355f2bc)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x138840)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xeadce252)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x148860)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xd2d9e33a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1386694d0)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x105e04262)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x20220430841) (leaf 0x17e6f52a6)) (leaf 0x7e0bc0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 5 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xa213c2684b)) (.fork (leaf 0x10f18d) (leaf 0x2bd))) (.fork (.fork (leaf 0xd214424809) (leaf 0x10de14426)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xdcdb2362)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x10a163) (leaf 0x14267d4f8)) (leaf 0x1de3b47586b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xc05792f0)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13b8c6)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x161ebc296)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da3ac728e3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x118e2a26c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xe75c738c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x15069928c)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xcf597242)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13666527e)) (leaf 0x1da3a4728a5))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x102dfe3fa)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x10817b) (leaf 0x1776e72a2)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(bitC h 48 0 4 (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 29 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14227c4e89b)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xda14426845) (leaf 0x113e2026a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xe2dbe24e)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14968b288)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0xc758730c)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12fe5827a)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x12f82e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1696cb594)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11b806)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1398c2)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xee5d53a8)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x159eac292)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xd65a5348)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x10960b264)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1857032aa)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(inc h 14 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 52 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 10 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(inc h 25 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xea1cc1a833)) (.fork (leaf 0x15a2744688b) (leaf 0x2b5))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10ce12422)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xdbdb035e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b284)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x11d80a)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xb215422815) (leaf 0x125e44486)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xf45e1258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x14b866)) (leaf 0x1ee35c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c6b8c7)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11762744c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe65c5388)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14685c)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xcd593242)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1346614c0)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x101dfc260)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x173ee02a0)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 33 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 29 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2bc4f88f)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x111e1c268)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xe0dba24c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1448d8)) (leaf 0x1fa3b4758e5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x11f88e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12de54278)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xfbdf03de)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14d86a)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xb5563234)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11ee36270)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xecdd2254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x1576a7290)) (leaf 0x1ea3cc72875)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd4da2246)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x13a66d4d8)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x107607262)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x181efc2a8)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 31 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xf61cc2d853)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1348b8)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12689c)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x144e82286)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11e88c)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf8dea25a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x14c868)) (leaf 0x2023fc7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xb155b2b4)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11ae2e26e)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1298a2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x152e9e28e)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xd159b244)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1376674cc)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x103e003fe)) (leaf 0x3783f0600bd1682b04e03c)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x17aeee2a4)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 30 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 23 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de39c578a7)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xda17426845) (leaf 0x114e2226a)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xe3dc024e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x102169) (leaf 0x1458da)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x120890)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x13e84c)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x16ced229c)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xb956b236)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x122e3e272)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf05d9256)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x14a864)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd85a9248)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1418d2)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x10a60d264)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1887092ac)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 28 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 44 1 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 25 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15a29416825)) (.fork (leaf 0x19623445883) (leaf 0x1578fe))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x10ae0e41a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0xd9dac248)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13ee76282)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xbbd702de)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13a8c4)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xf1ddc256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x15deb4566)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5a8b3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x115623444)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe45c1380)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14c691520)) (leaf 0x1fe3bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xcad8e240)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13365f27c)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xffdf825e)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x16fed829e)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 25 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 14 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 54 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xf61cc35863)) (leaf 0x31c3385709011e2284300e)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x110619430)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xdf5b736c)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x145e84286)) (leaf 0x3e8770ec1d63885506a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xc357f2fc)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13c8c8)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x12e8ac)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x164ec2582)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xb2d5e2ba)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11c63126e)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xea5cd252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xd259d338)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x105603262)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x17def42a6)) (leaf 0xda1341680d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(low h 71 [72, 69, 67, 87, 103, 7] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 42 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 51 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 30 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xde19c27847)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x2bb))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10de14266)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xdcdb224a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x107163) (leaf 0x14267d284)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xbfd782ee)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13b846)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1616bb296)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11862926c)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xe75c7250)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x14fe9828c)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xced96242)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13f8ce)) (leaf 0x1ea3b4748e5))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x102dfe260)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x104a07) (leaf 0x176ee62a2)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 45 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee35c5b897)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xba14426845) (leaf 0x11361f26a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0xe25bd24e)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x148e8a512)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xc758723e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x12f65727a)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5989b)) (.fork (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1696cb29a)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xb6d66234)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x139842)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xee5d5254)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x1498e2)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0xd5da4346)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x13b66f280)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x108e0a264)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x13224444809) (leaf 0x184f022aa)) (leaf 0x4207c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(inc h 14 3 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 6 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩,⟨⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2444688b) (leaf 0x2b3))) (.fork (.fork (leaf 0xb212423809) (leaf 0x10ce12266)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xdbdb024a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1428d4)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xbdd742e6)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x125e44274)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xf3de0258)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x15eeb656a)) (leaf 0x1ee39c5b877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3946a8c5)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11762726c)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe65c5250)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14d693524)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x121892)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13466127c)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1308b0)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x1736df2a0)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 29 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 55 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023fc4087f)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11161b434)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xe05b9370)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x144858)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x11f80e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x12d653278)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xfbdf025c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x165ec4586)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xb4d62234)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11e635270)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12a8a4)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x156ea6290)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xd45a1246)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a66d280)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x106e06262)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1816fb2a8)) (leaf 0x7a0d40e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 31 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xea1cc2a853)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x134838)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12681c)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x143856)) (leaf 0x1d638c6586b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11e80c)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xf85e925a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1626bd578)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0xb0d5a2b2)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11a62d26e)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x129822)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x1478de)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd0d9a244)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13766727e)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x103e00260)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x17a6ed2a4)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 50 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 30 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da394568a5)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x114621440)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xe35bf37c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x149e8c516)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x120810)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x10c177) (leaf 0x16c6d129c)) (leaf 0x6704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xb8d6a236)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xb615429813) (leaf 0x12263d272)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12b8a6)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x15b6af292)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd7da8248)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x141852)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x109e0c416)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0x19226444809) (leaf 0x1568fc)) (leaf 0x13e26c0f81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 28 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 14 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 53 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x620bc1682b)) (.fork (leaf 0x19626c45883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1338b6)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x12589a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13f6774ec)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xbcd722e2)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x125643274)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x12c828)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x15e6b5568)) (leaf 0x1fe3dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1368bc)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1288a0)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14ce92522)) (leaf 0x1101ef)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcbd9031e)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x133e6027c)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1005f93f0)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x150870)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 44 6 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023e440879)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x110e1a432)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xdfdb836e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x146685286)) (leaf 0x3e8770ec1d6388650aa)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xc4581300)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x12c651278)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xfb5ef25c)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1656c3584)) (leaf 0x20238460881))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11a804)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xeb5cf252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1488e0)) (leaf 0x1f23d4798e5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x123816)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x140850)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x105e04406)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x154878)) (leaf 0xbe13c0f80f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 27 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 13 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 42 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 51 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xba16c2684b)) (.fork (leaf 0x13e2444788b) (leaf 0x2bf))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x10e615266)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xdd5b324a)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x142e7e284)) (leaf 0x1de3ac7186b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xc0d7a2f2)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x128649276)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf75e725a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x161ebc576)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ea3cc728e3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x13783e)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0xe7dc8250)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x150e9a28c)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x122814)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x136e6627e)) (leaf 0x1ea3a4728a5))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1035ff260)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x152874)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 41 7 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2ec4e89b)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x113e2043e)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe2dbe37a)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14968b514)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc7d8830e)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13065927a)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x12f8ae)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x108177) (leaf 0x14e86c)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xb7d68236)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xb615429843) (leaf 0x12163b272)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xeedd63aa)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x15a6ad292)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x124818)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13be70280)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0x10960b414)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0x19224444809) (leaf 0x185703604)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(prev h 25 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x20230440841)) (.fork (leaf 0x15a2744888d) (leaf 0x2b7))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10d613266)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xdc5b124a)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x141e7c284)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x11d88a)) (leaf 0x1ba2f44e89b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14b8e6)) (leaf 0x2023e47b8e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a8d3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xbe14427847) (leaf 0x117e2826c)) (leaf 0x1ea35469855))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe6dc6250)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1468dc)) (leaf 0x2023c4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xcdd94242)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134e6227c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x151872)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 12 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [77, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 29 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3544e895)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x111e1c436)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xe0dba372)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x148689288)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xc658523e)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13d84a)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xfc5f13e0)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x168eca29a)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xb5d64234)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f637270)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xed5d3254)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xd55a3246)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x13ae6e280)) (leaf 0x1ee3bc738a7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10760740c)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x15587a)) (leaf 0xea1541a815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 13 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 31 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x20238440861)) (leaf 0x13e23c4580f)) (.fork (.fork (leaf 0xb613425843) (leaf 0x10fe18268)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xdedb624c)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x145683286)) (leaf 0x3e8760eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xc2d7e23c)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12a64d276)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf95eb25a)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14c8e8)) (leaf 0x2023fc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xb1d5c2b6)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11b62f26e)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xe95cb252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd1d9c244)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e6827e)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x131832)) (leaf 0x10e1bd)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153876)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 71 [69, 79, 7] (by decide))⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 127 [128, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 30 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 9 5 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee39c5b8a7)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xda1342280d) (leaf 0x114e22442)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe3dc037e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x10a169) (leaf 0x14be9028a)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xc9d8c240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e8cc)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xff5f725e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x14f86e)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb9d6c236)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x12363f272)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf0dda256)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x15d6b3294)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd8daa248)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13de74282)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x10a60d418)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x188f0a2ac)) (leaf 0x14227c1081f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 28 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 14 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 44 4 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 7 3 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 25 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb946eac07b0185374e140827f1a693746133826d1a71373e6048c189b0b361453f4dcd9b0a29f26e5cd8514f537266c28a789b8f361453b4d6b9ad6264a6e2cd6b1321370e6b5898e9b8335ac4c64dbf9ad6262a6b2cd65130936f66b289829b7735944c04db99aca25fa6dbcd6512f935a66b489669b6b35a44b24db39ad2258a6d8cd6912c136be6b4895e9b5b35f44ab4dab9ace24026d4cd6711fd369e6b388fc9b4b359c47d4da39ae6237a6b6cd6d119d36866b688cc9adf35bc4604d639ade22fa6bbc8b11aee358c4514d9f9aee227a6cec7af0845366e3d584129b331eb41014d978f5207ca6cac7a90205364e3d680569b230b5c1624d8f8f6a0d741b187bf1b1b13dc29f4d8b89ae13643e64d8980a2013402784b90be21ed26c3ca930c2e2a526c2ca731a8629d26c1c15b0f69360639f87b500a61eea6afc6c70d9234da6acc8d711b2356e22580870f7935a64ad8d4112b935964bc897b1ac3358428187b69ac31ed408787b70a0a1efa6aec969100625aa6b5c9871a9226226bdc947128a246c3fe891c9aff033c4984d7d9afa25044988d711afa35d46b389411afe23c448089131afa359c6b989411afe250c494892b1236247448788ff1af623ba6b8c9050ff6241a6bfc93111ce1fc44744d7d9afa35fc6b389031aea23d46b888e51ada23546b58d5d1ac235946b48d5b1ab2305c60a88649ab335644394d5b9ab622026b4cd69111535966b288989ac335844544d5d9aba22e26b5cd6b118d35fe6b38d751ae635b46b789171232241c48088f111e623a447088cf118235fc6b18d5f1142228c44e88911992223a6bfc8b1096e22b26becd671aea35cc496892f123624746bc8913120223cc6bdc8df11ae1fb446c4d79923a246c48287f7120d35de6bb888d1a7a223a6bbcd5f1121359e47b8d4711f135d66b98d7111c535ce6b98d751ace358c6af88b3116a22b445088a3113a2244663888e9aeb35bc4614d739ada23426b8cd711ade35ac4624d719ada234a6b7c8bb1a8a22f26b6c8c91a7e232a6b5cd5d1ace22da6aecd611aba229a6b0cd651ac2225a6b2cd691aca22226b4cd691ad6305460988629ad735644384d699ab621fa6b3cd5d1ac622926aecd611aba22526b0cd651ac2221a6b2cd651ace304c60888609acf35644374d659ab621f26b1cd5d1abe224a6aecd611aba22126b0cd611ac63044607885e9ac735644364d619ab621ea6afcd5d1106357c6b08c0d1816216a6b0cd5910d1357e6ad88769abb35746af8c0f181a21726afcd5910d5357643c8d5b8f5a21d26acc7a910cd355e004882b0015355600488290015354e00488270015354600488250015353e004881f00153536004880f0015352e00287dd000d352600287db000d351e00287d9000d351600287d7000d350e00087d50005350600087d3000534fe00087d1000534f600087cf000534ee3d787ab0f9134e63d687a90f8d34de3d587af0f8934d63d487ad0f8534ce00587a7001134c600587a5001134be3d0800a9a5b1e7c0054d2b8f3a002a694c7990015349e3c8800a9a4b1e3c0054d238e9e002a690c74d0015347e3a5800a9a3b1d240054d1b8d56002a68cc61f000d345e30e80069a2b186c0034d138c32001a688c6050005343e30180029a1b18040014d0b8bfe000a684c5fd0005341e2fd80029a0b17e40054d038bee002a680c5f5001533fe28a800699fb144c0034cfb8a22001a67cc50f000d33de286800699eb142c0034cf38a12001a678c507000d33be26f800299db13740014ceb88ca001a674c463000d339e230800699cb117c0034ce38876000a670c4390005337e21b800299bb10cc0034cdb8862001a66cc42f000d335e216800699ab10ac0034cd38852001a668c427000d333e2038002999b10140014ccb8806000a664c4010005331e1ff8002998b001c1fe80049987001c1fd80049983001c1fc8004997f001c1fb8004997b001c1fa80049977001c1f980049973000c1f88000996f000c1f78000996b000c1f680009967000c1f580009963000c1f48000995f000c1f38000995b00241f2800a995700241f1800a995300241f0800a994f0f740044ca587b60022651c3d9001132861df8008993f0ef40044c9d86e6002264dc2fb0011326617c8008992f08540024c9584260012649c211000932461078004991f08340024c8d84160012645c209000932261038004990f079c0004c8583ca0002641c1e3000132060ef800898ff07740044c7d83b6002263dc1d9001131e60eb800898ef04840024c75823e0012639c11d000931c608d800498df04640024c6d822e0012635c115000931a6089800498cf04440024c6581ee0002631c0f500013186053800498bf02940024c5d8146001262dc0a10009316604f800498af02740024c5581360012629c0990009314604b8004989f02540024c4d80e60002625c071000131260378000988f01ac0024c4580d20012621c067000931060328004987f018c0024c3d80c2001261dc05f000930e602e8004986f00ac0004c3580520002619c027000130c60028025000d30be0028023000d30b60028021000d30ae002801f000d30a6002801d000d309e002801b000d309600080170005308e00080150005308600080130005307e000801100053076000800f0005306e000800d0005) (q (ReplayFast.packedGroup 6 0x1eca794c5250f653c9e6aa879a9e4b098c3dd4f2384b21eea790c7610f81355e6ab87a29e3f1d6c3e04f1d8ec61f0278dc75f0f813c5e3ae87c09e330e443e04d719a7e10f2767cd5707bd3c0601f87b89b6736cc780894f12a2251c4a28d7b1d9e3c044a78945099e251a767c7b101ba24c449a89211d9e35b648280b7120d3c067808d6d126235c46b689311e323c0478b8ecf124624246d28eb51ab236846b18ecb1b3e226c3f0889c9e3335b44988f010f6224744908f171d9d35c648d89211ae23b3a78bc9050162241a78acb2b1cba2cb2789c1450f653c46113822f1a693c3e3e087810ae23a9a786c0bb017234d2785c7b10b9211246fa4f098ab637aa783c9c90a9a272a6c6c7b50a8a3632782c7b51bce33c42a48d3a9d973b2c4574d6d9ada24e275fcebf17b93c0e75f8bda9e0335b449d4d599ab2236a75aceb511d53bfe39b8722988f1ee401d8c4704893bf610c87ba9df32efc5e08ef906d61efa77dc7bb04020da473e4ef9977e1d045e04ef795ce09bc5744ef59436168c50e4ef3965619e45964ef19436169c50e4eef8f72090c64782449ddb1ed42f5841b0a813bae2aa81811a76352c69c4ee994b217bc52b4ee78b1a1eda772c2c30fea0b32771c2470f713b863d880c30fe6030276fc5eb0b693b7624085b49db70d8c3dd4ed982c61ed276bc10d0f6e17943da4ed58592205c1614ed38f7608641788e9e9da319d433887cc9aef1ec406587df018d37fe3db845b1bfd36b61b08129069135fe17882f31af3116c25c4e379c6e1f026b3c7b50a02399a6bacd651cd135ce14f86790f7935f62108da984be1eea6d5c32b0f7d35a669e84089acb040427887b29ad718ec31b8d369abb2b9c1398ae89d9b3b346ae8d6b1aca36d44bb8d691b5636a46be8d731aea359c4ab894512b224146bc8d7f120e24144a3894511ae236405e84870f6135fe46f88f31afe241c4a384af11d135fe48088ef11fe24544948d7f127936a66d4890f1b5a35ec4924dab9b5a35ec6d58929127e35f44ac4d5d932a267a766c9b313623b344d08d5d13453b366da89731b7a37146b7c995133936d66da8d6f1ada24fc7668dab125535be4aa8d6d127224c44a989470ffe25126b6cecd124e24946bc8ecf9b4e242a766cda71b5224426d3cda71d9a3b3c6b68d6f1d9635da767cd5911b93b3675a88ec9d971eec76588ad084222aa765c7b5115a01544554ec994ca35345334ec79542352c5514ec58f762abc1168ab09d872d643548b5a9d831ee47608bb70e6a2ee2760c7b3176e0d5c5dc4ebf97b23a4c5eb4da397f235545fd4ebd9802355c6014dab9b5224546d58eb51aea23c26d4cda91d7a35646d14ebd9d6a23ba6acc8d71ab21ec404288d89b0f1eec54a8a931b0e08043df4ebb8f6e14042f285949d73042c0b381629d6f286c0d88a1c9d6b239c22e88e89d6710342524eb1881e14b2757c4f70a793ab65ce8333173d3aae370884b0dc53aa632a87bc99e31ed47338cf10a753a9e3e0875b10a21d82752c3950f813a8e2408ea18bd612e274fc7bb1ba234e40238e089d3b1f043bf86bf0eb53a6e35b86b91a6d3a6629387b29d2f013412c4e959a961c4419d4e938eda0e943e04ce5897a3394748c4c91a753a3e3b486af0ec53a362e881c10f653a2e1a5834d0f953a2616f82e109561ec2743c7b302523a163d980ff02ce052a741c0c7019a1734740c03d0f6539fe186830b1a6939f63dd86a904c539ee3de865b10961972672c4bd19ca12e273cc7bf18d631dc1964e779ba2091273ac6570f7939ce2e685d10f620b94738c083018539be5ce8707173d39b634186851a7539ae6e88e069cd3066c3f5819e9ccf14e43da4e658ab215743e64e638b5216943e64e618a7e20b429e4e5f8b9a16da72ec6810cfa34ea72dc4eb0dcd396601787b89caf1b0c3608d369cab09743dd4e53939e2792728c6131c9f19bc418866899df197c3de4ce199c233bc69b4e4d8cde20cc3364df78f6a384c4028df69c97139c2704d8f86c2363a724cbc71aa22f22723c6a51bf139165828b169c872d946a78b669c772f8c71d4e4190360e5a71fc5970f6d38f63dd836104b938967128bec9c7738945f54e398e021bfc3e64e37873220341c74e358dee1efa719c4bf105a130267bc7b30a4e33dc2924e318f760d7412f4e2f89d634ea716c7bb06c2097a715c56709c138a61d183949c3f1e2470f4e278a8e152c3e64e2597ce354c5f44e23903a0b2a710c57b0af234da70fc5010b1938563228e149c3b123c24b84be9c3717342f584690b71386600c809099c7338c69b4e1789f634da676cced0a4938563218d369c2705943da4d999b32384630b87be99d733ac69d4e0f8cda214c3334ddd9bba1ef2706c6490aee11c421e4e0b8bd616e2704c7bb1c0e204c12e4e0784c21eea702c5710f81380e1c987c09c03087410b8d349a2b199468a866a9bff1edc3c1858c9bfb13fc69b4dfb8c2619926fcc66d109a19aa6fbc15f0f6937d625487b09be71a7c35187cc9be31e343db4deb8ce637aa6f7c2df058a37b614182851a6937766ee865b1bd719dc69d4de9895a1ec26f3c7b50a8220f429d4de5875e164a6f1c0d501ae34e26f0c60b0e061b7a6efc62f0c6634da6eec7bd0cae346432d4ddb8f721ec46eb82e51a6a07b41214dd984f609dc69a4dd78f62) (ReplayFast.packedGroup 6 0x2d40938f56a08b1f041d18ea50ae61eda821c7c10746063475250418bce1eda81fc7b1037a01e47af503d860e0c1469a503b9e7a201c789503982ce05ac69c50378f6606f407e8f12a06b1f043b486b51e2d40ce01981311ead40c623c8d70a05f1aec35e8d36a05b062c07e8198a0571ee434c82e70f7940a634c86970f721ec41a7803d1e5d409e6858d111efd40962e385bc9d9309bc3dc4dcb9f863f5c51390171b0a28e46e58ec71fb6284c7648ac920323f845148dbb15e2406c7228a3d16022c446e68db915962b7c5798b0316263fa45928fed166a3fbc5a28ff31b423f245bc8e25170a36f45ca8dcf174a38ec7618f02a0472dfc5c84d5996ea2d446ac5021965e2cfa80fcb0d164140765868b1ca0372bac57f4ec59d8a2b5a80ccac315ad36ee5618adc9d933b246dd4ec79d923b1a80bca21146940565108a3a9f773ee45054fc393ea282a6e3c9f5142136be6d789e49d973b2c4e04dc3934e27026e4cecb13753f1e4d389ba9f8b3f147e38aec9f8b3b147e28ad89d8b3b146e48dc31b8e2a22762cec5158937267e08dc91f8629327e0cfbf1f8228da7dfcfbd1f7e288a7decfb91f7a28327dccfb91f7627da7dccdaf1f72279a6d7cdb71b5e27426dbcecb1b6e26f2765cdbf1d9626a2809cc1d183634f40268e0100593bae2a981791dd540462f5847d0b6938ae3598d4109fa13a4715500f8f2e1d1a806c7970849402e3ca85dea0130754049500785ee0aa2802c2f703ed400e17b80f2a0030dc41894fff86e2041a7fec37100b53fee1da81049d7f0f4c1024da387a20cf2760c3d10369369e1e881869b6b36d46d34eb59b6a24d475a8ec1129936fe6da8dbf1b4624da724ce491d7d3f267e48ebe9ff32e6c5d54ff797322eaa7facb9b17513fce5cc8ba89fe32dec5c54fef96f62e227f6cb491ac53fae5938b3a9fd32ca459c4fe7964e2ce27f2cb0516313f8e5838b169fc32b8c57b4fdf95ca2bda7eecae515f13f6e6d88ace9b0b29046c24fd9948636127ebca1714593f5650c8a2e9fa727b45004fd193de280a766cecd13b93f3e76689da9b4f24d46df4db59b6a369c4864db59212248a6e7cbf11b9d36ce5f78dce9b7b2fc45fa4dc597de2fd27e6cfcd138935be7e689c29d9b3f3476689c69b8337044d54fcd9f9a35bc6e28dbd1b6636d44ba4fcd9b8226ba7e5cdc11359373e5f98dce9c4b2f947124ebf97aa3afa781cbd31e0539265da8e489f932ecc7244d9f9762367a761cbaf1b3d358e5ab8d629b432d546d04e4396a6390c7618b5e9c87390c5b54fc795aa3f167628ac09b632a446d84db9951e36e26ddca8d1b75361e5458dba9d8f2a1c6e14ec59b8e3b147638a851b0e2a5a763cec715493b167628ab29b0b29546c24dcd94a637326e5ca511b953ba65278dca9d93292c6e44dc79f86371c7648a491dd2296a764cec914d13f0e5198fc1943e3efe5048fbd93e63eee4f18fb9939a36be4dc8db79d9626926dfc94b1d693b2e7608ecb1b7e36dc4b689491b5d3b2e4ca89969d8324cc6d1c909123d369644e8da49d7b226c6d24dcf9b9e3af46d18bfe9d7b3af46034dcf9b9e3b046d18bfc9d833af46024e499c922f147608bbc9c9339245e64d9f9b3e2f0c7608bba9b3f39245e54d639ac63b0c5b14d639c862dba6d0cda11d862d826d0ce4316d935666ac8ec316b935667218b689b6336c46ac8d87153d35667638aac9b633b1455d4db99b7236c46c38a9c9b633b1c5554db99d8a2ae26ddcdbb1b72361c54d4db99d8e2aa26ddcec5156d370e6e18dbb1b0e2a626ddcec7154d370e7628ab49b0b36146e18ee914c5370e7648a709b9b37346e18ee914c1370e7648a6e9b97372c6e18ee914bd370e7648a6c9b9337246e18ee914b9370e7648a6a9b8337046e18db312e236ea6e0c99513353ad675a8dc11b7236c44b74eb5932a26626d2cda51d6a35646d08d631b3e3b2a7dbc4111e021ec27dacb4f05c22d3273bc1390f7204ec63a8e769f6734fc21f843c9d5f1ed42a28eae9f6334fc03c80749f5f17ac76e4fad8e460dac3dd4eb18f6615247584fab8f661cbc278852a9c9735047254e8f9d1e1f02706cd3f1c193ea62f781ce9f4f154c0bc8947128a13542678eeb01ca1ec26f4c7b1094e20bc6f44fa58f66051c40081489f471f041cb881d072533b667687b29f43351c0544f9f8a761ed27cec5410f693e6e1cb87c09f330e3c3e04f9787321f027cac3270f7d3e4e2ca87b69f2316443db4f8f8b261eda7c6c58f0f6d3e2e29f87b49f1314b43d94f87851e1ef27c2cd430c0d35466a887509f071bec3df4d539aa61e4a7c0cd4b0c413dfe37a87be9efb1be43df4d559aaa0f5a7bdc0c70f613de66a384669eef19743de4f758cb21ef27b9c45d0f5a02327b8c45d0f5a022a7b7cd4303d13db66a284349ed7350407c4f6985221ef27b3c2930f793d9614a87bc9a9f353c17e4f639a7e01d27b0c0c10f613d7e06187b09ebb03143d84f5b81921ec27acc2430f713d5e69e802c9eab05843da4f5384821ee27a8c3290f7d3d3e19887be9e9b0cbc3df4f4b865a1efa7a4cd4902453d1e6a883749e8b05743da4f43829a1eca7a0c1470f653cfe6a2806c9e7b050c3d94f3b82961eca79ccd4109c13cde6a681e09e6b096c3dd4f3384961ee2798c2490f713cbe12287b89e5b14a43d94f2b8a56))) (q (q (ReplayFast.packedGroup 6 0x3f40de8198a303460469c51838c2a3e528c0c7b904ea0b9401c8f2ea2ff17442e68f6100721ec28bec0391a7140962f290249ecb3d9c7b2807d03da34d28bdc0811ecd338e6678d0f19c545e63dc803d06a63d628bbc2db04fa42028bacf5f18ae3d728b9c9c9139605e40c08d389d23131c74851719e2631bc7a04c71833231c40ce516f81b2036c3e5516d81f604247b5516b8f6613bc3978f28a2d301543dd516798ba315c0cb4f978f823e5c18691671cfd3e5e3e083a31f363e5c0c48dd2a2cf374c821516584021eea87dcdb51b7e43ec49851639bb2423a8b0c3a31f0d382e2408e0a9f7f1ed408581671ea9356605787b108ee16fa873c7bd21ce3dd2842c4750b6d3be677c8b971ff244d48424dc188d216fa6d2cda5136e1ed43d989a3218237044df89d29fdb3be48424fb59f6a3fb275ecebd1f6a3562721cfb51c853f2e6d28fca9d8f425c7634d87a12e361a889cda522263efc51d4db9a12e36e27edd0971fb535be6d28d6ea2bf36946e04ecba22636947654fcd9b4a3f32762d1131b4a425c7624fbb9b4a444c7dd4fbd9b4a444c7de4fc5a226369484b8fc515fd37268898da51b913f066d291131f8145768898da51f7e28d26d7cda5222636ba6dbcda5222636da6dfcda5222636fa6dacda5222636d26e5cebd212e3be47da8dca9f7336948898fb914213f4e7e78fd29fa33f3c7e84fc99df23f22724cef91c91367e77c8d9e9d873be47614ff19d7a3fc27f7cebd1fdd36867da8da09ac73ed45a58d62a2b73af45bb51599d7a2de28abc46f08e634da8aac7290e5a1f328a6ccbf08363392758c7b31d62103c2a4914ca04f15b42b787b50bca1efc28090271a6e33346b35153a25e353c3e5515186be04346c1514f992234e27c4c7b31f12453641d8e98a2971ec416f80331ebd452650d81af1439451e3dc826d00723cc28a2cfad0e461cfc3df5143843e088c69a51418f8215c43c18f1ea27f15c43db513d88a619a289dc947099e25126b6c905120e35b423687b0a273038c0708e8aa26f15c42f385b4a21f40bc8878d36a26b2e945d38e6f171e2e4a899cb9d22022e7a898d1131b4a36dc7298daf1e0e26da897c26904d61f2a896cdd103f63c92895c7b11eba1fac7ad5129882e102c6b451278f6200f41728e70a24b2b4c3dd8af315ea448e77b8adb157a2b1a890c9c9218215643d9511f95de2bc477b8abd203144767128f031c76444288dcf8d10823b9a6bdc5e70ade35ea88cc2cd210208948384ecd8e0e0ce43df4efb9cfa3bec708510f8ed2445e30486dc9f9f36947e79117136a44548878ecca22f35bc7665115a182268275ecb7120b62dca6d2c9691aca25aa77ccef90f75444e8898da51f6e3af2889c7b30f723af40208da4a12f425c3dc4fb59f6a1ee2888cbf71b9d443e6e08fcca21b11ec22a8d70a21731446278f7aa2130d741a451079e0e268a882c35d1f2939660228e591ead440e68c8d130cd9440638987111a7543fe69b90fd88fe10746b450fb928e03744a24d179a2e3df2846d08d0f6943e602690f0a1ef1ad43b250f58f061e347cb50f38f6634dc2728cdaa1e300c47ab50ef99aa337425d4cc99992331c25c4cd3897e334c25c50ed8f821e0c78d50eb899613343e650e9898e113c26150e7905e33ba872c4c7089e12fa871ce5900863d5a870c35f0691437e0fe8f6ea1bb437417387b8a1bb1a743de50db8a721ed268bcd171efd436626984d10f99435e3da854509ea3e7286ac2711a71434e2a28d3aa1a31e0c867c45b0cc943364e481771395432e50d85ab14393ad678389b71f8d35ee22a8ee69b6b36d46bd8eb4a1932bbc863cac715b543164e485571395430e5ce8713173d30fe7bd8c3f1ebd43064e4816f139542fe3da84f71efa33f47c54dab8f7e36ac4098f4ca17b19dc228866aa1772e045c950b98b5e34ea852d0a50f69428e3da8d670a02428a85bc6a70d421f3285aca0f216727c44fc50b18f6a1edc27a8f8b19f638fa7c9c7b50f6e13d47c98cfb1f15339e6738d3aa15f286c2d78a1c9cdb2cac7368b2ca15b039c69c4cf39f1e33cc77350ab8456089469a50a99392154c4e550a79a8634d2852c5010e7e359c851ccd51f15419e3db859d20cd42864a38945213f03940758d38a13b3ce469b509b962642665918b34a12f2a048378a82a12b013c823509383fe3dba668ccd919a212ea848cdeb0cd5423e16d82c499b73ca466d8f2aa11b1cfc6b3508b970a42265ca8ba4a10f0bc47724d739ae634e2842cfc91d8638947818dc51c7636ca841c59f1a7542061648819058941fe4fc8a0e99d7116c3358d1519d612fa83ec7b709ea16747c9507b898620c425e5079898e114425f507787463c6283ac7b70a02116c3c48ee6a0a7414c3db50738b8e16fa838c0b3016a34d2837c60d03e21ef2836c7b9069e00f47ac506b816602d481e50699ad234da833c4f91f25349669287cca0cb1ecc77790391e81418e07780ed0f9541860958d34a0bf1f3471c87310dc14176290851b1d55416e36587c106121b143df505981fa415e0868f6aa07f1ec4059903e99d3339c67484bea0ab171c2e05053889e167c828ce3f107e3e3a827c7030e0a34ea7d9c44d1f65356e6ad87b0a09b1ecc0b5803b1f49412e3978726a067088405a90329ce31ec40de8e70a09307b47b750478062) (ReplayFast.packedGroup 6 0x3b1e7e68ec6a54f3f346e64fd99f9a3f62952cfcd1b093b167e68ec49f8b3f347e24dcb9f9a372a78ec8451e3949ce93987b8a54709bc79752a185ca1ef27abc0bb00963d5a875d0eb0ba616e2845c39b073e495a6aac39f1aa93f8e5638ae1224a3f745818fe316263f9c59191f1166a3fcc906908b1fd944965709124a53f11a42e485c0a53b1ae48ff50b3945246f477a90b2a537468c7668d38a5274a4c75550b18f6e42c44198f92a53327242ad89caa52f2df45c0518f9d9a463a7c4c48b09123e2294ac3a11aa94a4e1a887b8a1ab17c428085989abb2b9c5748d5d21a93b6e7ce8f8b22d23b6c79152918b86173c3e651a9a3521ef2947cd4b1a75463e8d1918ea51b315c8f5528b80fe0332944c7bf220a0d74636cc6d1e9d4a1e6b68fc69bbb37ac91984531bf146a68d48ddca50b15c4931522b883a48aa91ac7bd0ce648d2941d04f0c223e0a882d1050f7d49be6588cb509ce13ec9374e2d8f7637447165281984a307c6f6527f8f763c943f38da8a4fb1eec1b480531e4549ee3d880d523d549e627f8f38a4ef487c1a08722a4eb1f043238f1ea4e70d5c39787b29b0f1f0435a8d869f9b291c90e8a449fe33fc47e69271137d3f367e689d6a4e327244e589b7101626d290fd21f0f7549be817909ca4db09e4847526b9d261da47b3526989aa136c69d526788b64712932c45b19a5498e2f285b49bab1ec469a90711ba949860fc8f6ea4bf1ecc2e3916aa4bb04b487c525b88f211f469b52598f76014c1788f22a4af05b40b487ca9ae311046b852558cca213c333525396262e94928cb23172a2cd490691aea49f268c6e187b313a6275486089b51f8d48b610c922ca49b179c23484bea497179c924c4690b81491e8f392459de62cc2921c73f21a6150a920c7b30a8a13ac795523f8d4a48f635482c69eff1efc280873f1efd48ee2f184cb098548e66c08d82a46f020c0cc52358c16439a919cdeb1a7618443375231883e3c8a917c2dd0f9548b616b82cca4571ed42f88d66a4532e846cf5227833e1fbc0d04d878c72361a912ca1b035628726c3c7691b0d36c62f385b49fab3f545028a129a4b189438f4d2b9a563492693c6dd1a4e1b826c3c7c11e2e212478e515988f211f46af4d6d926235b46da4fb59f6a45626b1cd6322b13fbe6b18fee9dd33ba46c34d6f9ade275a7f8cfcd13b145668ac8ff0a12f45645c34e439c862cbc5a14db99b72425c6d88ad0a44736e4566515b9b722b2a721ce4322b536865a38da0a43f487c3df873f06de1ed2910c78d0f6d487e1b587baa43b07043d981c50bb61ec2904ce9b2411481e61192069f0b32dc7c251d38c4a474a85fd0bf0f7d47f665b91fca33718c48cd51979d26465a6e0c5eb1b81453665e914ca1f302b487c5151825e45428dcc569088640c282cc12520b147b602591eca37f0c148df4ead973a2e7c75691b8a0af0c0c82b4d7b9af61eda6cbd06f1b2d448689089ca9b873f2c6e14e0d88b238328e0c5632381446e88d87b6a43718943118d36a4331dbc78d52178f063c6a90ac56b1e2d484e3e08e7f1e3148463b487c0a41f0bfc3df520d968a3682905c3551aa9482669b84fb0ac247fa7adc7b100663d6a903d03d21bd481631887830cd5480e31887c0a4031ecc206916aa3ff13a479c51fd996618bc3098f84a3f744bc79951f98c22429469d519b8ede15948cd51c1888647028fbc2f1059d47d605b84770f6147ce74d871ea3e33ed47f751ef8bca18948f051ed815a049c8784c539b6e36bc72990c1136944d689a8ef30f793af65be8ebca2d345a421087b49d7b2c445928b35168a3af27fdcffb0269313e6278c53033947ae3d8807f1aed47a659891e7a2b62d0472151e58b9a47728f1ce391d553af66d09159170a3fe48ad8e431d7a2d028f0d1df0b6931763858b9e98b7316c630819c98af315c62e819ca1a715248694f099392272c8628f08a3bf15bc2b68d36a26b2cac1528b2ca22330bc61690a122761ec27fccb7d17022e5c7fc8fc91c4a444471d8f03226a3b0a793c7731e4d3a3674691dd8b72211c2db4ebd96622c6c58f4f859d3618247c25021a0423af28edc5e50b79476634b868e9e771ecc7a187e31e75475e16b87bca3ab16d441b85bca3a71cfc38e51d1845a1eea64acc951a71473e3db8a051dea283c51250fb8f62247487d508ba2b2422a8e6cc3b1eb93ae675c87b4a3971ec401e81bd1ec147263da854509ea3e2a8e3c7390e863b428e2c7b719a633cc6754e1f9c3e1eda8e1c63d0c8234da8e0c64108b235c2778ca1b143a3bc42d887cca37f09fc0f6821721bd46f65158a05141d46ee86590af1a7546e619a87ca9c2307147055165a2ca38428dbc7b91dc620447974c41988231147b051b582f605fc3e551b3815602b469a4c479dde311c69c51b1966a2e945a28b951b4246be8ac8b84a35b1ecc0958f12a35720447b351a9888a34ea8d3c7bf06be3e528d2c7bf06be3d328d1c3370e0e1efa8d0c485090634da82bc12f20ad467e6b286daa33b15c48cdc7830ec9466622086091a6d41be83787b8a32f1ef417280831ecd46562f38ee6a327014c71e51918b9a03f43d94d5b810a356a789c7b3069e3c4a8c7d1011a8a34e28c6c6df10761b928c5c5710f021d92789c03d1e2546263098f84a307184c8c151878f6a3d543f28ed8a30b)) (q (ReplayFast.packedGroup 6 0x44ec96e4edd8bce3b7299ec16926794e8684b8b94a6b33b1c9ac9017a6ce405a8ffc56123fd4e7e55f87b90f762b4c77b932aa73b2e546d091aea73708643dd53998f6a26dc8608fbca5931ec422484cb0baa4b229cbc9a30f661ed44db90c126e14e5656d9378a727179c8fa85b4a1f347d42da4d6d9ada4af487c891aa72306ac7a44fa79ca64b747d389c8a71f00dc7a1538d947a4a9a9c5cb9d25362e7a9c4c55f0b9216ea94ac3c305ba4a529c3d1df270b179c8ea53838bca477c8ea53258f7200f499253818c461a348f7537f93a64c2a7a9cf531eb14df639088550e394dee93986b50e453bae77589caa21b110c886537995de4c3a9bbc07f1ba14dd66a492689ea709347a95373988234e29b8cfc71ca54dbe0c4818d1a6944362b1910ca6db15c48ea536b833620040ce53699ca627ea917d22f26893ee6498913b1f714d9e7298fc29e1f3c3c3e0536595922b6a9b1d1e7158e2cc49b0cadb163e4d7e577930f161d447e88f930ea6bb0d543e551bba5be352c8dd535b81fe37429acc9c9139645cc6a39314a39f27ec8e75357a5b61edc9aac5e523a93e4e3da8f930f7d4bde7e689fb1472473e50291cf141e4bda9a9cb1f23d14d463b48764a69f28e47e6534d9ca627ec507534b80ee3d8a7ddc91b0f6224c489d8fbaa69348347f991af172a2e94761911ca68b4d143dc4d93a2d2364a8fdc7b9043247ea94ac1bf25294d1e864930ea68b3ccc3f18f30a6871cb43df91551c721dec7be4fc19f823b1a9a0cfef1b4242267f991af21123fb299fcb9d25f62e7a6bdcd7b06ba1eea6bdcd7b06c21eea99ec1bb1e8147fe27f91fea6731ab499c50ad81c242b299dc4511bf14ce63b4918aa66f070c1759294a66b4cac80e5333a5b616d26bdc7b50f7e1edc2f28d7b21194cc692d8fc4a65f06e479b501b9a6e46e622b91b89f8b17ac76f88430b713b167628fc520364b9e77b8abc9af71efc3db87890a0241d46bd841d0ada4b9a996c39d1f354cae80c901aa6531efc3c487b523f23dfa993ccbb1bd6114472353258f720b7c7ac5323881e13246f453218f661cbc920531f8d521a947724f059b1a1ed469d841b1e094b9e69b8e5725cd4c763088e4ea27b19dc89e4ee78ade3b9a98dcd47209d4c66356904aa20f26d488387b4a1932b4c3dd87b9157e3bdc864529d89f64a72773c4591ae1339e11d8fa4a20f37248834d179bd6111473d50dda1ba1a5c1634ebb98be34e27c9cf931d76345c6738ee6a20f394c88392dca23f2b4c3dd8ac915b6447a6abc6a71aad384e8b48e12a4532c7c9068b31235e479c5ca8b81174a2e4c914911ca59f182c96751a9a46a46a298bc6091ce94c562a985551a754b2696487b8a627107469b52df94364b7c50e4c53a46a4c148d4914d9d22453420d92bb9062130a77cd21b1fc71a943474df581fa3daa83bc7c104f241da980cd471a754b266f492c9260237d296bd2d705994bfe97f87be9c77116c3c492549e073c0c71d52e78c263dfa972d2e525ce3f8a94bd2e7212e4a5c77c52dda5ba4aec6294ebda5ce3af26c2d2e525ce36127fcd2e71ff14c469738ef8a2634b7495d91309fdb4b9c7f6501ba5ca406a889d2bb25ba444a7f2d2e51fc939169728e449d974aec7654ec5a5764b747624fbba5764b747dd4fbda5764b747de4dc9a57637227e0d2bb25ba3f028aed2bb25ba45726d7d2bb25ba36ba6dbd2bb1b6d36d695d8db49b974b9c9728dca9ca74b747294fb9a5ba4aec7dc4fd3a5ba3f4a7e7d2dd1f9e27b45014e25a5ce389271dd2e71c754c3e9728b00a61b4b744f5530ba5ba27a2981d2e516053c2e3dc85c91e164c0c6f453099bd63932983c2c50ff20b32982c7bf09ee1c1471a51fba45e47ea841c59d21054c0e9649301a1ba3d6297fc7891efd404e01a80bb20253d5e01a8f56a5fb3c34161506d8f720b7c8364fc5a5ba4b9495d8ad31f8944769738e492239410682085b4a5f74a6c6a39100a5f3359436f8855233d4bde51389f11f854bd6397871ea5e749cc7a052f18ed2020c3de52ef834e1f2a976d0151f993c3e35f8f0ea5d749cc38f52158f821dac90a52e9902a3d4a82ac5e70abe41526fbcc3b188637da64acc5f188a3252973cbdf24422f82972cafb25ca2bec31a8afca5cb1ef413e8afc9fa34b744f58fd0a5c728548de5193a3261eea970c7c10d7e3c8296fc1af035634e296ec9df13c24b6e2b987b69b7f1aa47724dcd97262cc46e650fba57635b496c90fb123636fa96cc2df25854b5e1288f32a5ab0d5c96752d3807609b48db52d1a35e2e52967c7030dc941860969060a59b1a5c33052cba02e3b1a964cfb700821eca963c0ff029d4b1617880af058d4b0e17880af05954b0614382c2a3af191c31f863123ae0b2a7a3cf470f954afe95d8931227636da95ed2bb1b7e43ea95dc90523ea241a95cd15b15bd4ade2b385691a6d4ad66e881a5225d36fe89d8dbe9c1f1aa422d8e0e9eeb356c0418f74a3331ef487391991cf538d671a884d1ef94ace6b286dca56304bc0988deca55f0bb416a82c6a55b04b40958deca55713ac75550758f6e17c483a522f85a648ba954c5c90b6d494e7e68a25147137368f38b809e3b3c7478f4ee98a021bf27e6cfcd1dd136167e68fd5142a36145148fdb147a3f846e68e4522b63f9c56f91f115e63fcc58192531fd9) (ReplayFast.packedGroup 6 0x4dec93b92db0ada2e3c5be8bd11a22327499487bb15a625148e58ef7228e09a496e8db700fe020c9c58eb726162c245028dca9d7b487c3d98f9326fa474497787b10f7200f465283c305be4c948bc912b26f649dc82d8d110d724ca464e92db1b61372e4fc8dc71b954fae33b866ca65345bc83185e708b6496c6d884c321f733348ef4c9d87560e747d152ef9f264bbc3dd8369276e1ed2977c7b70f664bbc8fa8e8d243e3e4c9be91d1055a4d1464e82c1103a0f0c3dc89f1175a32944d187bb06d2481c87d82690f6a26d46e18fc71d6e4d5c9aa930b0ae227e45028ad3157e28c44d1915f1fe23f3c4f889fd1faa36f43dc87bb1dee3f8450a91bd271a456c56f8af326062f445be82c1167a20741e187b31de6283c512934f158e2b6c9bc93e71fd247c499487b90f76099c4f8830701fa4fac7798e031d7a3a4c1d1939f246a4d62994d0711e1a4e8c7e192cb26524e7c59a8b11241a46bc7fc91e716622c6c58f502d81fa40b40d0839d25694fae1bb83ab033e4ad695a81a3225d4bbe3db8f9325de157c9aa87b506d21eea977c7b31f264fa455f8a311346457c7f88fcf13e227f47ea8dbd0f7220745d687bb15a60da477b82190f6a26d47f090fb0bca26fc7e391d5261615c44fc8a15237a4e348ad8adf15e64c0c9778a0527d53b9e2378ee6a7d7283c5be8bd10f761ee410c8ef706b22b4c59e8a31103a0f0c55f8ef3194a4f6c1658b0905a64c3475b8fe9144a47c49a78ac715b64de45878b25166a48348d78ff923ce2cc458d8b1ea5df1ee410c825105564d1275bca1b143a3adc97753e9a43e1eec1b487b527024df275ecbd11d793bae77589c89b9b37345d0518f973a463c5cf4fe58f0643da6ebd1bf1bae34d298ac9c9262a272a6dcd0971ff14f666f68ed49f3f106c7cf531197a24c449ec8b80a1bf0a0c86f4e238d2e388a820d1f525b64102937ccb90aea49ba7eccfd91b714a969528db89fb73f647ed4dbda54a3f6a712ce251b7937167128dc4a6074c0c7f253e7a6062c52986d303162535be6b7930c9fe33fc498652a7947e4a9a985c9d52615372e7e98dcaa1d720d487550ffa43643fa741d21d1d054c8e99187b0a5a74b4c3dc51ef8c4647ba7c2ccb31f09481e60f9206a7cb48742ee53e3a3a2189a9f0d05b06214f7e82d830ea21b18ec88651ff8d6647fa94ac35525294a762b0929c9c6b38d43df5277a4e649da8a8d1510f694d0e2b686b309fe392a6cacd651b2936768b48d9c98a71edc2b784590bca387a9a0cb3516624d029a4c4ff23294c3e12682511dc9446605980b50fea41c48558ded1ede094c88c53a5928e25149d290a0a17f1efc3c490bea1930bb4165501584f20b6c84051458bce16ea8cac7b708b646527e8cb3516362c8a747cb091b093e4e3df86ad0f7e3e4c3e0877f1d1d3d5e1118f569b4b179c6694f0b8f66049481b4f8381724d2e044934aa7b34f648f34f278d363c9a763c127024a34d28aed15d1d8d3e4e3df87b30f723e4c01e82df1f054b6610c82df25b23a1640e92c49f27487c7c9871c9eaf049c7ab4f938f6e2eb490f89a31de61ecc7c98e850f62246c78589f11b4a4c2c95e939713f6473c3dc87bb1dee2b4c55f915f1fe24c344ff92e3147e4a9c8ad8adf15e64c0c7e88fd51fb23f6c7f08fe50f7e4ce45e8836d06b645149e39295259239bc5c68a051f862df480a5145a28a1c8a7e6c5d30b8a38e2964ca1b143a3adc0d391fa9e173c2c23487b09e171eec3df87b10f72086490f93c70e463c2c96487290e5a1ec42e485b9096a17b42598ed11bf1405659e90151f9a43249878b151fd24ca48f88b3526914516312862308ea1efc77391df243649e427f86d51c693a163dc87b31d0a00f47c9815302ae1efc9e38fa49d0b3a1490f871c9d0b1eec3d884691d0a47443dc82d705c2487c3df8f930f62054c0ac8157278e45147d2823b0f6e1efc2f2850125fe38d48b286d31c0e0bc46294e858f6e1ec47c9921f0f7e140471a93c50bca1e243d991d1268a055c3dc93c7228a3a347428dd11a8e413c9c185b9199a17142a18cdd08b6355c26286a12685339e11c8ce69c470b8471190dca7bb289497653db84f24eca9eccb3127af2c6c58f52d78f72086496b53c39bd6413c9e18d3aa7ab35940cc514d997e45326c8c2791b21444e8898fcc9f271efc90f86ad0f7e1ed43db85e5214a1e247c990270e393e0e90f871d278e47447ac50e588b61efc3c490e5097e334c8278e351f0613e49e9c6111d214b5e13c82d725ad4ca658d8b22a17f42fc99453d188a23de295dce9125763392849d09324a94f3e2f98d56a79b394c6e3532799824c9a9e5c27924594f2620e8e669df31a5c2358ef8a78f49cc3569276a3fb188c8fe53c58f7e1e2430986c11efd4f0e308860b1f01446e3db878908b617c4280911aa1374c0c84d920ca783117425f53bf9b4a4c2a927d24f26154ef62de88390b6d4eee578930ea77311a42f39388a76f11a47e253b5958e4e529d9c2d705954ec66e893449f4f394c7d389caa6eb251c4a2937521414ebe312862324114eb63dc803d05d60d547a953ab8abe36c692d8db0a75305ac79f4d719ae234da7c9c7b70f7e1ed42f285011f254e9e82990671a753e9e4d18fa70f65405e80b8ec6a74b352c9344f439e86359436e53a392361ec44d187b31262)))) (q (q (ReplayFast.packedGroup 6 0x4d0662d8d389efb1efc35984ff1ef94b863e085710f024b82821caf326053eee48d87b112623eec89d92eda5963bd497751fb82ce3cea87dcd0f21f54b9690d937ca45748ac3da52d7a15e3f7e8a48eeaa593455c9c44dcf88b619aa9cac7bb15a63bdc9ca4fb99bb23ee286fc22521bd4d8656393609f4f24c47d34e259c4a373a83ec7b70bca157c83e527788aa12e29f4cd6723bd453665e914ca52f2cc46d05359815e47da9e4c7b50bd64f226e5d22315bd426e579909aa24b2ccc6d04d55838e355283ec7b709ea167483e4d678f6a179420e8d66a2df0e848b753ed9e1a47da8bcc76922f144663da850121463e2c88c8d3a9af735ec9f651898c124622836c7b9044241b2688c55f2106160a6d9ce930ed23c626e2cdc51b6542162b585c92109361635290e4a0fb38fc419907ca05b251c9348944a233153c2a887cc9ef3111c2298f789d6f41dc4108e28a75b208478c53c7843247da823d0471bdd37062e48dc09ea736d47e353af95e64c327d6cb1b2039329613c8fb985ae4c1a714c2791c514ed69da8b0e9f2700f416f8f5ea7db4fb43d987b9007a0b7c7c98fb90f753e4e3dd87b70f724fb416f87b304324d141288f9306d21ed490f8ca51f5a4ebc2af9393058d3eb64d1915f1fe23eb448e92bd1b863e4c1b489b51f8e4c2c4ff87b327da1ee401e82df1ea61ed49e38b8f243e49cc391905b04324d14569937d16fa094413491471dee0d641b293ad17a22afc7798bad194a3f3c4f881bd1d6e27e458d9381167a0b1c9e5911927264104584902d146201fc9c58d84a45f0e8c041819ca2df0e748b7537b928e418c4a24fad8f664fb43dc803d243e3eb43dd82df26f53eb63dd87b90f664a549f682df17a200f455f8ef31f262eb465289a322be3fc47e7836506d20d6477b82191ea61ed44da934524e64d5c4df82691f5a2df475b8ad320b61adc35c9077245e455c5848b1b1a224dfc4ff8fd5146236f47f08e451fce44943dc8dcb25b144964988fc51b6a27c47e389f91ca628548de91cf271a4d3c8ad8ac7224a2b6c986937916462c3c59a8b1f1fde2cc49ac8da125964a5c7e191e7140e4fa459e4fb9a43e4dee9bd8f52a65b0eac99653eda7da1ad43b4919d0f6d4fb69f68fb90f763e4c82d87b90f664a5455f89a322be3fc47e7891b257a370c3d892bf261627fc7ea93a313f628548de8fdb227624c47798bad194a0d941b483591dee1ed49ab927725923f7c82d92770f620c5c5ce8b7d063e2e3c55f89a322be3fc47e7891b257a370c95f930b13fe3f549d189fb142a46f47ed8bd11de62eb48e792a722b628c49f4934f167a4b5c5848b1b25c93f7e50391cf254e456c7ef91fb13e23f0c9768ac7224a4c0c56987b90f664a541b2835925920da44da8ef7062e2e745be831f171e2f4455f8fc325da2b1c56d937927ce3fa4821803514623d4c96582d7273e2c2458893409f731eec7798ca51f262c6c3d883690f6a4d5c83b8b09157e268c8af8ff11f9e246c95e8dc327da4afc98589ff1faa4e8c4fd8a15237a3f6c3dc8ef7136a1ecc1b28359245e34447dc9295195a3adc51292a722b63f7c7228fe716fa487c9be85eb227624c45e88bad15a62b7c579930d16462cd47f793111de632947c98b1b0f620da43da935720ee2c2455f89a322be3fc47e7891b257a370c9f692bf261627fc7ea93a313f628548de8fdb0f723bdc4da87b306ca0d649178d111f724a546568eb7144a4a9c8ad8fdf1c8a3f9c5be8adf15e64c345918b351fde17ac89d893117a22eb49f48b3d241a46bc7fc91e716622c7c587937915b62b1c9768fbd276e27c2988ca071f764bb45638adb26f22c3c58f8b311b4246bc7fc93111c862cf480e86230c4a4e7c7e092b713e147ee3d884691f894d06592901f2681410e3dc87b3252a4b245be830710422f444d1903d1bda410c7528b09073a2c3c8fd8b251a222cd47e08fef273e3fcc80f8fed16624e745d24f398d7215b427184f31e714ade95b929ea76f157c94f5359957e36ec9bc8b0f163e2cc46d092971c864e7c80e53eda7da3e4c9ac93b70f614d663da83690f754fb67c993ed0f761ee49ac905b1dfa49dc3d98ca51f26268c8af8ff113e227f494a8317173a2df418f8b8f060e0c145e8891b257a370c90f836506d20d6477b92c9136a3f1c98589f90f6e4df45188f0d157e1ee47798bad1346457c7f88fcf27022cf46c88ad316363a3a9f6c7b506d21eea9acc7bb157e268c48d92bd1b861ec47c98ca522be3fc47e787b306d21ed44da8fc7261627fc7ea8a311b7a4edc51883690f6a1ee477b835906ca2f4455f8ef3175a27c49ab922f13f22c6c83b8a15237a2c245be938d22b63f7c7228fe71b962cf48f88d111ca6473c9a78ac7224a4c345918b35241a46bc7fc91e716622c7c587937915a62b6a6e5d3e90f6d48be3dc8219252a3274897922e994b0d14652532996fa408a923d01f248d45e6357918a9d7b2c9459a51c18f0e355a688c9c902fa272a977c9f1140a4572652cca50f664bbc3d88f930f761ee416f803d243e0da47a987b524e649dc3908d110d724cc29d7d37d253a4ebc31191a1238132963db921f0f663e4c9be91d11346457c7f889f113fa1ee4977891d257a370c3d88abf1de62eb46528ebd14620f0c16082ad015e41ac9929393167a4d148bc8931278e) (q (ReplayFast.packedGroup 6 0x508c35386a10f9a1c2c6918f4b1e5a3ccc7db807f27f94156825871b1d3644a45188dbd267e2df43db8a0520aa46ec50989f115a628a44fc8fe1271a283c722915b144a3f9c56f934f23e22bcc5638ff3261a4e545918b0f166a48a2825c7bf20ae35940868d411f561b742e785c30c1234dc94987b70bce116c8258ccb199a3cb49fa84c319fa348c3508d2b19ba37ac97d90051c9d412e949912925f63d2c7a691651be2393c33a904aa51b1efc9f78e5b21be4dbc68e90571aca04340978d4105be0f341b091f508d211f441c925b21023a6c30492931f561b7490e85c70b663a4c94687b72536116c89c5151a7de437c9b783cd266e0b7c1b082870c6218b496182c51dca4cb468e87b723ea1aa417682ef1d16350409785e708b64fd46ef93ff083a4542849cc250506424c6f88e36a8030f340c49041280134761e690712801412e3db845b0bce412c9498d1d19fe42dca11ccd319d550866f8866aa83f15bc2da541da0e20b12a0dd0c5253234ea649c4eb0e0a3aaa82fd05f0ee2324a95ace19256934462238d10a557179c9555419a2ca39f2a0bd0c31a2e44caa0ac6b12311504e5cf933f0da2336a89ec789227931ee8b29258a63b37ac98e8d3aa80308a49f78dee9c6b1edc8ef91949ed73aac6b290571ed6358471a4fab8f7e415c0868d651f564a4c66d8cfd25f637ac7a58f4d22ca500289cc7bf1e963d347998379075a3794627913900fe316c0d78fa09e6745b40fd8d389c5f11a448e52cfa09e1b8c9678e2e9d1744bc7458f32a1273b946f786a9212641c28a8c10d22a231ec7aa5411898220e425d52498b9a492290bc7c10ae2485aa07c1751a7148ce8629299246550360248e549fff3ffc6ca540781c603a469c540b9e1a0b2a90cc7c10ad64862880c17302e21f2a8cfd0710595469663981969cb71edc72d87c10c621e0c72d87c10ae21da478d5005a2ca3d2a649d18d0e02417a7b8d07105be0b3a6a7cd530f99406e6ef901aa1cf171c2de4efb846608dc8954e19835a06a469c532d85fe4cb26cbc18920b1469e3d88de322563edc01c8f291a7201fc7414f919f1a3e4442387b698bb31745ce52b1831a3ec2843c229210d4dee90d868e9cb7396c3db85e70f6211a42e685b89c8f4b6c2df53f185de0b1a72dce5b04520f349f8906f06c21edc2f3845b1c8e1efc17f937b04f20a14141828725620d248d386a927f2365c0fa8e190f720b7c9f792d9046a08fc1638ded1df638248fa818920ae45b48b48049098634e4072807f21ce19e46a78f7105fe32740c781a51f460eb47454f719ee23e82873ce4f1be23e6c749819121ce3d828d3c3611c8e1efc17f8e5b079a08a49bd92b106920a1c14182790e5e1edc22d85e727e241bc3dc93ef25b24fdc1a58ded0312043482b916d193a3594a0491a71be2495433591651bd63d2c67f8c930676365c802833ea34f3e6c8d391a51d2645948cf8e4d0cee4402a04ccd121de3cb26ccd1df1b614dee72387bf05fe2e3c72d8229079a1edc22d85e716fa3bcc58d8b3d27e22f441b08e371dca37c41d683ab0d520bc45029255126245946da8fcb1fe23f3c3dc8ef7266e0b7c9f793f72102268451891f501663ad466993ff13fe32246d48fd514262b4c136823504d642cc99f92df06924dec55f8fdb271a04bc7f0915b1a6a2b7c0f68af316124c349818b231fce2cd48f8920d1fe646bc5ca8ba51c9237147818d9f17422e4c5c091e716622c7c5879395158e4d3c51291cf141e44c44fc891d271227c275fc4eb19fe1b6aa01ccd319d24402723c7b71cb608a41e693f120de0d843dc93ef1c8e1cbca01827905060a1c9588ded069206243568235191e39f49fc8d9703ea3afc6cc832520ae3e6c6b29408a8071cbc96c82df0f124d0c22d85e720de3b9484086a923ea495466993f5280618446ef8ccd28164b6ca03540b8d5a36cc8c686e92095502674986dca80f33cc7c7940599d234eaa01c45b19a61e2485e8ceb209e13ac36d8db325b64712647c7892686116c2f392551bf6459492d92592557116c6698789217a4aaa644cc89191e36a2723c3cd190a3bf61868efc9cb7396c3dc52aba09e4aac6754e5b9cb60bfc3df830d190a41c482d83cd0452120483782df27de39fc6f68d3f031a01e47b193c7059e1174354862d1c8e4c9c3db85e726861e249fa8cd31bf6413c69b918d199a194c347505fa0be1ccc82f87730db9396e3dc83cd0452396c3df872f0f6e179c24082df0d4a116c9ff862d27e241bc76e856d0ade486c347940325620ac487082351c79500e1e682291c6e4d646f88cd30cd637ac9fd8cff99ea33fc7c64e5b89021a943db845b0bce4ffc31683cd045241bc1b093270f124954999872f0d5a459479192590562334c6d98e5aa80337c472753ffa2d2014c25c509ba2b6426a9fed1391ec14fee3298deb09d61b6a9fccc89191e39f29fbc34f1b594cde1a693369d6b370c9bf8eb526154fd62f38d78a7e73224647927e9907320c69a52fd85e24bf29f8c6310ed21ad48ce87b6a7df013c8194e8f8d6a467277ed0711bdd396e919904f1cb54a7e2db88390b794e762e48fed88ea16da95bca25254d3f062dd858120a14d263db87892691426e56f909aa76f1c1467c8eaa997b32f42768d109ff311a49c45311807a0b7c7ae5051a0a21eda656c45b1f1d) (ReplayFast.packedGroup 6 0x3b9a8dcc633237135ce6b98b2a9d6b3ad4927544998b602048d55447879a088465254459856309c8b95443986230b48b95037807a40daa20c03d207545d68ba9038a87f3c047af4c4b9d261dac9789184987b3c9461e8f2298933124625936aa42b1ad490a503ba0761ecaa1ed2db1d261d5478c4da19b422cc45998ef316164072a1dd0d31bcd50a6a1487bc9be34b6c6f887571f314a3694687c0a86f189431194370f6d433e3c490cea48b49146d054399a923c529b8c7710ee61f32883d10726e150de8ef93929c0f1eec70387e91e4950d639792cea7ab41bc14593d50db94aa62b592a8a8671ef40418f8728631ad47db542f85b20b4492b542d9d763dea959d06f256535ce59691351ae54a0e6618cbf0f7e1cfc9414ea1883a11f4750542b82521ecaa14c1ed1f0d509e3dd8229284d45ae3d985d722d5509e1b09258a2f71ef41d382a122f550968b48f22a16f1ef41d182791f0d3cde0e480df1e6d502e178940aa27316e442185b4a0af415c390529b900e3d12802d1f508ea0b2a97dc2db2585332e66587c099bb1cbc3d9803d0f7145b63dd836900a645b493e514ba0e2452c69a4d2b8d6a4bd2758c7b30b9a3ac267ec7c10c7e332e90b8857228148a681787c0a7fb374495a808126d53ede74983a31e4144fe2f7913f23a94dc64da87b50f662684783937098db31b47ca54198cd650643344f338cf619fc3e64f698d5a3da2691cdf10f063e629cac7bb06ba07f47914fab9de62c2a930c1eb24c13d763d8803901ae3d728e7d1cf269d46f68a49172a0ab48747bd54219666479a825c6a51bf5399674587ba9e5b34e46e881fb24fd31860408c6126d548de0de9236a30f1ed481c8d390216461a62ccc5918c146d68da8f3ea34f06dc0cf51c182a60544791516d902a3cd282bc8590e3d3da639f8722a3571ef48d58f6898c31ef463091ab20ad42ce4fc87b7142a42ca82bcc6118b23da28a3d21d25b616da887c2190f7141963d987b10f7200f48ba9064a39f4af47e589bf26fe473a836c303060241c299ed33d0f654476761911c9fcb0b6c9ac540f8e5e1c7a7d9cfb31a754576503915ca19b157c2da4dcf8d4a373a8b9c9c9139645cc3d98f070f6a4334a07528d8ae23c7a93ac27924e9444e3db92db23b5394e95e8fcb137e4dfc7e38e53239e27c450291129a9f309c6148c2b1da533a66f887b708b6508a83cc6a905e241e2994d32917454c6691293a4a46341841a78348a12333cc8484e8b84523a2a843c3cd210d3f8e3168fe2a3130a7414b4f6b9caa322c7914fed8b9a3fb282ed1651e454bf66f692fca1271a94a1152ab809e34d2924c5e70ae24922a09cb9f0d9a504a72dcd0b0cd950063d881bd1f253a2e74587c10ed218c490b87b6a6731cbc3568c92a2f318e48bc50fb9c8a3f9a8a8c7331e4d3a2e3db8e8b0f6211a42e69151108e16da8a8ce8b0f62173423485b8a66f0f0499b4c8f8e764a4268ec2df1bda4d6295ac26704da4ad2767c1cb1d9d507e2f3941e9d173a2c17f87bf0f720c2c1868d1d0c5a1a9482d87b706c21cbc6474e8b9d161edc65b8cb50ade36c2745ce8b0c5a454435283610e5e1ab464787b69d17454474590fb26721eda87dc7b721f645443568e8b0f720d841e6940125b21cbc9f78e5b0bce4d0c22d87892556424c35486a70d42347409785b90b9e170c71c905d1ed61cdc38c8ed12312393c69b9165246235a287dd1510d5a3a2c3dc8361079a1cbc16f91f5058e1aa464787b69d171ee41e6940125b21cbc72d933705be0a1c31882c51b663b9471b8f190d520bb41778df1073a3a2c6a687b70d5a47d442785e708b64fd49c98e3b19a616e425f90fb259e173c98c8ce909a61cdc39e86e91a9d45463dc8e5b0f7e454494687690f6e15c47f2528da51a1a942408e5b0f721efc8a893ef21be4dbc1b0872f20da443c8a38d41025e043482b916d0e363a6c38b8ef926f6359489486910d2a1edc16f85e708b647049ff91a708b6179c9fa8cc9083a3cb47aa8e650aae1df467551478f6e1efc3dc93ef1cb6437c9b7928d221e415c6b28361079a04bc1a491510d4a12046a0937b1df245b439782df228e41b42f3845b27fe412c749865328423e8a825d04b234f0bc405791a703f6099c132510f879a4fbc86f936f265a1a942409151266e0b7c8388ded1a6a3dc49e38e3700f24ac417682ef1be21edc22e8e8b0bce12fc8e281b901da15b477c8f7aa51b396c3dc87bf22a24fbc86f936f06c20f3439782df228e41b496c8d1d1a8204bc82b83491aca4a343b486b5221e11f4825528d9cb641b44d0915f1fe23f3c3dc92d9126236d475a89ff1faa1efc9f790df26de34741b083cd025e0d2459e9151171e1cbc16f9147157e3bcc58d8ef717a241dc9968b09251a41543dc8e5b20da0b7c8a38361079a1cbc3df915121be3474097834927de4dbc996928d20ee2c245e889a122be3fc47e792d9126236d475a89ff1faa2cf45c78abf1de62c6c77b8b7d1d261dd43b887731f4627c43db8a051be20eb44fc8a13237a283c7ed8fab0e361b3c74d9129173e2b4c7f08e451fce47c47f991bb144a4a9c8ad8adf15e64c345918b35241a46bc5ca8ba5223a367c5d08b931702479c5988b1f161e4e545638a31269d3eae3db845b0bce1efc82b8d65021a04bc1b092931f5633fc90e85cd0b86))) (q (q (ReplayFast.packedGroup 6 0x46d294dd29b1b054c5603e8d349e7b0c7c79e548f95a61eec7ee8fe125ce456a79ec3211e4539de73b8f3ca9370b94a434eb59d6a17344d14eb58b921eec8af8eb5257a246ca4d87c10b9a4efc25184910f66174c2e2849f1b6a24c4a4782870506207413c82850f7a1ee464586a50d1e39ec8e386770ce64c549bf89bf136a42548f68ded1b2e1efaa47ceb51b6a24c48af92bd1236526c3e085cd0f664efca4783c91d1202bc958807901a252f43dc4e899d1200c484a822b1ada26d44df937f139204dc09d87b91392272ca55944326ae36d449892bd123602bc90e82df22de01fc6234e899d6a4af448d84a309221284a4d87c10b9a4efc24f8edf1d1235046da8931297643f48c88e9307461ef46b58e750c12477c3db51919d6a4af448d949b0f8217343d984a1277e12449ab8edf1d1235048c88db5126252ec91b87bd0f6e15bc77c516f833245bc06654bd85be3a0aa5dd2d90f713a263e08eb51b6a24c495e891b1d1234d46a193bf21fa477c3db4e89a5b21ee2a47ceb51b6a24c495e891b09321244250849f015e523c8fb8e890f7132b63c18caca93717349df85eb26da1eda645c2df04324b12a4bc7bb05e2525a945c0d5251543f631290fca84f1eeca13822905e2014c6458e3c9ddf1ee401e834f05be088477751ed8f664af448d8db5126247448f687b91a6a0494356949a9f8f1ed44da8f07295d3e9e859938ca9733a4c1d192e0a20f441c7e150cb8b8a174c3e653a38e7e1c9a76bcd611dae399a9cbcc3d1a7150e6a1c8d729e673ccc5954d97860e365a9c8c16701fe4e4297bc2db28393f767ee8ad315bd52d64d194b5126236d492792f7272e4e8c86587b7296a24c46da924f25ee4e5ca5c92db1dbd432e4f889f914621edc5028a0f269e28948659225274a44c49ab891ca9731eeca5a89311b6a268c92792f7272e1ecc9d194b9123a3e9c7e389b508f211f484a936f1a864822a5cc5eb1ff152de27d8e34a96b52d43dd5385a57a3f1aa5ad4b50f6e4b6c9c254b5a96a1ec496c87b8a96b1edc96d8edc997b17242248775197952ce1e183c90f954f667ab93d8a963179494e92c8a92b4884a4a51d98c5a4762a57c9bf26fd49de92d92771a6d52b68a18ddb85be507297bca3125ed3d8e03d8f62a0cb1ecc8328125024e376aa55c1830a9a1eca677c7bd0c5a33ba664c5e70b7543fe65985f121fe1a946644e3f8be2116c71f4f6d8a923db2a54ca131451529e384870d0f99529674d940e9af317c46bc54a389ee1cec2a88542a6034a649805481936e1ed43d989a329013c862b88f20a9433a4c9788f869dd31cfc774510da21a47fc90d549f8e5e1c8aa4ec72f0e45526e3d99499206d4cee6f5933b1a754ba666e927325d21ee28c6d2f9231a1b94939903aa93349cc1a78722a92f1eec0fe927ca92b35848ca4f278ba63c9a849c5e708b6424a7acc495092639ea679c7b70bce116c67952e9a5d23d62905c3a92415524e3dc821905ae37640f69049245a093c9a2547fa8fe1efa896cb2b05362cb2975d05b06864baaa06c7bb1ba20da4a06912ca92337440fd8da8a7a311149e8548f84321ee29d8c7b901fe4ec27d0c7bd18b6020462c8fa0a91b40346ce548ba4e61cbc8264f3184ce3cc2a44d1551dfd3d669398cdd1eb1521e3de8083074650a2a42c4cd0d4212faa41c1ef2689355e3c285ed0e7a355a78bcf170f8148e690f92389e673ccc5965481a182394aa3fc73f260931a6634814ea8fb1cfc38e4cc58f6e15c48ca53d1898e19dc9e84f9ba4421e0c7cd4cbf998632fc662878926394936354845b249951ee17f946a9b732c6c7798b1f166a2cc490691e71ac636e2a3cd16518d951de2778f289e6307bc79851e18bca478281bd0370f6532a66178c310f76086c6e881fb06ba49fa709ce13195217bc0e84e138bde073271fce3f1be23e326f3c7b5083615246f34f79a10637ac7bc8d3a990303640768c811c265042a3ac5e721cd412e22d87892095439e2af90e6a8e7116c35285e7090212fa980d0c5260245caa38c21927e151be163946d8d5238ea78bc6b51e2d3c5678a8d451ae551ae1a7946a9c8348843c18e40a1631edc3da8e1f08a61e2428090b1214634ec82786110df951ae10d91089e2f1dac78b4d5f9abe1f02a34c2212461519e1868deca8cb1ee41a7803d1ddd44b68968d38a8c71ed439f8d8ca8c33a2c9fb87b2a8bf4b6ca2f4fada3ce3eb45994cc988b63322a2fc38b1e3d51761e682291fc9516e6168c291a9249a40784ea58f064d429d6c7c1275a3a929a8c6310d6a4d42a2cce631aa5515e2f285be9fcb09e47f252dd8f82385474e50e182524382883d2bd220d44c689892dd0f65515685787b6a8a711ac3528e329adf35bc4e48ff122be268c4d08809139551463da87b30a9a0612a27c7b70f821e0c1d951cf8f7e1edc3c583b09b371ec47808d9aa7ab0a349ea50cd8bce433268ec2191a394fee32893fa9df318b477c524b8ae2492a8a5d14b0f6136be6d791cea82f505c3de4cbd998a32f28a2d1f522894cb699687c0a6234c443d853f784364fda6aac2e91aa93e4e7c987b09c5338a43e04eb79d6e1f0264ecc9d0f81513690f87449c831f047208f989e2f1f0479088531e2d512e3b187c0a0bb1aa482e5095845642528a8c5d922a14976117925ca1bf0c1486f4ee78c66) (ReplayFast.packedGroup 6 0x331e663948d1b355536aa69053209e1edc2f3855f2aa21ab43d887b9007a1ef43c4845b274e414430887bb27964054354954b0cce48742bf8d1923195546aa887b6a67b09e49ac4d558f7a09e43d882e51b2e020ca4387b120e25002aa6d54d0f7539061af82ff23d955363df87bd0f7246fc1b487b105ca55349e592d9202a086413c8ddb0d520bb417791f520d6043472092730e5e337479787b3049e09ac0928d551f2a4cf4a974e418f7e04341b491691c82331c20e9477253617bc89c4e418f7e09e41b4810d1a8245a43db855f0bce116c6648e410b8e47148ca87b31c2a14d4092908b2759554624090ccaa9f0394a39554d890243343db554b8abe45128cdc6b5233535366a68eaca117422c7aa51ed825247b2aa4cf571bd9543e3d989a1218a543aaa3d04f1dd155169dd8b0eaa0326fca8050678f6e1e24833500da01a18ac9f154358d5a50d2aa1c52f1e555136a26855f0f6d46c69d78bd12361550658593ae9f73309461191431f7154fe9bc93e6aa7b41c480a553b85e2535aa9cc21f209154de8df940aa89b172494f4ecf875a0bd47674d1f9a3e51329f6c2d704324fb2986cdcb261954d659582a316595436563950ca79b4da49e65335a66a4082a86d4f12a195236a468414aa671acc725537384321eea759ccb119663aca8c5c6af231551963d887b9007a0d3ca3293731e5d4476318876498d303fc6344eed8f6a152477651e7a3ce2e02986d3af22464c328d8cb2323624472a98c9f11e2954be1d683ab0f9554b62408fc4a2c3020c8b0552b857a2cf2a94c16b00923cfaa93d4e513e242caa77cac729dd53f68b494fcaa4b1f049b78eb6aa474b6c75b5279a4f234da6ddcac91b7554863df8f5110423d2aa8fc3cd28393cc679887b8aa3b1a94240951b8bce49928d2ce8b212a1eca63bcc77234954666178c310f760864178940c99cb11a4672504d8f6604a41a7904caa2f2e743878b9ea3db0d3c8f64ccb8f82385466555158f723bdc3dd4d5d9aba1eeaa89c7c10c864502a17c7bd24ae50bc14c8f66a2c702cc8b15511a57a3f1c4d1550f9ea64d9a7d3c9b51f4d54369868ad315b53cd66d488191e693b8e3dc912f1dc5542e3da85eb1e09525e7688d52a1571eec6128c232156525a938c2190f714c2e96d85ef0b694af695e937f261649c49c25509832606547af550784321eea94dd29b0f6940962af9024aa0b0f34a4f4f15a79a53cc9a751e7a3ce3c545985503926244ec6e45501a6fe44546da54ffa6ce44547e153eb88a24faa8c5c7690c62462aa7ec0531ccd53ee2e685be9d67455c2e68eb2a9f31a949ff54f79a064f9274bd38d291d3c463dd8f111d2e34d2a7ad38526cd53ce50293669e6f06dc79b4fdda9a215c42da4db59b6a4dfc98592711ea53e9ea7189bf26163f1c4d18f529ad7370c9b489a31e0e35ac4d04fd39fa63e9aa24c7bd0b6a16e489c92db243a5122765d4e31d954c3657a930ca7cf2bd49f3530395ea4c0a911d2231fb953c69118ae0a2b7456c7ee54efa2b62b82953ca27254d4d3e513934e9adf35bc4fe54ed9ade27fa7e7cd6f1f9d3fc67f889fca9d73fc44ff4dc79fe23f3a898d1311b8d3f0e8988fc29b8744c44fd52bda57a370a7e5d2bd1f9536d66da8dc2990331f464054bd8d5252f26c0c73f1b014d6610c93589beb04ac6fa4ed7821a3b5aa50c76929414936178924ca93b1ad4a4e5215a42a1f0278ecf1d0f81461e8c387b4a06311542b79030a8bf416ca2f54158c5e5052a74c6a523861a3a927c6730c1e3932873cabf29cd51de3d985c728ed3e9e7ea8fa72549538e6da8fcaa9cf28c46de94e71f9e538c3db8fd513fa27c42f38ff9123a4af4873924ea9cf3fc46b7915f1f9626dc4d192bd123a17ac23485cd0b7153963db8a051dea52a286ac45b0f124352a71cfcf13fe3f52a70cde30199490e20d9242a9bf35fc16354dd8bce3fe2a6dcd6f13e23f3c4fe8fd4a8573a2ca1552eda43a4a7a7decfbd25d948e611492c4a9a3534423487b09b03360490f87b51e8a201c91c54d98bca4db2a6bc21927b55356354868b05be088416350d181060e8c8ae54d3a5e2312c9508d34a2bb06248c252eda5da4572a68c7bb090211f4a688e1508f234dc8fa87b90c260b7c10c94d30d5243443db54d385960e1c16354d18af24d22a67c2211bdd33066608cbb1bb93bfe3958efea99b020c8c254cba12a34d2a64cc771cd1531e1d186090f79510690e8d650a3a51026d2d25b1b4939463178e50a98b1f04318878328954fc611483cb27e1530e780803d1e51530622d86a50cc952fe2349136a0a71edc2af85e720a539d65ce8b9f0e22468c4e489cb288a4c0499f87b30aaa35ae86087b4a033191c3e053bba7762b4c80c5191810631c29acc2df26b1526ea4d87bca11f4b2ca5dd445253246ea623c7bd29364dba950d2a128513a961c691d11d4a311c1c492db0f6e52ec9c9908ea97752ec3d84ea58f7a4b6c75287b69bff1edc2f884fb1bfd52ee96d91d50bce1eda623c6230c4a3a243db516f996e32bc65a91a123c152ae3528d789adb1ec403c94009aa31bfc6a854bd88b6199a744d1df1db947b611083cd0691461e0948c31185a30a41af91869beb0c346fa51e588ea4792a20d4410f65432e8fa85b4a9131714a4490ca9b0716ac3db52198f8218c490c51b58076)) (q (ReplayFast.packedGroup 6 0x16d2862c9f113424af44fc87b3226236dc86252438a0217c492152f3a56a4daa8bac2191eae4bf2862d253229227c478a925328aa43126ebd299263941962b885e70b6948662e691dca7670bc49d94fa39fe23f52a4bd1691ed54e560699394a15f4b6c8ca4dff8aea37faa7ac9b529ea1ed2a81c91b2a061ec299ad1ef28f955364f8951113f226d43da87b313464e1496b4d179a2e34ea811d13d209d37368f491e71702552c5c98dcd2046553499a53dd93e239d49b393dd215e45248c74fbba9e64a9a817c769205d53d63d989a11e0e53d281fd03f136a3eec3da4e639cc6525a7dcc7c11f7232926f2cdcd2a953f7e5be91fe9f773eec7ef92caaa1327c473a913326ce40fea2a92caa1132df484451e7974a39bc8f354b58e5e1c8a6dcd1af1fee39bc5c74d918442364296bca05141e1edc92992d71e2954467e59510a5db1f043c186311e353c763e087831c2a3c726aacf031c4944369688bad221945f62f793fea4cb1a94932512ba25647ac8be5115a22a4af27fccbad1d853f0616f9080a09718f48254ebf8ca23afa88bc6b7222d552e6cf954a9b9b4cfca1c8dcc99672df485d554b9c92552a768c62d0f9a3b443be8dce9feb2c6c9869099241a358c5878ff4a81f416ca074ff596fa2c6c5c78b1f26fe48349688ff723ce3fd2804d00907754cae995901ca82b407472151e7971e1efc5d28ba7173a2e7c8618b930672479a8f1cb0926bd4e9e1b48fbea22b4454a574de19f4238927fad0ff1fe9552e7d08dc4a89b2c7ca8a935e9d9736d488a8ecaa1133f9c84c91f12111443687f8ba51feb37147618fa0a3ff2e048ff4e439662390a811d0231745425e84b8ff4a35f46bc7fa51ffa35e2e5a9bfcb25166d3fae5918fea9faf2c8c59b4dc79b8e3f5a7eacdc71fa93f3e7e78fd49f932f3c7e44f03979e3c0a87fcbd11f9139265e88e489f432f4478154898d5a5222a69ce930ed2534a93cce5724f1330e65d8cc2a2c730848b14c4f989e315c7d04ecf87923b3a8b0d1610f7932be6578cb121fd54e613b95389d673acc3d851319b8644c26fac1891be94c3698687ba9b874af46e14fb984463ee291cd23927721eda765cecb26fd469639f87229e2f171c94f5239a4721ab478b87b70abe1e248d287751aae179c22d90510b42166c8ff91d1221a1ee43dd92d9289a47d4aa585cb0afa37849d3951b0d4245548f151ff8f6e157c91c85e723fe505492d85b4a89b0b7c91c91ff1e2e513440e82cb19661aa480d86131c7551362f3944d28de537c309925a9d0b3a1496151a5a4721edc2af845b0bce46948fa8fc0a34b46943de91270f7151d635687290e6e1c9291cd23929ba1eda91cc7b90f6e48e424085e7227148e63db855f272648e478b87bb1636086416f8a31123a3f2c3db94751ff253aca72938d1aaa46e46598e9b167a116c2f3919b17a2157c8d2803d1dee439c84a8ef30eea1efc5d693bd15a6523c55f92b920863f9c9768b09275e2c8c6dc9347296a40fc2c09509207a37947d152eda5da00f490c90651bae3cc493991751a821c7c9798d092755541e62295071e5d3bf67228fe89aab1edc78b94dd0f7e46946aa87b8a43300f409292ed1bad3fe64d193bf257a17947fc891ca34b1edca3a87b2a2eb04fc8ba5239a4720f3478b52398f6e48e43dd91a524321ee477e90d92839469691c87bb0f6e48643dc91a528c20c3468e52198f821e0c90c4d119e7234da91cc7b70f7a1eec91c85e71a221a942408cc72712550a91cc22905b648e47f28cfc9dfb4694114946106163bf2688cf1705b6179c114827924da0b348fa94dd2a8635fa661ccc31a215136a2690cca80712042f385b4a83b1a946634db98f7a2c245878db8998f12049fa53b384324ecaa41c7b905ae520a951cdf326f54b5611982649aa3247495e4cd59d5a03848c750d9a89a550a6c5cc5d2a2e362c86c528f973a2e7c86183392749405e5029016a18b431494c928e99af0b741e182cc996732c465993aaa0cf3174a8b87cc9f733ee4a9255299ba254a469c52778bce49da829c0ff20753d0e5078dc3291a4da2979d2f31e854caea8a932a9bab1ec416f81ed1ba9411e50e8d83143555366138c291ab940be81794c4aa87433478bc7c10ad63c5a947d28f22e5311e3de81891ba6311a866d0cd0f66171c39784ef19b6550a866c7b9219a1eec3d887b70bce4254aa692db21961ec410c81891bdd43665ce8b9f18ba44cc38790d8a19b1edcaa692db1db942269068bd121115536aa690cd0f6d55363d985c709de1cbc66d9542a19b1ec4866954d208e1eec3c4845b0bce47fc2af8d570f72086401e86ad05be414c828859b20ce335c66a84171aa2406c3098e5128de3b442e5954aa0cf419c3ba87b9274e4f0c30592d52545411e8238cc70f6d411e3d985c709de1cbc66d9542998f55348b490cd0f7e1ee43d88cc70eea466c6cb87bf0f76086422d85e70abe0da484a803d05be37b482382cd283a47d4aa5906b0d52481c0fe921d0b8e3e648378da9292a379411a8f4b28064be481d4cc7a5b21eea6a8c7370e523542866c7b709024332aa1c7b30b8e13bc3979543198e497aaa6d54d267a1ef43d887b90f764b649e590150d5247d4a8d87b6a67b55343d887bd0f761edc3dc933d2a395236a2193a4aa9b55343d985c709de1ecc39795431e52) (ReplayFast.packedGroup 6 0x3d5c3dd90ab06d2014c178821926de34d472a807d25e54e769ce87b72a621ec43d987bd197a45ac900840f0c5e48d29ced18d0f764e7417887b904323b8c3db95310abe45d43da85e50f6217246ac92c10f7a43743de8449262e52c28bac7bf231a3b8c9ce87b90f7642ac8ba87b70bce350410c82f12a621ec42e4855f0f7a11242dd92c923ea18bc86e93178f7a1dd498b539daa621edc2af939d0f6137965d28de4a6532e3c5c18b93174e4ca4aa555318f621edca9887b10f6e502c2349218a817502c59e934b0f721eec3d887bd0f6e33bc10c82f129b228c47718ef31dee2b4c584918d0f7e246c55f8ff5175a0bfca35812d255a04ac76a939525f954c63d9846924313fd67e589f11fe25444859938d25724ebc4da89a3270a2c6c7e98fe11c8a3f9c4fc8b8f1fea54c473a9088a8171ec43de87b719de4d542b68ee71df14d2e3d887bd0f6e33bc9aa856d0f7246347738ee30f761efc8558d971df245d2677c7b70f6233bc3df87b5231a365c77187bb0f7239048558f57175a45d49b78b7d269533be3d984692431454617f94609dc71edc3d894dd0f621edc3de8ee7231a1eec3dc8ee326aa15b41e682f1043245443d8918d0f6e3b8c9aa856d19de2cf43de83cd175a1ee43dd821905e23d6448d89f11de62c6c77b8b0928162df46de8e1b134536f65698a311f963e8c55f8dbd1fc239147f391f11fe22e3c3df92bd13f242cc9c692b9275e426490691e725a22c7c7fb8b0f1d864d1c5d28b9d1cea0c6478a927d2171502e3d88ee31c3646343de87b71eb21efc3d88ee326aa15b49ab8c9d19de20741e483c30f7241644d1891b136a4e143de8ef316362c2456987b90f763bdc4f88fcb1fe228c495e8fd31fc239147f390b3271a27e43d8918d0f6e3b8c9aa856d19de2cf41e68bad1eb22e3ca0593af157e4ae2a05d099241a358c5be940aa2a31ecc758872f22a248642e6924108e647d48ab8deb1d3652946ef8e230c12342c73d91991c9a527c68b8f8909121dc46968e271e52346c36b8f80a81728c48f392d1163e3fdc5878ec3174a39d4a989346a0b31eec10c82f100a641648558f571c1234d4a05912f1f0608ec11c81b720a65032677c7bd079a179477386970c5a11d490d85b926f655749be85d30d3e1a8c39c91c726e237cc73d8cef23321df424e860920d210648d494a728b13b8e8c687bd0f6e3d6448d8fcb13e23fc45188ef316361ee43dd8ef715a62c245c787bf0f6a26dc1b4911521663f4c9c68fe11c8a3f9c7718823070a2eb45be934b167a086492c91f106322e7455f8ff3257246c2771c7bd0f7246343db8f590f7e1ec477187bd1de62c6c5848ad30f721eec77b89f112363f2c7f88a310f6a26dc88a8fd31fc239147f390b3271a27e48c687b71eb21ec434b91e50c5a1ecc4d182f121824e1478a930d21324d1c5878b1f202606343df87bb0f6a1ee48b681fb0f66014c8c687bd1de62e3c94b8d6321e60e741d08b7d25a2505c5d6821b078e38f479b9186a1e71ecc3da918d171e1efc3dc90f30f761ed48b681fb0f66014c10d83c7078238f48c392b500ee4daa879cbad282e2df49684ee387860f2440e95190f6611a490c534b8f7a3bcc58d8b0915a61ee43dd8ef713e2246c7e58ff114621ed44db91151fa63f847228fe721664e344fc87b71eb22e3c3d8869723ca18b480987b3134643049c28f15261a4d1c84c8b0f1fde2c7c94b92d1282d54663dd87b500a60bc410c8e09215654641b48d971eae3c34a058d3526de4d2c119823b04723274a0690391dc6042c0e48f44a0271edc3d891e50f6a1ecc3df87bb0f720bc48b681fd231a365c76390131a693cde95a82691e6e44baa0bcb8f1fee46343df87b90f623b0c5d295491f06505a68bcd170f794a6e94d8d36a403157c3de84490b9a1dd42778583197a1cbc773925f240243cc74d8d37210637ac725860b1d52161c2469388a40f0bc410c9175260e0da4029920703fa4b527acc6310d6a1da48ce52358f7a37ac3ba92351eb23de2a0bd18f1976505a6b8cddf22ae35c2759ceb31bbd55762f085c50b7146363d8918d0f6d556e6f986930d1d3ae64f887b512363f2c4db911513f224c4a81908aa2fb45a482e4d79883a35e27dfc7b506d23efc8be8eb89d93106c7644ecb9d9654428c3c7b30f6a461caacd04d1a714cae58d932aaaaf44d48f44ff5958e2b6c9bc8ff4aaab459470351c5a7423fdc8e28ec2a07f40fcaa9c91b0f6224c489d8fc29d8743fc7618de0a11754c486090c4a38b32cc5d3529b89f6392a7b6c7c11eda3c7aa4bc5e708d2352c74892bb249a525aa3bd18f197654228c6d36d0f8153163e087692989512e3e0877f0d5e1da4318944a9edb215c78d4ec989923b247b64d139f3e37aa7d5d1e91f563eb268ccd191a26393aaa8c6b90e3d479e8f493a11fee43fc7128fa11d862df48f3533da3be3b7a97cc6ad23493eb680f8faca7af4f5c9bf50b9936a4e12995d32b2249360e6c190b8a19b268c6e189f125ae5202847c9f1134228147e187b70f66423c9774fe584524422aa1cf831a6950762348cc8a1b311a490c55499b2e5522991c7b108d217349914f37a4ae3cda656ccad0f6d3cd61368f34a757309c614940c9b531eec0fe82171b514db62f3936ca9231eeca488d389bff37fc3db4f2d9e5a1eea684c5710bce))))) (q (q (q (ReplayFast.packedGroup 6 0x54d63d884692a693ae69e68fbaa537477c94d5497a31a1ee494a9496aa6b1ec490c87b108d21ec49ce87bb2a7654d43dc87bd1d722c6c59e85f1229a246c7e5913b12623b2ca7589a31b8636dc5698ef316123bdc7ea8b8f146253749c690cd1fb2523c98690fb213232cc9068d6327563fcc87f8dc51f423fac5be92d0a7571ee410c87b1273a44ec49887bf123639d4899933f25de41e49d589b49d731ec477c87bca21b3fcc8864cb3a9e24ebc84c920d1ac64d949af8b1f23d24e847fb90ff19663712a9ac7b12a6a43643d95535a73a26dca81891b0f6244ec4988ecb1f9653ac3da90c126d21ef4a9a8ef3167a1eec58487b91dee3f545c78a31277211a49c68eb924323f6491189a3255253c49d78efd163642649068d6327da47a458f935f15a64d92a9ac7b11df21ef2a9dd53b079a4632896d12d2a6a50e413691b4aab747c4906955aaa772c6c518891b1f961ec49ce913b12623b2ca75918d277227c4859938d1fa611a490c89a31b6e433491187b32a760e8c3dc87bb1dee2e3c10c827907860f246a78b0b28424d5c6308ad31d1a4c34a988e452aa626d46578b3d16fa2afca4191f1218e45cc9af8fbd27ae4e7c9068fad27d932be2348caf28e647bc80255538f764e743d8918d277211a490c87b307860f24a4b8a3112363f2c89d89311d9653ac4f890b3271a3f4c4d18db7219a488c6a78b0b16362b4c9868e450f7208642f38ef7171e1efc5028abf2aa6431c965935f273e4f5c58f901d224950866a78b0b0f721eec10c8b1b1462246c7e587b1273a44ec4988ecb29d64ee44f890b3271a3f4c2349219134636dc86692230f66179c77b8b8f0f7e1ed495494f1275e3914569936526be4f5c58f9125273e4072892d1251ac64fb4a108e43167a0ad493293ab2871353e58d8a3112363f2c3d8939d227624c476594eb277227c4859938d1fa611a490c89a31b6e433491187b90f763bdc5c78ef31df22cf45698dcb1fce353c4da8b7d157e47c4863953f213248349f692d123d23fdc58f90ff26f238949cf8fa125de39d47f54d4f8f6211a43dd918d24320f241e187b3292e1eec9ce87b127721ee423492191dee3bcc58d8a3112363f2c89d89311d9653ac4f890b3271a3f4c4d18db7219a488c5698dcb1fce3be459e8b8f140a2afcaa990c7259654fc5be939f213247c49bc8d4ea92f1efc1b487b904324e743d88a1b208e48948a492b5292e503469c9039249a012401d84cf1e7d353e58f920d23d24fb298ad2d11fd554ee8c683cd16121ef43dc87bb1dee246c7e587b1273a44ec4988ecb29d62e3c58d8ef314624ee423489f1243242cc7e989a3271a2b4c6db948f219a43ec98690991df22cf49068fb527da47a458f935f157e431a954c7b5136e4aa29f6d3a11fee43fc7128cb39f4232cc7fc4ef99dce3be46588cb91d114bce84c90ff241a34ce6998e24a55343049774d6b93e235ac862555ba5a246bc6f0ce491fd63782a91c5e708d21734a9185be9b8337043d84d33a5a2555e7f58fa0a6ff2c7c9bf920d25a236e487f8dc51f423fac7fc918f2aae42ea698cd311a66556a832d0650f813b262078ec8a4170b8c0df920aa2c7306c8b151159f964454a8855019f4e538ca804ff9974e3fe26cfcba71b3d39265d28e489fd72e947fc54f1959253c287fcbad21fd3f265d68fc8a087410c7f55303a6063faa722ce451fd53f9e8218fe6a7cf4c0c7f34fe9a0863fa2971d3031fd1370e6e192e2a6d34da497153bba7764f9a883d3bb16214de69bc8b10a5af48742db543fa87e1ec2762cec50f7535ae6b592d6a11735ac84550cda19a1eca817d02f0f8149e68ef9278a927307c6129492a74f4e9c3da540f85fe503aa7fd4ff220d3b3e1b38ece9ad73b2c6b5500588d6477476e84970ada53a29cec7b70f7246349ce90050f764aa48c6939d04f24bcc3d894d90f6a1efc3dd91e50f6646343dc939d1b2e46fc80293eca5530bc49e550858ece1ddc3b250058f764bcc8c6939d0f721ec48029085255247d4a9d5005a5e61ec480294d90f6d40163db87b525e615c43dd8053273a1efc8c687b9237e4bcc1c4838706fa1ec41e183c905ae0bc410c90051c12397c95a87b326d6365c7ab9314997b188ca5252f3a73a463413c92f29f734184a3d52f38f624e743df87b925e63ee423a918d07464eb496d93571cbe1ed43d987bb237e3d5c9b752f3a5e61eec3db855f273a46343dc87b10b9209e416b82f1043240142db52f38f6e463497987b1273a1efc3dc87bb26ae0e8c13c83cd07860f2416b82f10432401490c955d1d1a1ecca988e09197a1efc3dc87bb04320bc49ce918d07461ec49ab827905ae401474692190f6654c45698ef71462246c7e589f11fe2268c95e8fd31fc242cc9c691dd0ba62eb46a793550ade15b42f28b8f27024df490f87430e723cccaa687bb04320bc48df83a31eae014c6cb8d351caa01f463893fcaa9b26d49c2927f22ca07ec58d92df140a55346e590431fce447c9be87391c1245a43d885d30c5a1a5c8e38f8525464d14834877120de1274966511f96165124986917321324d9c965911f161e2c7c94b8d63238a390c9cf901c997b034ca6b5531a56a4ff407f819ea5e74bcc3d9918d273a1ee43d8827905ae1eec1788219200a48643db52f38f7e1ed48c68d97273a0e8c3dc83c30792) (q (ReplayFast.packedGroup 6 0x184c6b38d369cd74bfc73590be9ccf54d43db87b50bca429439f85011cce1e2435687b90f621c749aa8ccd204e4e0c76986132635520694189f11236268c95e8fcb1fe242cc9c695351cde4ae49d79099241a358c7f990ff1c4a3e847f58b7d25a139ae8b28d471cd5535e51894f3a9e64d3a970c7b726da1ec2802d0050f6211a43db85e70b9a16e2aabcfcb13e23fc476590b3271a2cf4aab92ef26c9401680292e0a29b2df47d550058f7240145c6914d0f7a0e8c3d894d708d61edc13c948119660ad42f393ab289250328a6d4d70f623be43db54d78f761ecc3db845b2a6a1e248028b8d25061ee43d894d70f761edc22d95350f1240145c686ad0f62179c2348d571dce52148a686a9249a35fc83c951b1c76132c82786110c261bc47488f391a6e333439294750e5a45549b88e62a29b1ecc3dd928313e2246c3d8913b1262268c89892bf1f963fc476590b3229a43047dd8fa31fb2523c8028b8d06d24a6c58d8ad3167a1ee477b95351cde50346a38a31219a372ca5192a926ca2df47d5514d8f621edc77384690bce54d43c49005171a1ab43dc87b50e7e45346b3908d22d247e4704826f1ba2351c82793c31a223ba2a6bc7bd074609e42f3846927560da4a6b86a9249a4ffc26793a9292248ec04086f323560a9433354d7a00a2e341b487b90f7a0b5c13c91bf25060e8c94a87b708b654d43c4940d29ae4f2c91d808118c231648bd8c4907923584280936f285e3b1c0278f54a47702041d190af26d606bc7c85557a61a42649068d6326be2c7c8f49556a9471ec43db85e708b611a4a4295351aae1e24356914d209e3ba48b286111e4634ec8b493ff294641ec91d866326e2354c87551f9aa6a1edc3da873f1ace1ec477384690bce1aa483c8e3b23f234463098d10a5373d643db4d538b52354a802d0050f621edc2f385cd08d216e2a31c5e70f121ab43da9463211a37ac20e8e512535324e991953519264b3c98e864b0c9a3aca970c7c10f6e116ca9a87b10bce11a46ab92e1290a1d9ca44924aa00b246c3d8913b12624a0c4f889a322624afc3d98fcb1fe23b2c85995351f461ee43dd8ad31dee52049d590c11f763f64a478a31219a554c6e5953f26062c6c8c690050f6e54d473787b90f6232bc59e9420a00b4aa49cf8b7d1b4240127e6cb7d25e544961e487b925064a5416b83a30f624d5c89253ab8f621edc2f3845b08d25214a9a8d570f121ab43da873f1ace4eac9c18fcd0c263ba2a40c7b126da1eda932c7b10f7a1edc9328b1b15a63be43dc87b30f7a1eec77b87b11de62c2448d913b12624a0c4f889a322623f2c7f88ecb21663e8c59e9481167a1ee43de87bb1dee1ec47798b09123644ec498928313e2268c89887b708b654d43c48fcb1fe23b2c8598fa30e7e17c49e7846925f252143968729157e3bc47ed92b71fc24ae487d93af213248346b193ed23d22c7c9af8a312aa55206a409399254e3f64911930d21f642649068d6327da47a458f935f26ca28c495452658f7a3d643db531ba6363ba2721c7b50e7e48aaaa9c7b11236268c95f9283126244ec8669552a24b4ff49a250059fde3782aa9cabf218d508677b8b7d25e5463684c93d71de646326d0d37927ae2c7c6d05497a41a525a8dad53512361ec495f91b52a05353ea9a891b257a44548dac9a3296a26daaabd09721fe38945be9556a75711a42f585b8a75309b401d93a89f5754fc55f939f220e3eaa9eccc2101724f62941c7b729ba1ec281fcb7d1dfa40fa982d5350e7e1ec4356930525064aeaa4bcd6327d93716502907ea21b2e34886503fa3e240fa6c4d1f1241a36226f0cb7d1cde46bc96890ff1fd63e847124e619cc21ed2a5ac73f0d5a52d2979d53f208654ec8f88b0b1fe63bcc9794faba7ae48348218b1f23e23eac6f04d5596fa39bc8d791ff1aa95516569920d218e358c9af8b1f23d24fb26ddcdbb2a89555e8ff9556a5c73bcc971503fa13248348864d89a5a246bc6aacfc91fd635526f0d1af23fe3782896d0bb1ff13abe757882d1b1944365be8e6f2219548e8ff8fea9b833b1480e4db795a64d929cec7bb06b209ac7925535aa6a1edaa9dd53f26be4c0c9eb955aa31b2c2c9af5535aa6a4db43d85301a6023c2413394189d373a6c94d55358f721eeca9a87bf231a0bfca9d87b1273a36dc3da855f1b814e769ce9077237e548c0c6912ca73b1ec49ce846924314e763dc87bb1dee1ec49ce8db70f6a54ec6c48ad3123624c489d8a31136a540c6b58fcb1d9653ac4f890b3271a372c3de8ef316363f4c7f08fe716124c3484c8b3d241a358c2f38469229a2e3c3d989a3140a40fc5be936525a24d7c7fb8b1f157e3732896cfb90f6536de3dc87bb2a6a1efc8c682ff2a761ec49fb94610f66548c3de4d89a73a362465787b09b3f2e846cf4d898f7e3624a9d8cb29b1354d43dc953b0f761efc8c687b522a21ef2981cb1b260554d63df95352a761ec4a91939d0f62537423487bb0bce1efc8c6953b2a6a1ee48df8cb3279641e4354951b22662814a92924d099e116c6c482ef16362cf4518891b1f9644ec4988ecb29d627c4859938d1fa63bdc5c787b31346482c6db90cd244644b45698dcb1fce37149ce893112361ec489d8db729fe4b2ca4b903e9b8b4d94a9f9099241a358c7f990ff1b8a3e847f58b7d25a132ce75b92db1db9) (ReplayFast.packedGroup 6 0x360497287230da63df29d9c7b5074646fc9d993a6a6571edca3187b108ea179c99592db0b694cae97094632aba1ec43db91e52a6a4a0c3568475266a1ecc3da87bb07461ee4352845b26562e348df93b31f7d4cae48d8fcb250627c47f88d4f216628c49c694432a6a1ab43db87b108ea4cd44db91e513464e148bc8abf1df22c2ca86913b12624bbc6dd93d72a3a30a4a1c8fd324463bf46848ad3273e407c9958d631bc14ece763807d1d1a31c2aaec7bd28c61edc77c87b0a8c74a0c970922528861edca9a8e6f12363f2c4f88ff10f721ec459e87bb1dee518c51882792aba4ecc8fa8d4f243242cc7e987b313464e34a3e9537171a32944db938522f2488c5698dcb16363424502936725964d945be92f2994b1ee494187b10f76518c3db82792aba4ecc8fa8ca524321ecca3e953707920bc466b83a32a6a1ab49ab92ff1d1a4594a988e06a8fb1edca9a87890f621ee43dd946304f255749d991f5194a48643d983c905e2335c94183a30d5a1ed439f85010bca4d5ca3e935529fa3a3481395311c11557648d87b10f6e1ee43dd946321b21ecc518913b13464a0c49892e108d2179ca9a878908b6355ca42955d25522c6c7e589f11fe23b2c859938d288646d48bc8ad31b96554c7e992231a122cf47378ef72299557694180ff0f6e54d435687b10a024d5c8d2955d1d1a455491385b11f1934263d884691a121edaa31c7b70f6243643de87b71de654d4a3187bb2146014c941918b05e22c2459e92e1288639bc48d8fcb13e23fc43d989a3257a28c48598fd3271a2c6caa4881d07922b4ca4790fb2a322c243de8ef316364a0c85187b91462246c7e589f11fe2268c95e90b3271a3f4caa4948f21f62b4c1e4881d0f664a543db953528c61eec029918b05e23bdc59e87b126ae2afca4087b32a6a1ee479e8c9d20b152065c69480aa3326dca8c9385171a45e49869099241a358c7f990ff1c4a3e847f58b7d25a1552658d928321464b84518891b1f9627c47f889a3257a42cc9c68fd328c61ecc3de8ef32a6a1edc8c587bb05e22c2459e94432a922e34569948f18f626dc9c29179261a40fa851d2e10f7a3524a9a87b50e7e1edc2f290a31bd61e243d8922b1ca24e1aa31c7bd25c235243db95350d5a1ec423487891dce518c39785cd26864c8c6f58e511a6e10346f484c71925518e3db92e11a921eec3de93d316363bcca3195352506462c569891b1f9627c47f887b1227624c476590b316121ee477b94431cde1ecc4d19265257e44c45188b8d21163eec7e9955725c2042c1b487b70bce1ec42349535294643a49e8916927220c747915557a44626dc87d9556a7a754d43d886a9249a4f4c71d54638f6e179c3de87b12a6a1ed439f90a31dce518c97087bb12621ef456987b5136a540ca9a87b70bce1cfc851891b1f964a0c4f88ff10f6244ec76590b31f46510c9e68fbb1fb2523c6a48e6d23162c243dc8ef71cde268c729930d1dfa2c6c5189556aa931ee4aa4930705a6365c0858ecf252a3d5c07f8c2d186240e4a9a82c327b23c3481e8e3707560c6c19183251e923dbc0d1823d04663d1a970c7b70f624b848f292e10f6e33f480287bb05e2361c02987b925063da43d995350f6e52e4aa18f5705ae09e4a148dd11caa487c35694831a725264969542981023184a14936eaa874b843d88ef90f6d361e3d887b70f6a4b8423a95350d5a4cd27b4d2e11ed21edc8f287b0a2f34f34a794f698f72401497087bb1dee1ef43d88ad312363f2c94189f11fe2268c95e90b31f4654d43db8abf1fb63f8423a82f11de61ecc7b490c122f2361c58486ad14624cd49c689b725724e149d793cd29e63bf4863935f1d7a550c5c68b1b163e4a5c6b18de0aa873d5c855954926de550a7b4d2e10f621ef434b87b72a6a1ab43da8f6928fa17948e98623214a3b9c316921b24f23ce436c91a8a5c34b843db90d90f614b8655f8b1b200a4b843e087b91cd6246c7e5928313e23fc44d192bd216628c49c68ad30f6644948609295194a0f243dd82f12a6e55544db9385279a535c6e58fd3291e2e3477b9535167a39bc8638fccaaab4a0c1d187b72a6a1ab43dc87b126ae4bfc9fe9554aa6f09e416b8d972a6d44963dd900525c21f043dc8e6b194a1ecc3da912503de399a735c91b1f964a0c4f88ff113464af485990050f664b843e08e6b14624e347e987bd21821eec0298b1b05e23bcc5849535167a39bc569948f21f635ec58d8b090f7a3bcc48d8fcb250627c47f889a3257a42cc80287b325c21f047358a31271a3f4ca4790fb15a61eec17887b91dee54d459e8e6f0f624d5c55f92b9275e42649068d63240e2074aa18b8d1fe643fc5be8d32a40f54d43e08b3d0f72481c5c6903e9af726dc9c293cd29ae4c3484c920d1ac635ec40e83c92a322e347f990ff1c4a3e847f58b7d25a135ee779891b1f964a0c4f88ff1257a42cc3e08a31271a2b4c9868fd3291e2cf43dc9535240e2e3481f4c7b8f6e54d435687b925fe459463d8e072382055c6739307050e35ec11b82351f4954663dc87c1252a54d479e9518aa873d5c6cb90ab2a865032903d5491b2e481a735d0050f760bc43db95350d5a1ee43da873f0a021794a7e8e6b0f7a1ee43dd90052a6a1edc3da85e5214a1cfc28094fd0f623b9c17887890d5a38241378dd11a8e4f0c8278f391dd2))) (q (q (ReplayFast.packedGroup 6 0x4a0c3dc82211c7e3c8c67d93d2a2a34a0c17f8e370f6e1794a9a832506461cfc3dc82210d5a1ec43d98eb10e5e1eec8a88469216242346d99169259e41e479150498f724a0c8a887ba9b234a0c90a82ff0f720884a9a82791d6e364471b818d0f660c8c192904928d136463d885cd27d248546c88eb725b6515c3db53e9a50648543dc87b51c821ecc3db93e90f6217346c88eb70bce391a9f4c7bd22a21eea90ad2150f6a54d439f87b720ea4f149f450b1aa6a4b6c8585215a42a3f2c94187b904421eeca1382f11d165184a1591930f660c2c1868f5726de3c3469a8ded278e3e0c81c8ce69f9748547e58f590f6d3f2e518891b1f964ee44f88ff10f6244ec4988ecb21664e34569921525061eec74589a3257e422c6e587b916fa1ecc1b08fd3291e11a47798b8d044254d473787b71df2179c59e8f7f25524d9497392e323e23fcc995845b0bce54d43c486ad0f6211a494187b927961aa49e990e509f24eda995cb091b76523490692d1265642ec8f48b1b163d4ede38a93b71f213dfea9a87890d5a1ec439f8f7f260a45f48725215a42a1ec49b687b6a42b48543de82790f720b5c94182210f62511c3db91e50f660d3c7ab87bb23ee3d0c6d6521596fa54d49dc86ad0f7a36441d182790f720b5c5858b8d250608845188e6f12363f2c4f88ff10f6224c489d8ecb1fa642cc9c687b70bce1eec569948f1dee0d8490a87b31346413486091ed257e0c348bc8dcb261a50e43dc92830f660d3c82687b10bce1eec22d95350d5a1ef43528d8529f21c648ee8e8d1dba512470e8e870ada53a469c8e2d1a7a32347b25439967a0b343548b1b2a3643948218a05287246ec39f91f1213226dc9548ff3241a3b146dd92d1203e379290ad0d90f61364694187b90f6247d423a8d909e8702e473f53b98f624ee43db4e49a5a23922a96d2392a5a1ed2973d36525cd367e569930ca5cf54fc97393baa2473f9c89193e69c93392485d8d9e9e3b3c747a192150f8215ac3238e9ca42b3c7490a881d04f21ef47a192390f6a1ee43dd821905be3f148fa82c70d5244e290ad2392a5a1ed27a1cf1d1e861f0432392149e871efc3dc87bb1e3a2074142828304f22c6c7a187b720fa3ee458487bd1de6537448e893123362b4c873507d9e3a09e43de87b924723d0c3db855f0f6a41f4a9685eb050e20743dd821905be1ecc2e385bf228a11f416386a90f66116c8dc85eb24be1dd49048cd11986493c69d50e78f72439c3dd8ef71fc243ec91c87b52a5a2cf44da8d091f4e2e3c3df8abf14622df48f88dc324721ed43db929d20e5370e4d18f531b864e3495c93af213248349688ff721fe38947d08feb1ff24a3c73a90bb1b5e4d8a7a1d2390f6a1ee478e881d0f7654b464555478d5a551a995ce491b3f367c9954f178abe476aa72d04b0f7d445e94b8b1b163d3c7691c87b50f6e157c78e8a31247226d43dc911705be1eec10c92c312623424a72938d157e1edc77a87b5140a3c5c4d194dd123a4e147d38f4324a653bc873915b1dee524c58d911b20362e3c7798fe72a8a1ee43db855f24721ed42f282df1e2e1ecca6e90cb1ce155165848b1b1de63bd45189253157e543484c87b9167a3bdc7ac95449e3b1f0476f901122b237fc78e501b8f7a1edc3dc8f170f6648e43da94dd0bca157c8659126a9271ee43db87bb222e086416f92c31e2e1ecc01e92390f6a0d3c1e68f2f21020b3498791f5016602d43548d791cfe51a46a194930f7a4a7480d5117a47254b43da50738eea17942af90730e5e13bc88b925a9e2f157c78b5139a4721ed42f5913908fa38ac9988ddf0c26433c3db4e718f7200f47384ebd9dfa3af48f8920d1fe64b4487f8feb26573e847125335879a4d626a7c0e7271555763c4955a9b774d946dd92e726bd3f5e35482f108b63692aadc4812125391634490569b131a9423591d8a5c33c0c9708ff8998713bc2e38cc2a1534ebc854518daa7e4c0c8c68d88a64f18b4993510da21a1efa7cfc7b50a923e7a689c7b50be247246894de5a67e3792a26cb092a1a5134722955aa89b2c24a8690c7161251347eb54639ea645e2854d30326be4f5c6c44dc3a6d2370ca2190a8a72f325c9cb50a9a1524e927a1cf4321524d32a7fc7b50e7e3aba6f9cdf31bb952367798ebcaa1f24c44d08f532a1e5232a5ece5d29793d0e4988db51e8552364989367291a53fa970cb7d217552ee92994bb22f13f3e6b78fcea9db53b47e74d09aa0253b2941d2830f7208643dd5283a50634243e05283a5064b8491294430f6e54d4356891b1f9627c47f887b90f62518caae84751a9e42cc51891e5266a3f4c9c687b313461ed44db938522f2488c99592db031a28149b392cb29e21eec77b8ad326ca54fc9818f3b0b6a3b1c8ee85e9237e4e7c5c6937927ae421458d8da11ac63782842d2db0f6211d4a9a86ad0c7e3a9484294751a62522279dd5350d5a1edc3d88475266a47943dc8c2d18621ed43d9903901fe451c79d532ba656518c6a7891b1f964a0c4f88ff125c255745188fd321664e34a2195350d5a1edc3d88475266a26dc8f289a3270a45e491187b301fe1ed41d192250f721eec77b8053140a4d9c96594f115a64d94a9f930327662e34746939f18e2489c9bc8d5b18d64f5c8ce8b1b1b42358c6f0519d8f6e54d43c486ad0f6218fc8ce913f1c1a) (ReplayFast.packedGroup 6 0x3bcca0a52898f7e0d7417f928901f639e41bc8e68aa17542c22d87b6aa17542c3e0949b0ae21edaa4dcf5d0f6a17ac24085b4aa171204a8592ad1eba1ed43db83cd24c64b6c69187b72a163d743da848124c615b42f285b9255a04aca4d81bd079a40cca29950b255a526c3dc93350f75514ea2994ab0d4a10748e1933d212653046a18d491a164184838868f256201e4815910b28c93e463da85e509ea33fc7c88cfb19f23e2c38a86daaa17542c3db8f5d0f6a179424085b4aa171eeca858f1f0902542ca4d945d0f7a18b492e87b70ade15b405781bd079a40cc7ae87b523de4dec8ec902b20521ee4a64834f007a34746348dd09e3f1a243dc949b24ba0f347ae87b528f634743df8f1f0d5a4e8a634cc691be9542e3db83cd1eba1ed435287bb1d42542c8ef904b0f7e51ec3dc550b9eba3ebc3da50f1825a02d48784c8f8f6a323ca85503384521eea76ec0cd099e3d7a691c789241e348a7aec7b71eba1a9466391691dba1f041e6949b247206f43dc8221069e0b7c01e90330f7636b4185830d28ce39fc9b7907100f24ac46b691e5019a31448b84f5d8f6e526c0de80af0f723d7416f803d25164794aac4f5d837a04a43dc8eef069e0b7c01e927b1eba40e49638d389dbb1edc2b88edcaab306f409487b92ab203fc78955598f723bbcaac549b9aaa33f43db4d55879a4fa27a5c7c10d6a3d2a87bc7690f0643da77ac72f1de94b869708d55171d481622d8deb2409374e3de8dd3293549ae9358c912941316e3de83a3010645847b38c9118b645ca650c7bd074e06746508f669ea332448b05361a29e45829a7d23913e224c4a80907f26324d3c860950ea7bb1a9420d845b098936e69a79253208e3f0a7edc7bd01020a947b34ebf9d7e33a28a7cf67187e316c8a750f78ae243da84dd09b13e2538c7f8950121663f547ed8fe121f647c483f92d11b7243fc7128fa11fd63fe494790bb1b9247a49ee9360a06f1ab497a905724e640da79ac7bb173a4e2c18b8319008a3cd263ac45b1b4a477c8484c65850e18b484054b78f6e32e4a5b4c678ce21a846fc4e3585be48f69cd923e9b9f116c6e7923d0cd5385e3db845b25ba3a8470b4dfd8f6e1e246fe8e34a5bb1edc22d8ea11c69490e39f8cf09b7f116c3db54538922126471994531b7d360e0d98d830f6d4e8e39793a2997732ec9214f4b8f821e0c9464f219e421f0270ad38b01c63ab2790c7831e413c7e3d9834f206d3f767a487b50bca15c47ee91d50f613f7678e8f490f6a15c42f2808320921e0ca188c7718e231ac7ee91512022456478f8dff1c295256a4a8f4a9fbb3f7496e4c6b98d6319c0cb52dd87160e0c6d55239a4724ee2983c2cd260e1aa4a114f498ae23d242f385b50ae2534423e934925b93d262f38571209215c43c18f490d6a3eda7a4d5352472020c6388f4918ca31d416d85710f7e3d44a8993f10c8e1e0c82d8ea71f0e32140858f6720e245dc6518c9f0c8e0b6c2f38571186230b4a5f92710b6a3dec97d919f08fa326ca2786a91c2a116c1db83b91bfe4004801900727be0a9c1a3867d1902516a7a4cf512a6a48e40418c6f18ee15c42f387bf06d2544c9f8864718ea0b6c0858f4b22ca07f43188643195a3d9c0d59391193e3d243d980fb249241c47bd910f1b6245dc64d92fb233e37fc65182551c1e3d14a27867d18fa0ee4801945aaa270dec1c18c70a7e31e0c7b64c75aa6a48e404187bf02160da42f385710f06120463a863f298245949f88c7707463db29f8d5211e96416c78f4c75a43a16ea637cc6f18e93d463c18f5122ca4fc431f94c0a7e31e0c7a891650f7e07f4a9a92390106042c2f3857105b64fc43c18f510f7e54d491c808302160da42f385712a263d3435a8fb7209231da9f8d04927e236ac82d8fb724ea31c41c5945f18ca3a9c8388f6722ee4db47bd8c9b185a30a46a48783221e4b0c8cf93df05de52f418a900109b6400c1ea80f119560f3a9f8d43118ed544e114953505b61e0c8b287bf0106042c1b485711a92416c83682ff1f6e4504a89927527e20b2c75391771ece0bb412a8e0f078a0d1ca5e82a31fae44046ff8f549ea354d491c87bf02160da46368f5120b6020c2b887831f6e31dc90e929e99bb49cc3978cdd22e1436e3dc8abf1dee539c7f04eb19b6a1ed44da8f0728c5412690e85bca39b309c3dd8dd100720b7c8e68e08a2a317942da51bd9fe242cca5491bd295d4b869d08ff71f924b847124c7598ea065a98cc93113e245e49298dc9208f411c98c4eb993e2538c7f88fa7216626d43da87b313423c1c7a98eb89deb1ecc0de927319ba40ea73bc2e501ae12048bf85b6a69b4af483f934d13e239dc9c24dc79b8e3f5477a89f11fe13646057928a9c8347549c99126a99301fc06a8f7a9cef48e44da4fa59b8a494a92bc7b30f96495c1a98fa4a2e31ee43d98f2f1ba203fc8b88e77034131ce63994c8a9b348e481287b4a42b1ef416d9160a7d34fa43d892150f6a53643db5215a7d254d4a68921525061ee43d88e410f6648643db53e9a50648543dc82212a6a1ec49f4873f1b221ef48a8828705060a1482487bb06ba3ee43d98eb10b9a4c843db87890a0217946ee90db22d2417489e9546a2a336443de953527d21cfc3dc9283242a0bfc71b8323064a1edc28085e522a239043dd908d1f1645a4a9a87b70a02)) (q (ReplayFast.packedGroup 6 0x116c8fa94d5050e0a1414193f70f6643b474587b50f7e0bfc8ed921d2346432c58d90ed1de645645848a3127ee1ecc74587b51e0e26848af8fc729d626d411082df22a2120496289311ea64da49c694ed1fb253644f89179244643ec23491f528e24abc59e85e521ae12c45698947261a42649068fb51b5d468e8d186731a2a493c8818f9b1b623a4c6a08f752295468e8658b1b21da3bcc8ac8b0914624fdc3d98e8b0f6a3c1c4d0915f1f8e53ac4da822105be120496289311ea64da49c694ed1fb253644f89179244643ec234891d23ea51c49578b3d1dee40b497794f1275e42649068fb51b5f247449889b51b5e2e3c3df92ef266e2df49688ff722822e745cf8ead23460ce40dc912b01c2353a8a0ce4926a62b4c6dd5151a1da4fdc3d98e8b0f6a17942da51cd98524732865d0ed27ee432c70287b31d161ed48fa9150a19743b486593f70f663a2c3da85e522821c5c8e48e351f3e48128acd3f70f6643b474587b504f209f48ac50ed8f7a09e413e8e051c4243b4849928ca2b33814710928d22b245429fbd3f720b643dc31a93f7190e08842f390b7050a3ee4a3387bf21e242548b4908ca16f416c85b928ca1ef1ef413c827d216e4a329fbcf7127ee1ed411082df2a164b1422d90f704f209f46ec8c4b1d1d43de3de863521ee418469f80b3299e38d4750902ea0c33dc49fb87b50bca08841a78d3520c248c46a09109243e1efc9e28d670d5a34dc85f843f206143de31a828321ee3a3a7b8d50b05be088460d8c1f21e202d49188257058d376e8ac928ca9b726dc3da923929b541de4db87b5247227c46b74d239e3a4ee27d0ce6f2a693c0e781949b1f414cd6a4d87c10f764cd41e6822105be348c3d9907705fe0c2c1868e7f0f7e376c7b890711a7e3ec49a1904b09021a941778d371af21ed474587bd074638a47b28c55193e473a83bc7c10f764cd469187b3079a088416f90771f323c646d98e8b24424c7c674908123ea1ed422d8ea10bce52dc6ef930718ea531c7c84dff9bfe1f029a8d3510f81481690287c0a6c33f743e04e49a936392284dd49b213541562f390d920aa16f273cce790f8150c6a1887c09c431e0c3e04ebda9363af2886d49b22195136a4d944ca92f526ca4b5329a9364ca287fd49b21fd3eaea4d8faaa6ff526c9bf503fa93640fa6f0d49b1bc132b665687c0a6db4db43e04dcda9363732695cd2b0f815496a4d9524a9a7534c3e05249a4921f02747ce8f0f81331666287c0a75b526c9d64c4b98961f02a19d4330f814cb6a4d932ca19718c43e04eb7a9363ada87bc7690f813276a4d8c9ca5e34bc43e051d7a3ae1f02942d2850f8149be93787c0a2b345643e05213a936484a7cbd49b1f2d44de89b87c0a08b526c8224e37a93638da7a4d49b1f3142de3c187c0a32f190c3e0530f8c8a1f02705c6b50f81424e42b87c0a013526c78c4e03a936380a8e7d1cf20123dca674c7c10f663a2c3da83cd263e116c7508f99244236cc2f384810c5a33a48498f910c12477a90ac7b31d161ed4910931f08b63a8490a8481198e45a492a8e0b22ca4c3a90ace8b0f6a4c7c22d8ea10bce4204166925523ea45946bf951b22d235f4718921f0f7e47249a18ddf19d54c3e71887be9c171ed482591e09a471f041e687bb266a179c11082df2a16533c84082cd1cfe47d435493f720ee348c22d8d7f0f6a49548b491651c160f34a85822105be0b34354933508b64fdc3da8ea1210247d4a67930f28d2350c8f04e0b9c621efc280861325b93ad690e912aaa231ed4a88891d1d6a382aa4dc7b9293615c43db549ba9364a0c78e87bb29364a0c90a87690f7a09e48cb82df25e242dc0f78e931e92526c94187bd21ee0b7c2f5929f23aa432c7418c3f18be34e47ee87b69e931ed43db87bd1e92526c9418e2104321ef413c90f705be4e4c9b6926d07124d8290ad2150d6a1d943c187b6a42b485410c87baa42b526c94186310f7a020c710828705be0e8c7b390f70ea61d6490a8ea50f6600f494090d120e2033462f8c9b03de0b141c4936b19424f546388c7f296649cc8c04ea5a9361cbc6958ea527a943de90e929f0ae21eda710ce210f7a1edc31890f6a6a72c6c77993529c43388431890f70f6d38863dc949b250654b41d180831c4245740de87bb04f23d64a838f51254200f4a7091b29c4354b4a4d9283074609e40418f592a0e3d447b387b31a5618943118ea50f72388473b8fed293a4d066389340a93b526c3d98d2b0c4a188c710949d0e5e1ad490e92d7209253448d08d2f1c96139c2998ced19b63cac6cd8d1f201e1052a83d49b05b64a0a630c7b901060e8c0de8c7122ba3d449508c61007a34e48389507019953867ee87b6a36746cca7053618f7a020c9b04f2d9e5a309c6158e9ea4cf499c3db549ba9361ef43db85710f061da435a911ca9373554a4d8f590f761edc2b883cd272640527acc7b70ae21e0c31f8e68a9373554a4d87bd1eb21edaa4dd45d0f753d467a88f669cd312048494dff9bfe496a9a8c5710f064d4472087bca5ef307460f823125ed453e638914eaab355643d94e798ae2521e2f285b4aa5b54b49dc525da4ba37b2a67cd551836308405994cea5034a04a4350778f821ef46239076a4ef45a493b50938f6e33cc8495245837235da87ac3a304f243d43db501fa03e4912a0ac7bd1612) (ReplayFast.packedGroup 6 0x1ed494287b69bb31ee40938d23250606f43de8dd928521eec7ee87b69bb3049409392831bb24d443db54298f7a020c1d18c4718e14d463dc85e726a137663de8dd91a4606f404187b905ca00f41d18c1f188e4bcca14923720e234e409e80cd188a4e6c8db553b8b72126425f52f38f7a020c1d1827905b63d427e4d15f295e28c4311862524a641fc7448a0699fb33f43db51ad8f6606f407e91aca1ff427c24d8f609ba712042dc5213a3be500a9c7c1bd02d64e3a8b1c3cd1aaa458c90952b1a5623552909c3cd1aaa09e41d192f724254ac605992b0984b41fca5d51cda39a1ec28a7d14f1f0d307e60f8c251ba543b687690ff1f91426e84d9282a31b4634a4d92f298eb31d43db50a9a152526ca9d5037a06e4a0aa14d4290f7950ce8b09432a25744ac3d85243a4861ed288ad11526313e8616f87b898cb31949014e159c2a3e8266accd51f41347668e8d54996332c4a5b52f1a5e249ac3e05431874650c2891d1230f753abe75787b49fbb3f743e0545da8ba3552793c72d1e4d4a36710928ca5cf4b9c3dd4dbb9b761eeaa6cd4d927714a3e9478fa0a0d741ac6aacd552505371e6e387b69fa742cc7e98e96a9874874a614ddb9c42376aa4ad4951e9d40d6a9582831c0a09dc3de9425206954aea95827920d954ae83690e18f7a438415d91f52a560ae4626942527d202d48388d412a6a32fc3dd87b9204639fc9fb94610f66319c86a5023a7d202bc3de8cbf0f12179c8388d41146247d4811893129c6348c4f88ff116362c243de8ef315a61eec86d90fb0f723bdc55f8cbf0f123ed4a718d2313e23fc43dc8ef721b62afc6cb90c1171a40fc9d792b9271a42cc6da94af134652d44db4fb58f6626847da8db50c263944859913d1e124e349e492b919764ebc4db90991ea64ed484b4fb59262538c69189f11fe22c6c58487bd1de62b4c3dd90db21f61ee477b8abf1a8226846da90b3271a4ae49d79099241a3ed484b935326be431c49889a11b6a1ecc4f887bb197e1e2422d85e7267244348168369218a4c0448e91791dce4aec7a98d37083a26da811c7b521aa140439f86c10c261bf48529022a76b45e49da9352a12f48347da8e6f212e43fc7128f031fbe3faa9e4d3391a7543563da90d50a021cfc9e491de98cf1eeca30845b18ce32fc3c4861323b6394489e86a70cea323c8ee50d58bce1ed486a85010e7e359c7c590a51a6e33ec7d9553585764fa483887b92a5647d415d93e9015e1efc5c787bb1dee54d43de8ef3163628c458482b9055e2afc69189f116fa2b4c86d90fb23e24544569893129c627c47f88ef70f7a3bcc58d8b0922d238241368eb91342365c3da8fa7083642cc99f938d26293ae64f88a05225945464988b8f0f7e179c3de8ef3163628c458493f50d4e1a848a894e31fe228c44d089a31b2e3e9c859938d25724ebc84c920d25a23fdc87f8e251e063faca8b8c5d252216e28a8ca05225b24c4a718ff10f7a3bcc58d8b091b6a44b4859914928aa4e348c79314a25b24c4a718ff11b6a42cc9c6907f0f7a3bcc58d8b0924a6543484c920d25a23fdc56990ff218e38949af8f0326a644b298ad2b91fe64ebc87f90991c4a483498a8f029ad726d43da8dc91ad5432e96891599fe643fc7f590ed9e063892870c2bb20da0a0c9f4818920e141b6a128f4aaa6b54d43df906d04424384a9a87bf015e24c4a718a312a562e3c87685e725b616d2876d3f721da4564865915113423a2c584855f1b6a1ed44da8eb9163627c4a758fd31e0e3d4c22d8ef31d624cdc569948f261a16142c590fb213228747768a0516fa47c4906936725a24b2c7fb8dbb22824d4c947913326524f44810891d1b814cdea9a87bf06ba02bc05a85e7044243b486591511a2a3a2c1438ded0abe4cdc3da85490a96151435386a1265a37ac727941922ca4174136826b04ce4a248b48d931a7201646a38da321a6346476b85b90e2a4a4428b87171a4d3b5e76b8e952a414cdea9a90cb21da02bc9fb91510abe3a2c3da80b51bda0a1c3df906d0bce088499b91650cd2344c8ee85c30b9e471a99bd535266e1efc1ae86a91cfa3c8c61e939d25123b6c1348dd122d2364c6b0907b00b23ff488280e51b4e074c1d6952f28a2384c95a932ea1c31ecc1a793f721c24b6c93187b4a17b06246f65425850e406268ac45b0f7e0d74a6a90ed044249548b28d15015e0abca1293f49a2b43b4865845b24aa45941438d1527ee1ecc74587b5217a434c3df932d06ba535499b85e505be08849628d4921ae13d46be8edb04d6374417882ef00fe38cc8318e830b714b1686587bf0442116c143866b21da4fdc3d98e8b0f6a345485e90d31a261c5492a916506ba53548a8855f050a0a0c2f282df284634ec17892c5195249fc76493dd1e22037466c92891d6a3a62a6ad0cb14624fdc4d0915f0f6643b47458fc729d645442af89f121664e347e9856d1de62c6c14387b51e0e26d48ac8b091dee0b7c11091f529aa12042d98b3d258a4abca38893108b611a492d8eb1123a493c91190fb23b64bbc3d98e8b0f6a17948e4871524814bbe81692ef29e24ebc84c920d1f6a36ba8edc7891bf54546865828727ee1ecc8768e8b0f6a179416f822122a247d4a6a848108b611e423e91db0f121404a378cbf21aa379c6608dfb1bba33e478286ed2139476e8a884692196)))) (q (q (q (ReplayFast.packedGroup 6 0x1eda667cb0b0f761ee477b8abf15a628c466790770f6a48e44f88c9b13421ecc7af8d2b23a24a0c3de82e519fa4a3480c92c3126236d4859938d25724ebc5be8b3d21b64c0c3de87b925060b9466787b52472020c7af928d20323e1c0f789b7193626843d98d2b23a233f43dd92c312623d4c6da8a3113e245e4a22944325be428492990c520fe24749248a06a607431c981935f27ae4b843de87b925060b9466787b52472020c7af928d20323e1c0f789b719361ecc69591d119fa1eec9618931167a28c458587b71f5a3f749b6939f2142247484752e1a41a47c4970528d9ebe382c94687b6999f3d7c6678e790f6d333e3db8f5f1c16326c3d9872f0e3e333c9378cca9ebf3d7c6318c9b0f661cbc97c87bf25061ef416d827901060e8ca6c8e1122263adc1608c38a9b33d7c6318c9b0f661cbc97c87bf25061ef404187bb22263adc3db8ad325061ef4041827905b60e8c7b392f31462326c4d0915f1ebe247495e94eb18c61ecc39792f90f7e53644f88fd3215247d415982bf1d1a31049a050a99462326c4d0915f1ebe247495e94eb0f6653644f890b3271a42a43de83a32506020c13c82db1ebe326c3d9872f015e1edca6c914f1d1a11f423c91f323a231ba854c93107920f0c3de83a32506020c59e827905b6318c39792f9171e1efc7838b0b229e06e4746847d08f247cc8e887b9157e0b2c77b92b905da2df47568a0521524d346dc90c6a22717ac96d818d03124ccc88990110f6e11e490e8e9b1a86452c3dc4c399a46453a620cc411c1230ec61c8f609ebf318c64d8e1b0f65318e3db8c630f7a1ed491c83a32506020c64d87b305b609e49798f671ebe3a3490c8c3f2682179c9994f5fa5061ef43da923901060e8c7af82db04f23d9c97987b718c6326c3d990d929b6487461f8f7b26823d4463b8c6b08fa11e4a5291d124da0b2c3dd837f070a1aa46d593430f12116c6fe8ce31bf5536e3da9239136e326c4d0915f13e228149418f5f25e646f4a6d8a31271a3f643de808307460b6c13c8f67167a1edc63187b31616247495e938520fe52ec911847d08f24a7ca52856d23be47446718d0b05961eec56987b9157e1aa46e590c71dee39348678b7d1fb61a045c7918f215131be96187ba9ebf1edc7af86250c463a227afcc9b0f661edc8f28c6325061ef4041872f20ae4df438f9551243e416c35b91a11d1a0b6c13c8f5f187e3dec6378f518f7a0e8c0418f671ea23aea637c7bd0f6a48e41d1808318de31dc6358c712a423d340c6818926160e0476c91611866320a631c7bb19361ecc3978c630f7e37dca1b90569aa31ed491c89f120ee26843d987b7216647946a84df7946241dc3da923913e2326c4d09283015e24c46da8df718c61efc7378b8d15a63f4c83b87b5247227c464d89a1250602bc4988db521664e344db8f530f7a09e416d8b3d23ea1edc94189f11d1a316c8bc8b7d157e372c7204df7a5b64e4c3db4c6398c64b6c9c987b698c74a0c3de82db0f7a09e48fa8c631d1a1eda631c7b524724a0c3de808307463d9c7a893ad23ea326c6388199245e4d0463187b90f6a01241b492830f7a020c64d87b3007237dc2f78ca718f216e42e6917f1dc2310c7aa8fa9021a3ffc0e94df78f6e37dc8bf91dc98c7318c61b8d951ff604ca720cb0b218e545485450cba41a419c8654f17a4723c5c3da5251a4a2456264dc7bb19364a0c0de87bd01061ee4172803d1c1639046119237019a02d43db8f21206a534a91bc7bd25061ee401e923719360b947b18f31213e3d2c3de8c9b246e39047b1920b25061ee46118e0b016a0aeca698f210f6d3d2e89387b71e9649348eb520b99fa4a0c3dc920b22ee02d405f90ad05de48b413b952b0f6d45de9418cfd22ee3d2c3db50ad8f720b9401e8f31215a501c69181bd27fa46dc9a2935d1baa0e9ca6653fda25e0e9c9fe4f6384321ee2611d2831936390491b8cfd1846308469181bd0f7a020c3dc82e5007a086413d80b31e623d8c650919f019a314464c82ef1ba234e48db80e726bb0d4c9ae4e41a5b61ef43dc87b70bce390291bcc9b0f7a1eec7ee87b699374a0c69181bd0f72326c3da923728521eec84a9282a46f1ef413c8d23246e4a0c3dc8c47031a326c3da87bd21a2307c1d19285037a020c172803d1ece3d448389143019a438c75d52379a461ef41d19283246e359464d87b521a21ee460f9285037a020c172803d18b245847b38f511942313c8378d391a8a522c92b9009275a416c9f087bf0dc20c5438290071cba1eeca9480e9054d495e94187bd1a46020c0de87b9183e434401e82e5074631647a88c4f1a72326c3da8ca1246e48bc942929520e20f2406680e918fe495c0a08c6098b309e43de4c9b9a461ef41d19283037a020c8208c712506348c3de87b9074606f49178c9b04f2316264dcd2325061ef40de922f21a21ee460f83a301060b9401e87bb1ba209e494a907104323d9c6509127019a46dc66e8c9b18fe0d4c97c85eb0f9652cc3df91d5075a4112820c7b926ae410489352858f724a1410c87baa50b4a0c69187bd250a43443dc8c1f074637643da81bd01060b9401e827920e23d9c89380cd26ae31c491b8c9526a1311669183a3250606f404187b905ca00f489380cd26ae315c63892371ba24d4609e91b6a50b1ef43dc928523ea11a489352859bb2) (ReplayFast.packedGroup 6 0x1ecc8f287b725063a346e2927b1d6e4b6c9c94e5f84f23adc0c68189295a46fc3dd5147a8961ecc9418b3d18ae3adc96d91471cbe1edc9c9927a9b8b512c3d9872f1ebe4a0c6e29223167a18b462b87b71d1a47948f5927b2a3a40d48359393286e1a942f3845b1be23f8c6758cff27f619aa911cb09157e488a62bcb3d26ff512c3d9848509061a34a524dc5a292494ca2589a11b6a348c4f88dc4a4472df458d9135289626848af8db529d63f54952922321f647c46a3950d26fe54549af8ad3218d47ae06a80af23ca47aa7f6c7b3211e3fb448e4cad8f6e179c6564e0b9ebe382c9088f20a31b372c8c6541d8b9a5072a25cf5f28961efc62b8e930f6e485c69189f10f723d8449894e31fe2452450294a90f6e116c2f3944b0f7e2e3c62b9283037a01fc55f94e71ebe0b7c01e8b1b226a309c94a83a314622df4584938d22b61eec56990fb1dee086495c93af21323fbc70a80cd239647d481a8f271df2521459e920d25a245645ce8b9f21864cfc38892bb0992334c8b4924d0d4e4c7c7049067079209a46a65217a406485a70ac219184e4a0c07280e128e62cf490692d122b238541e482ef1d0251c2958cded256234d262bd2830f720b7c69181bd00fe00f46178c270f76086462b92db25061eec3dc8d23037a01fc3db94c522ba452c14190f91f25315e62b936b268246143db80cd1c320694a62903520e24a549d681fd07920acc9ce9152a1f3179c87c4f9384323d7c94182df007a3e4c76e8ef9249a0b2a8a5c18d037a4dbc8a5909526ae1ed2a62cf5f1c165312a25cd2313e21ee47b0893129c63fc494181bd22922afca7382df007a2c6c89a8f0f28961ed44db9501146242cc9c6915b1aae448c6ab8abf25061ee4a738d2313e23d8449894e31fe23c3c4db95012166512c518938d22b606f48a48f5f007a2c6c89a83a316fa2c2473790fb0f6e1eec5698ef725724ebc84c8fef21fe2cf490691af21da3fac8ff935326be3e9486351238f6e281487f907f0f762b4c59e92531dee425495c9123218e54fc84c920d1ac639bc3dc8ef71a463d7c6c8936f16fa46bc8f14d919dee4a0c03f915d037a00f47af8c5716fa03348d7907123c743b47f592d123fe2e349a991bf23c543fe941807f1ebe0b7c6178c2d090251cc87f8fe29aaf2afc3dc94e71a4627c47b0893129c63fc478789b72a0242cca258a31271a456c58d91351a8e3d7c3dd8ad31dee4ae48218d571b223b9c1d18b7d286a2c249d790991fde1edc89a8b1b1262538c7f88f0f136e54048598a31271a4ae49d790991cde45247af951d167a48348d790ed1fd647fc9a9935f218e494c502907e9dcf355c94191d128961ee46918f61037a01fc8ae87b70bce3b9c8b38141264a1ab439792b29b234a0c3dc803d037a0b7c6c887b90f763bdc56990db157e3c3c83b87b5247227c49df90b314624e3495c90431cde2df44d18b1b218244d46178c27136e3d7c4988f53279a53cc863953f21323fbc9bc87b91ebe4a0c16f803d037a01fc6178c2d0f6e51cc77c909ea6f32cf490691af21da3fac8ff935326f24b7c9cf4d57a5063c3c3da87bb212a512c6ab87b91a463d840de807f1ebe3a4c8ae87b70bce1e2422d8ee701ca459c62b94731aca4b6c9b793491f1e1dcc4258d4324b6403483d8cc90d42333468093e31ae218a480586ad20be4f92773c7b708b64a0c0de8f5f0f720b7c01e80cd239647d48388ee71a8637f466684c3093216e2806d3f52a3633348068d9c9ec34a0c01e81bd05be364284fd09f1ec1512ea258f5e9fa33bcc7e850aba156365c69a50439636410aa91d52321d93af6863935f261a3af27f3cdbb26a53c3e78787b69abb3d7c6ae8ef31fce54fc9284cb5a5ce4262787cf5f1e1e32d43dc4f8b8bca3e2a6f9c54b1be6114c2d68f8c996b1cfc9c087bb250608642f285010e7e32d4721847d083a16e42a1921d1a0645946bf91c1234a4874941815525f14696791815725f1340e7af8cb50bca11f42dc85010e7e10742a18e3b1aae1a8435687891a06140439f91a50dfa34a471c54df9afe537c740d0351dc94be697c92730a323a047a04e578d5238ea65ac7bb25060b7c2f28cb50e7e3d7c72b871d197234dc685946f23ea16e465a8cb91a6e350c9418f5f0f760b7c39f8e570e3a342ca3790711a1e469469485e50a021cfc7af913d1c7632fc3c48d57278a1a8472886fd0cea348488c92911b2e1ecaa37c21928de2074a3682ca997332d472b91a524e6348c39f871d2506140465c856d24f24e0c9f1929f0c5234a428e9441201653dc7304cb5996e32d42b78db0a7034e049be52b5a25e4ad48d3936b01fe4dda820d2830f720b943d990d123a2410489392e903da41c2893d2830f721ecc8e8904121a24be43df91bf20e1410694187b905ca00f479885eb010606f41d1904118e206648688f5f224e3b74aa78c4508d2315c6f18dd12762337469c828903da4be461d8e590f7e382469a86a927823ec2686c7b708b63a842f28cb124aa377c6868c74a7cf035c0759472a7772e3c8ad94ef218e4eec9f39250aa9f020c17280cca4f749ecaa791eaa3f71ecc07f91faa31b431c8c650439fce410c77995409c5f38bc9c25025a47240943da4c2593421ecc95e9385184949468f89250a5bf27c496f9016a85b30fca164f5f9ebe382c6678e931e42)) (q (ReplayFast.packedGroup 6 0x3c2c3df93430906507a785cf0b1c021cbc9c08f7b0f6e33f47f1940325ea554435b91a10bce4ccca0787bb29d63d7c941862d08b61a946c494f9193a484c69e91291a6a49f46a490df1b5251cc17782b7275a3bec13583a120c5500e3db86230c4a484a7f1c7b71fc6188c31292129fc733f418381891a823c2c700872f27021eec3db94eb1ebe4a0c97a86b7234218b42f382df08b61a947f194f92426500c894927d1a920ac415a82b71b663d246f88ebf1b9d35266a48f22a4fb1eec178927d1a9350348b28d4926113c2e10c87ba9c034a0c3d9803d19fa06f49c087bb0f6e53ac7008d411b2e049478580fd0f7e47ec939938f0d5a40dc6e88d391a4a474431193f327f24d12700d2830f664e047bd87bb0f6e53ac70095291ef61eec67e92830f6600f40de93810f6e3d7c6a480ff23f63bd481d8ec7024e3a24312905725d61efc08581fd1f2a18b491090ab2ab53a263d98f7b250606f48fd8ec71a863a243db55299ba254a495593f926894aae3dd81eb25563222a94c03d0f7654a49f38d38a7f30b7c94153f3a7e632249fc9276a703487c3dd87b729d64a0c16f821927021ed41b487bf0d5a527c3d9872326b74a0c01e92731dea4d6c7974f7b9ef61ecc9418cfd00f202cc0de8c1b18421eec6f68f930f6d3dee94180b30f76086416f8cfd2a5a01e40c68d3f1842306c3db94eb1ebe4d0c8f284811d1a1efc7bd943f187e35a43db86230c4a3a226b4d4a5281e4df46b48c9d243e45a4a488d4918e218b41d08d1d2a3a556c3528deb244251e47264d1d8f7608641788d1d01b239541e4912ea6871cbc9a1921b20ad4eb615882b527593bf67798efc9c173c3c3df54eba9d6382c3db54eba50653ac3df87b9157e351c7af944b0f66545469189f11e1e41dc4db8e6f171a1cbc5be89a122be28c499c860b283652bc859938d1636415c3dd8ad322924dfca1b87b71faa3a3493d5149a506539c8ad915f295e2cf496c89311ea645e48c653399462512c3d98f5f29d61efc69189f1157e1ee478789b726722e348a489a11a8e4a0c58d91351bae3d7ca8a8d2313e23c3c83b89b71cde2df48af92830c5a193c59e9435253252bc3dd8ad31fa642cc96c938d12623d4c8bc918c9baf1edc50287891bae41fc92995271a762cf462b955d1d1a47aa69dd4eb0f7e2c6c55f94e72a2a39bc5c68b7d22b62b4c8c65135963628c494194eb0f7e1ee455f94e71ebe512ca8a8d2313e239bc5be89a1226a2c2469d862d167a309c6da893125b21eea69dcb1b146253ac3df87b925060b7c55f94e71a8e3d7ca2587b32672348c4f88f0f20ee26dc7378b8d22921cbc5be89a122be34ec5848b1b146253ac3df8abf29ce351c7af944b0f66545469189f11e1e26dc3da86ad171a45243978b7d134244d459e8c5723fa415c6a887231a4a39143438eff15a64e347f092b921f64ebc84c8fef1bc24a5c58f935f218e3f2489092991e1248cca1a904f1bf23ddc3bc86ef0ee63aac66f8ce12a664a8a69dcd3b253252bc859938d20ae4dcc8ad87bb15a651347e491791d0a4a1a69dcf5f1a7632fc3db4dd7a2be375ca574c278f7e3c3c83b8b8d21664e348ad90fb23e24564968920d21324ebc56992b8a9d71ee4a75944b0f66309c94183c9078620743db8fd5204a545c62e933f1ba64a0c03f82df28961ecc3978d47185e30b461391f526fe3354a038e8328261c7c3dd91d12191374e8ee8e8d0f76374c96c951b0d421a9c94850258f763bdc8a48a05289626848af87b329d61edc81289f11fe252a46e38a31271a3f64a478ad3250601fc40e83c305be2df48889135123a4af483f92531b9649147f491f526fe4eec96c93430ada2c6c8218931171e4ef48f88fc31d064b2c65a8e14a77728c48a4944b0f6640944f889a1257a41fc929821922be3fc4a548dc7271a3f6494182df16fa444489a8f5f23ea4dfc96c82cb163624c4354925b08b63f0c31791db25962afc9dd4fe994624524502944b1342457c3d994eb0f6e40944f88ff129524e34569891d257a41fc9298dcb0f764a0c88891351d1a3fa46e992d912623f0c96592e7163642627f4c7b71d1a1eec922920d14624524502944b1342457c3d994eb0f6e40944f88ff129524e34569891d257a41fc9298dcb1dee371c7ec948f25062df488891351ebe374c96c89311f864b2c97393651fd23fbc8d790ed1fd647fc55f939f220e4d4a7ead44b21b21eca6e9c2c124f54916a7587b725062cf462b82c11d1a49ea66acead19aa4912a75d28300fe53ac49882df01aa1edc2f380af1d06374c96c87baa9d7348ca758a311fa953aea2589a122be36d4a7589f1216628c49c65527a89626848af94eb22922814a938d23216a4ada7ead44b1342457c6da94eb1faa4a946e28b8f157e456c7af87b32a2a348c4f886ad1cde2c6c8a4872f16fa44d43db8a05268641fc92994ef2086367c9419147295a4524a2589a11b6a1ecc7af8d2313e2281483f92530f6e545455f8f0f136e1ab47378b1b0e5e2df488891fd1a4a2b4c8ef90c71fda3eaaa56c2791d6e06340c494ad237e1eea6cfcb091b3e42647f791e92292512c4d08db51a4627c4502907f24a6545455f935f15a6431a8f4cb1f252e46bc8768feb23fe47a459e91fd1a4a477c6d84dc59b8a4a0c72f944b0f66488c24284830d1a5292911c7b72896) (ReplayFast.packedGroup 6 0x42be50287b7079a28c46aa8b1b0f7608a485789b51cba3bcca2e8b09232a48843c487bf171e0bfc78e89f11c6e3f3c6b7903515a63f1ca8592db0b0a28745be94a9271a3f64a4790fb1f721ecc4d08f0722be52bc83f9253261a42647f787b91dee535455f90c726be2c7c88b92d11fee322c15891e5123a3a34a7a927b239a4b2c9c5939f2829322e77b89b51462355459e8c8b12623bb47a99508a82b50547244fb9879a0a0c1428fb90f71542e3db91950f120f343df82ff244238dc14187bb050a542c7dc87b8aa171ee472e8ef328ba2c2458d8a31215e26d478e89f11ade1edc3dd91950f1226848af87b31e0e52bc7e990fb2a1628148de938d15a6521c7179179261a42646aa93c5167a48346b19367079a2e3c645941d123a423c6dd935327423fdc9949021273e4072a43d4870f6d3f1e3db91950f121efc17f83cd244238dc14182850f763f1c7dc87b89f8f1edc8ca858b278a2cf472e8ef328ba2c2458d90af136a3c744f88fcf146235bc5028589143a52a49c68fd90f12523c87d8ad3079a2e3c3d989a11e0e457c7e394bb261a42649068d631c3e38bc9b392cb1b764d4c9d08ff7265240849cf901c9c3f521c3db53c58902521a78ecf1d1aa946568ca90af0f6e116c3df93c51c3d46568ca82ff0f760f346aa87b928f61ee48ca83cd1cba42bc3db85e51aaa4c7ca129035197e38d46f38e3b0de23abaa3dc7b328f63dc49569074a32b4c7c3db87bb079a35548ca92db0f7240d416f923d1a2946563dd8d55232a3ebc16f87b89f5f08a46aa8faf1d0946568ca8d6119e61edc98f9035284a32c422d87bb04520d741e682ff1cba35546e78d5505be1ee26e7cdcf247e37ac92a8da523060e0468a87b8a63f32c43db845b0f7608a41e68e5d0bca355498f8e690f6e1eec1e682ff1aaa15bca1e8e1726b21ee270bce5d0f6e116c3dd82291aaa0f3498f9255196242bc2f28ea11c2e377c6838f912846556c8fa8fa1210139a673487bb1aaa3ebc8434e699d42377c734926723ea3f043dc545d9cba1eec11487b70bca0f346aa827928ba116c98f8ea11d46106c9078cb11bbe31d484891db25b63adc3df4e5d8f6e1ef490787bb0f7a517465883cd0f6e08a422d82791aaa4c7c751841b1d420b6c1d180831ece39743dd822904f235541e6945d263e1edc28092f720964b7272ec7bf05fe3adc96d818919e63974335866723864594a8f95390f7142be3dd82290f6e0f346aa90af0f76355474587b31eba4254a3087bb04521edc1e68d55061a0bfc73f946724ba1efc69f8ee5263e1e2472b54618f760f34a3087b8a15f1ef413c945d08b64c7c751853525ee483c85792dd1d6e5392907c3cd0f12483c87a52f784f20f346aa92f722c63e5c91090ae9d4717946aa8ea329be49b272bce570c26385aa5dc9f1140a41fc4d087b70bca28c4a5d8c251c5e53ec48e5509a5a227c4502907f1de62c6c3db94bb218e4d7c9a98b1f1c9254246e6525d9aaa497484354dfa3ea1fd4a6f550baa161ee270fc7b50bd61edc70f8e4323bd542ea8583cd1aaa1eecaac87b505be3bbc84080b5217a3bbc1e6950b299e355416f87bb210202d473f8e3725e630c46178dd125b208a41ae926128d248543db50bd8f7e41d66aa87b720ea4b6c99a4eef8f76542c6aa92d9186230bc6e882292ab21ed41e68eef217a30acaac87b51dde35546f691ad284a4bcc3dd85eb186230bc6e882291a9651fc1ae81fb1afa39f49218de6a8ff0f346aa955904f23bbc6f691ad05061ed4a1292f30bd60b7c6a586ad28fe379c91e90e10f6d30ae3df835d03f635f473e87b729aa4fd2777cd551dde3554aac92f30f6a1ecc61584eb0a8a53fc3dd87b50bd6363c6188c2f1ba208a41e682ff03f638c46be8c3519e23e747f2871719ea4a4aa7fd4ff0f7d30aea8583cd1aaa1eec58d8c2b186235cc518955925b224c47d389b51a12348c4f890b3271a09e45848ad313421ecc758930d21323f4c87d8b3d241a358c3da8f0704520b7c05a923f284a4bcc2f58c2f1ba24e2c6a593a51bce1efc5c7835d03f63fcc6be8ce5123a2df47de8fe71c91379e6f3933aaab335543dd92f31d1630bcaac550b9aaa542c3d992f31cca487c6aa92f32a161ed462987bf05fe1a9465487b7198e1eec8b4822903f63dac6be82b1192e525496d949b19d132a662987bf19521ee2629d50b0f6635549798d4b0f6e1e243da8c5319624c9c8259312a64f1ed42f593272875487e90f8d5525e618b4a8587b30902352c3db91dd0b9e170c3dd835d1d161efc3da87890a0217947c58d8d214a37cc869508f92624b2c823908ea3db0c2c1b08e8b23da1eca9a4c7b708b6179c71d93490f124144309861119e6496c6d294049c031ee42408e010f6a1edc8f78f0b1c021ed478787bf27021eec3db94eb1ebe4df439c87430d4a4774796928319fa54b470087b50f6e3a347af86a5290e4b6c8c88b0929d630a49c59225288647748b795111462476448e8a051ebe33f4a9689f11c0226d46b78fd30f763bdc56990b3271a2afc95c93af1dfa1ed47878b7d171e1edc83f9253218e4d7ca468fef22b24b4480f939f25964d9ca7a9385134632f429190fc9e5b18b434786950d223cb417894731a0a3b42796c7bb1ba238247969169295546461d191909e1708643dd4cbd997a3a6a700ce010f6e))) (q (q (ReplayFast.packedGroup 6 0xe8c13c9501060e06247019221215e3d7c3dc8e010f76086483893db0d52355496c87b708b6495486887b31a823a846868d991a164bd2a87c7b5136e0da4086950f26ca38ec9c5952118e63572838cb1b247e348c3dc87bb2a0246fca928ad3215e38046aa92d91262538c4f88ff11dee086459e94eb146247d405a82b320e24dbc86887b7140a1ecc4d085e721b236d42dc891d1d1a42cc7e9907f0b9e46449c68db916fa3744a068dcb1c1226d48b4950f27ea41ec6db8fab0d4e362aa80cad3215e1efc55f8a311a4627c470087bb1aaa1ee496c893129c63fc478789b72a0242cc9c690db171a3bdc59e8b1b21822df4737918ca18342bc70087bb1aaa1ee496c89311e1e26dc3da8d2313e228c43db90c121b22474502934ea18326dca8087b31346430291fc7b7247e486496d90f8a433281490c90af29d61eec3dc8d5505be08643d9949726b6268c82b94971462348c4f890af1c021eec6aa87b925b224c4a718ff1134636d4859938d0f662df491f8b091dee2cf47af8ad31fa64a547878e6f21822afc98690c71dfa4d7c8f8948d241a46bc8768feb26a647fa94ac7b91a464a548578e010f7635542f391f5043253ac3df906b193a0da46cb90711a8607f49c991df199a537c6bf83c91c0d415e55f905716fa42bc7008b3d1ebe28c43dd8d550f724b644988db529c6348c4f88ff11fa62b4c859938d25722c2477b93af1dfa47c45c7912c9c0f381c7a783772569525e5188d2313e242bc70087bb1aaa1ee496c893129c63fc44d18db521664e3483f87b316123bdca758f5f0f6a26d47878f53171e2b4c7e98abf25724ebc77e949726be431c92994f328aa3baaa4bcb7d215e380459e91f11612348ca758f5f14625234906949725a2491c8ac9477273d4866502923f23ea348c4f890af1c021eec6aa87b925b224c45189219123a3e9c6aa87b9140a2afca738a31215e38043dd92d91262348c4f8923f23ea486448e94a9271a456c5be8b091dee2cf47af90fb1e1e39bc4db8ad3269e3af46aa87b9140a2afca7390af247e47d490c891d23ba1cbc5be8b091c021eec96c893129c6348c4f88ff11dee2cf47af8a312a024d3c859938d22b6543477e91f11de639bc356949f15a61bac8638eab26be147ca46950f241a4e7c8d792472a453bce5188d2313e242bc70087bb1aaa1ee496c893129c63fc4a8090b3271a48fc55f91f5243224745be8b091dee2cf47af8b8f1de62b4c58d909a9d7b2e3475e4fa78f6a26d47d38f0f1e0e41fc3df8b8f222a2df48578e01167a3d7c6aa87b9157e539c51887bb25b224c469189f129524e348ad8b091dee543477e91f129d62b4c863935f291a4834a4b92d1248e45649cf928f1b9251da75ecef31d7943ee5be90af1c022cf43dd87b915a6436c5848f5f1de62c6c87d91f1171e2afc91f91f523ba173c2e19219123a3bdc95c90a7275e1a843538fd1219552a6a718ff1216652a48238ecaa47f2c2491f9080a7172e745cf938b1d5a0cdc76681b901ce44aa91fc7bb0f7208646aa82df215e380440e82cb0d5248fc3df82ed07860f2496c87b70bce116c6b68d6308d254ea6b1d0af1ebe35543dd87b91c023bcc58d8abf29ce28c469189f125b224c4a718ff121664e348ad90fb247e2e3c3df8ef7167a24746b1891d215e3d7c6aa87bb0f7238047798b1b157e539c5188d2313e24b6449894e31fe242cc9c6915b21f648fc5c787bf167a53ac85387b3134606f49888b7d23e2281483f8db92a1a3f4490692d122b24e2c0738eac9ac72b4c95c93af1fa24834a4b8d6326a64d7c8638d6b251e45645be92d0a14f42bc7af8ef3163635543dc8abf29ce456c87d8b8f1c021eec96c8ef7167a28c456992b9275e3f4490694971ac64d4c9af90c7214e42bc70087bb1aaa1ee496c845b171e53ac7af8ea11d3632dc31794a51a164fac8c7915916fa4b42853c9b7140a4d3a6b6cd550f761ee410c90af1c024b6422d82df103a0b2c35489311f4e54046da89b71342268c75090951b2e386c74d8d6d214d48fe56990af1ebe35543dd87b9043238047798b1b157e539c5188d2313e24b6449894e31fe23c3c4db950121664e348ad90fb1cde3bdc16f8b3d25724ebc7e8920d1ac61edc71d8b8d22b22df49684e3b9e1e1ed435694eb1ebe38ec378949f0f664d6c39150819aaa1eec3dc8219215e380458492d91262538c69189f11fe23bdc16f8f5f1462420491f8c65058e2afc5698c1d21664e3495c93af1fa21edc502845b20fe3f845c68b8f1e1e1e2465f93491bf633043da856d29963f5c9e487b29fc342bc7af8ef316361eec3dc8ef7157e539c7f090fb1c022cf49068d6329d628c49d0935326be431c9299455231e45645be92d0983b42bc70087bb1aaa1ee496c89312a02307470589b6a9970a0c14287bb2996355260ec283050a42bc70087bb1aaa1ee496c89311f4e36d44d094cb9b2e532a6aecb8f215e380459e94eb16fa3572a92c7bb215e38046aa9525183a54f29d0d0af1c022cf49068d6327422df485d8ff69d373a6c8f04f4f9e9e31b49cb8f249d3711f423c8e9aaa1f28144f8950f211d3fde7fb8ff921d943063da89b72182518a857c7b9215e1ed43db8d55183e42bc3da8e8b0f75307e3de8c1f04f21eec9f7936f26693a2e11083cd1aaa3a2c8f687b3235a41c47ae90951bdd) (ReplayFast.packedGroup 5 0x3c8691f8f20a5e348fc9784e21a47e38827b6d23f1ed94bb691f92ec998b48fc6625019a47e406289bd23f226d48a691f92289d4f48fc7535197a47e465a6afd23f1abd4c3e91f930e9c0b48fc7025203a47e480a908d23f24213c6e91f8f1aa0cb1ec42349065247f1ee491f90af0f7641c46aa808304f23e4c91f87b90f7654048df8d2321a2380c958845d26de42bc700821920e24f6c3548d5501060e8c13c92d905be53ac39794e3007200f491787b71ee6179c86c808f1d8246448578e010f7635543dc92d90f6e179ca71803d1e021cbc91f9501237e434470192b108ba34d469f821920e24f6c3548f5f243a3a349de8e9919ee11f42b690ef294a477c6ef8deb1cb546468c881991aee34e46b28c7f1a9607bc8c494091b053e4e3d981bd1f261eda917cd23247e0e8c3dc8d55245e35d4a6154e3a47e1ee43dd90af20e23554041827929c606f47c987b6a9c71edc5188d2313e242bc70087bb1aaa1ee496c893129c63fc44d08db521664e3491f8fd32a0246fca9290711ce64ef410c93db05da1aa458d83c307922b4c77b82df167a53ac7af8e3b0ada43648ee8b8f123a4e2c23e925b1bbe493c55f8f3126ea43145be918c9c074344838923f0f721eeca8091bf1aaa020c0198e0325b6452c3d98e732779380e6aa87b900661eec91f90af1c02086483893db0d52540404192d912620b7ca758e031e6a2df466e9095134236d47a987bb0f7208646aa803320e23c3c8578e0125b248fc0419501237e549466e90951c06416ca828e730e5e34f49ed86a905be3d7c2f58e1b264214dc29885b91eb63cac6df84e72822377c92d9269249e1eda7a9c9b71ea645cc5c78e3b0f6d45ce5188d2313e242bc70087bb1aaa1ee496c893129c63fc4859938d247e3f4c58d8ad31dee086416f8b3d29d62afc798918d22e645e2787ca311a4627c48578e010f7635543dc92d91262538c7f8923f010654048388cdd212a26846da90b3271a380c5be94eb1e6a2c6c5698ef70f6a26d47878f07171e2afc8a45095a12a500470d87b499bb380c82d923f1a461ee43dd8d55010642bc10c82df29d61ecc0de909519ba1ed4820871e9c071ee491f90af1c021eec10c907127b61aa46aa8083074609e47af8e030f6e488422d925520fe35543dc80331a7a41c491f90af1ce64ef42b791df1a16529283fc7b3037a3e4a868c7bb0f7248fc8578e01043241c49ed82ed0d522c6c6919501237e54941e183c915a635541d1827925b224c4a7189f11fe20b7ca758f5f146243440c483070f66268470187b7140a36d4910845b21b242cc7e9907f24aa24749c68db922ca372ca878d23247e)) (q (ReplayFast.packedGroup 3 0x3c6e78d921120ca1edc7108cc51ac238146568f6d232e4c3c2f387bd01060b6c90187b3037a4e4c2da847d1bfe3edc3da922918ee4e42908c7b71c0a48449764f1b8f6e38147108f1b232e1edc91c87b51c0a37fc76f4f1b9e361edc7028cad0afe3c5a914d0650f6e38147108f6d245240647908f67253e4bc490e942c9f6f48a47db52038f6e480c8579065010644dc23c847d23ea0b6c2f38e051c4250c46ed8d5f2092415480c8ea7187e50cc7b38c5f192234e49b087baa4071ef43db92031bb7376c89b50af8f6e179c70284690b9a16ea832d0650f6d32b691f8cac9bff48fc6ff4ddba47e376a9b0d23f26c1) (ReplayFast.packedGroup 0 0x1edc78d923f26d9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082000805000080004008000000000000010084000000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082000805000080004008000000000000010084000000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082000805000080004008000000000000010084000000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 86, 91, 100, 159, 170, 187, 204, 206, 215, 229, 235, 250] 0x400082000805000080004008000000000000010084000000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
