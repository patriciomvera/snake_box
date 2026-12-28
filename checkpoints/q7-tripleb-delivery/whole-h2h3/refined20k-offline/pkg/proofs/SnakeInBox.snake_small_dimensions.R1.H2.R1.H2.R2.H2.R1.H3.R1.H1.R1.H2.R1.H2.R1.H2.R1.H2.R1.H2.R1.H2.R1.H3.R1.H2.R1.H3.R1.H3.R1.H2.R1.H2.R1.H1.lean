import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e635c69893)) (.fork (leaf 0x1021842c821) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xa213c2684b)) (.fork (leaf 0x1422744681d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdbdb035e)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11d80a)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1a228448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21e434867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be35c678c7)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1922a444809) (leaf 0x1458da))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x102145) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x130830)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xde1a433827) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ba3544e895)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63cc71873)) (.fork (leaf 0x1021fc3785f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe0dba24c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11f88e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfb5ef3dc)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb5563234)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x10e18d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a8a4)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63ac7186b)) (.fork (leaf 0x108175) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd4da2246)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7a0d416825)) (.fork (leaf 0x1b627c4d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x106605262)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba35462895)) (.fork (leaf 0x1c61cc33863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x20238440861)) (.fork (leaf 0x17a2744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x102a03) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12689c)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11e88c)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x5602c)) (.fork (leaf 0x13a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf7de825a)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xda1ac3182b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb155b2b4)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x129822)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf21d439835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x101147) (leaf 0xd159b244)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x114e22442))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394568a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe35bf37c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61cc31833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x120890)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfe5f525e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb956b236)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x11018f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12b8a6)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc33837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x720dc1a833)) (.fork (leaf 0x17a2744d895) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x109e0c416)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa34c62895)) (.fork (leaf 0xd619c31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x13a2544681d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa213425845) (leaf 0xdcdb2362)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023846e8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc05792f0)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7)) (.fork (leaf 0x16625449883) (leaf 0x159eac556))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf5de4258)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646a899)) (.fork (leaf 0x102169) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da3ac728e3)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c7250)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3b47586b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xcf597242)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xba1540e815)) (.fork (leaf 0x13e2744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043c861) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe25bd24e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e61d439833) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758730c)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x11620c05803)) (.fork (leaf 0x13e2644b893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfcdf225c)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b806)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc758db)) (.fork (leaf 0x19e27c4888f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x101153) (leaf 0xee5d5254)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1dc39867) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd65a5348)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x108e0a264)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1a433863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023f44087d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021fc3d877) (leaf 0x144681286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc3d802fe)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x73066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12e82c)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61b43582b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15a2744888d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea5cd252)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1ea1d439835) (leaf 0x140850))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd2d9e33a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762744d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1318b2)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 5 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c1380)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0xe618c29833) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xff5f73ec)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbc5712e0)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1a224447889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf1ddc256)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021e43a869) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12581a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422744a88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x10c15f) (leaf 0x10ae0e41a)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e636c698c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b1360)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be35c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbf57723a)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5)) (.fork (leaf 0x340580a012223846010) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21a433829) (leaf 0x118629450))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b235c6a8d3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13f84e))) (.fork (.fork (leaf 0x107145) (leaf 0xce595242)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xde13c1780f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x101dfc260)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xde19c31827) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2844f897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c59873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145e84506))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12781e)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e61d439863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc6d8623e)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfbdf03de)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb6565234)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x13e2444788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xed5d3254)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c5586b)) (.fork (leaf 0xf21dc39837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd5da4246)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x107607262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 1 6 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1021f43a83d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc357f23c)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6a054)) (.fork (leaf 0x16a2744a893) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf8dea25a)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb255d2b8)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2444688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe95cb252)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac718cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c336)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e003fe)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 5 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x18628c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61ec39853) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15222414809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfedf63ea)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xba56d236)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x110a1f)) (.fork (leaf 0x14224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf0dda256)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x106a0b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd95ab248)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xee1cc1b833)) (.fork (leaf 0x13a26c4681d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10a60d418)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235462895)) (.fork (leaf 0xe619c31843) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c4778b1)) (.fork (leaf 0xf61cc3585b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc2782f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc157b2f4)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x4e01c)) (.fork (leaf 0x16626c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d8aa)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc758e3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe7dc8250)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1f63b47586b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13766727e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x122894)) (leaf 0x3603c0600b115c2b054030))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xea1541a815)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 88 [87, 86, 84, 96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114621440))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xe2dbe37a)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61dc39863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc8589310)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12f82e)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb8569236)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e27c4780f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xee1cc33837) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x124898)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xde1ac1782b)) (.fork (leaf 0x1422744d88d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10960b414)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1bc34867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x720d412815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xc4d82302)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xfadee25c)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec35863) (leaf 0x11de34270))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb4561234)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xeb5cf252)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d42a835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123896)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 1 2 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a433849) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1288a0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61cc31833) (leaf 0x13466127c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xffdf83ee)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbd5732e4)) (leaf 0x10f1a5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12c828)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021e43a839) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdb5af24a)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xba15426845)) (.fork (leaf 0x17a2844e88d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x10c611266)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635c69853)) (.fork (leaf 0x10218428821) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0xba16c2684b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdc5b124a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11d88a)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20238460881)) (.fork (leaf 0x1a22c448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf45e1258)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433849) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de3ac678cb)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x11e23445883) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5388)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x103145) (leaf 0xcdd94242)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1308b0)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 4 1 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xee1a433847) (leaf 0x13583a))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2dc4f897)) (.fork (leaf 0x14227c4d897) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1021fc2f83f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe0dba372)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xea1cc31853) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc658523e)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xfbdf025c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb5d64234)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x10f18d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xecdd2254)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d638c6586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd55a3246)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106e06262)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0xee1cc33863)) (.fork (leaf 0x1ba2744681d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d479873)) (.fork (leaf 0x104a07) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xdedb624c)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c436869) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5702e)) (.fork (leaf 0x1aa2644a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d61b435863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb1d5c2b6)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13a2444688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1298a2)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f63bc758e3)) (.fork (leaf 0xfa1d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x10c147) (leaf 0xd1d9c244)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11562326a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18624c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xe3dc024e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec39863) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfedf625e)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb9d6c236)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10ea1b)) (.fork (leaf 0x12223c46889) (leaf 0x148860))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf05d9256)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd8daa248)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744d88d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x10a60d264)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xd619c31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2744a81d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4778e9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda13425845) (leaf 0xdd5b324a)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2023846c8d1)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128649276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x87)) (.fork (leaf 0x16625c49883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12d82a)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x104169) (leaf 0x13783e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3cc728e3)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe75c738c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x122814)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4e89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11462126a))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfcdf23e2)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb7d68236)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea15429845) (leaf 0xee5d53a8)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x124818)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10960b264)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219c31827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc4581300)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x79072)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12e8ac)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x11a804)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2744680d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeadce252)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de3ac6586b)) (.fork (leaf 0xf21d42a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x123816)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17627c4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x105603262)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19224444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x128820)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcbd9031e)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf825e)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be36c6789f)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbcd722e2)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf25dd256)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021e43a859) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12589a)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x20230440841)) (.fork (leaf 0x17a2844e895) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1338b6)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c69893)) (.fork (leaf 0xe61ac33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b846))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbfd782ee)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x85)) (.fork (leaf 0x13625449883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf55e3258)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15623445883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe6dc638a)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1101e9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x10c145) (leaf 0xced96242)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x7a0d40e815)) (.fork (leaf 0x13e2744d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd260)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1bc33847) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ee35c5b897)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x2022043e861) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x12789e)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1e61d439853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758723e)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfc5f13e0)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb6d66234)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x19e2444788b) (leaf 0x1478de))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xeddd4254)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac6586b)) (.fork (leaf 0xf21dc33837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1328b4)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1a433863) (leaf 0x110619430))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023e440879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc357f2fc)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x72064)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf95eb25a)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1d61b43584b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb2d5e2ba)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2744688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe9dcc252)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd259d338)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x131832)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 5 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61ec39833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xff5f725e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbbd702de)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16224447889) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf15db256)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1021e43b869) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd9dac248)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1722d41c835)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10ae0e264)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xe619c31823) (leaf 0x134838))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1f61ec3985b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda17426845) (leaf 0x12681c)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e80c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4f01e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf75e725a)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb0d5a2b2)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe7dc838e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3ac658ab)) (.fork (leaf 0xf21d439855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd0d9a244)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762744d893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x398370680ce18823026) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e27c4781f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x18622c41803) (leaf 0x147e88288))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe35bf24e)) (leaf 0x1f62f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61dc39853) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x120810)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x18620c21803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12f8ae)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb8d6a236)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x141852))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd7da8248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x109e0c264)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c698c7)) (.fork (leaf 0xde1a433847) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021fc3d83f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ca38c628a5)) (.fork (leaf 0xf61d439833) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11f80e)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef25c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb4d62234)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12a824)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63ac718cb)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd45a1246)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x105e04406)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 1 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c64859)) (.fork (leaf 0xf21a433829) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3946a8c5)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19226444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe5dc4250)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61cc29833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121892)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda1341680d)) (.fork (leaf 0x1b22644b889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1005f93f0)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac3382f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xbdd742e6)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023fc778bf)) (.fork (leaf 0x16228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12c8a8)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021e42c839) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdbdb024a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c27847)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10ce12266)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20aa259c16b085112c60af8256895f0bbc33686970ccd12b60eb8992895721b443b89a6894f20d425344a990be216c4d344a790720b92252c61f1319128e17982de89430254126449f823a047c171449d84ae27a4129449b87ce125e1ac835505bd125603f80de87cf0bd41f3449386760d0417144919c5a38f21ecc3d918e511361ec8c7088970f64637444987b231b2223c3d918d50cc61988b88886b0cc45c3442786622e12212c331170510861988b80866f0cdc5bd441f866e2de220ec33716ed105e19b8b74882b0cdc5b9435d86ba2d72209c35d16b510461ae8b58881f0d745ab440d86ba2d52203c00b1699100e1cc8af488030e6457943ff87322bc21fec39915dd0fee1ab8ad286c30d8456143f986c22b021b1c36315690e861b18ab2866b2a941d08335152d0fde1d08a92857f261415f4155930a055204cc989013101564c4805487eb1e2c4cb43e7879a0eea1f2c64f0ca2269a1eec115131d0f66633800118d10ece0e989928763226444d82e087370c5c030831e86cb264435e8a1d0d750d7e5658acd011f1694047899486bb2d441778b52866f2dbc5b8816d82da264a199cb5f13c62d82198cb7d06122dfa193cb3d16762c3c4ee8b1081df2c940778b268017002c59b8b25164e0cac005837707322cdc1938ae515ea2c1c005839906ae2cdc1938b39163a2c7c5878b1116062bcc1d88ae286572be44ed8afa864f2c9c5928adb13a22b72005c3b306620e6457b837715d20d9456c836115920d7c1958333066e0d74193800b1c7638e452c400b8016299a193c32714e90d761ae8a7e866f0cdc546433386662a72195c32b15590d7e1af8aba86630e641bb835706c20d8c5858b0d15f22bec57a8ae515ce2b6c56e8ad515862ad41cd833506622a5454b8a91150a08ac541439b954a2a7c550810307350ece1cc837706ae2c845918b0f16220e945838af515ce0ec65698acb13962b321d2cb11161e2be44eb8afa87430e8454082e715050e861988a848737189c4c7439995d60bf4576437786ae0d9456b435786ee0e641ab833506622a9c5548aa1152a2a5c5488a85044e2a0a1ccc363156d0dde1b08ac486cb0d941b1835f15710d961b08ac686c72abc0018ab086c32af41748abe86bf0cac1ab8aaa86570ccc1958a9a86670cdc1998a8a866f0d7419b8a7c86bb0d741af8e391c6e295a1afc00b14c90d761938a7286af0cac19a8a9886570ccc1958a8886670cdc1998a7a866f0cdc1ab8e371c6a29521abc00b14c50cde1938a70866b0cac1988a8686570ccc1958a7886670ccc19a8e351c66294a19ac00b14c10cce1938a6e86630cac53b8331066638c47178a4e8667002c52e4331864e29aa195c32b066238cc7188a508663002c52f432b94da0c9e4c48a688017261452d40098012286c00543138012286400543118012285c005430f80122854005430d801228440054007801227ec0054005800a26dc0034309800a26d400342fd800a26cc0034003800a26c40034001800226bc00142ef800226b400142e9800226ac00142e7800226a400142e59316261c4d142e3931226144d042e1930e262c4cf42df930a26244ce42dd8016260c00442db92fe002a16cc97900150b5e4bb800a85ab256c00542d39112002a168c88700150b3e3d2800685871e7c00342b18f3a001a157c79b000d0ab63cc800685571df400142a98eee002a153c77500150a8e346800685431a2c003429f8cc6000a14ec65d00050a6e2e18006852b16fc003428d8b7a001a144c58d000509b62c1800684d7160400342698afe001a132c57d000d09662bc8006846f15dc00342358aea001a119c54f000508c62a58002845f1524001422d8a8e000a115c5450005089e2a18002844b001c2a080048447001c29f80048443001c29e80048437001c29d80048427001c29c8004841b001c29b80048413000c29a8000840f000c2998000840b000c29880008407000c297800083ff000c296800083a3000c2958000839f0024294800a83970024293800a838b147c00441c38a3a00220d9c519001106c628a8008835f13fc00441a389f600220d0c4f90011067e27b80088337125c004419987fe00220cbc3fd001106061fd800882ff0b9c002417d85ca00120bdc2e3000905e6170800482ef0b7c002417585ba00120b9c2db000905c616c800482df0b5c002415b85aa00120abc2af0001052e1558000828f0aa40004145854e00020a1c2a10011050614d8008825f0604002412d82fe0012094c17d000904360bd800481ff05e400240d582ee0012059c175000902c60b98004815f05c400240ad82de0012055c147000102a60a28000814f050c00040a582820002051c0b3000902860588004813f02bc002409b815a0012046c0ab000901de054800480eb029c0024073814a0012038c0a3000901be050800480db01dc000406b80ea0002034c0730001019e035800480cb01a4002406380ce0012030c0650009017e031800480bb0184002405b80be001202cc05d0009013602d800480530164002402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25c04c462180020aca2c2c0030b09187e177814886f30de44ca437d86fa26521bfc37f13290e0e1c18994880b0c3420243818702265230ec2e900f1037606e898c81bf037c4c640e181c22632072c0e5131900ae173802a83b307644c9461b88562662219c433133110c62188998885f10bc4cc41838612060a24cc30f093107560ea8992837f06fc4c84617837226420dac1b5132106f60de8990854b0bbc3334007800e0a92305c8b3132d182645a89968bf71af44c845f98d6e26422fbc8b7132d17ce189897a8be324b44cd45ef9262266a2f6c929133517ae45689968bd324cc4cd45d1925e266a2e4c92b1335044e089898e822304444c745c78c6e263a2c7c2e90b1d16ce31d898e887b18c44c744378c72263a208c633131d0ffe31a898e86c70024292432b886e10f44d240bd882202f45a28b47167a2cec193832b017a2d141938b3b167a2d1c3238b2716562c541b18af90bb22bea195c98d024a2c945958b1506c62be40618afa817b16cc1ff8b27164a0cac1ff8b250b8e16cc05e8363162e2bf41fe858706be0fe41d085a307ee2a3c4de8a908b8f0ffc59285b3131a2c4458a80bd06c50cae5878b1506560d8a05ecaf9017a2bea2e1cd2b0a1e34b22e0c7590a3506de0db89908b7f031c06282de8b7b264c0c88165076512f6033805b0979045e08b898e8b77019417145a38b462a8a1ffc3ff165d16562ca8e008b6f16546ff45b387fe2cc21afc35f159d161e2c38ade8b5b00e40338318868733641a18cda83a70ba41ac81d28b57303c38e8c108b5334ac41d8d2c8b4f21e44c745a5862e05d418c456d892e0f441e04551989a0a5c62544b7983630746078c11180627e45fd43b9877227541e1442d931a037c4e980dc880f178c39e4401863e26ec18d405380a615b44c743fb91fe15f20edc1db13250e9641b8833134d039e4c680e71376038a1ccc25b04a90dde242818908c90d7634b869f05c10a5e1ae829713250d763b8898e86af16e4318433781d61472199c38f10762652198c6a10d460b820a9c42d133103be173855081d7054c25b899080170ccc2d28331066e0d845b6835d08020fec005835706ee0e645a68b3b169e2be41d280eb15f62be459e8b3b15962b3406485eb131903ae5698ae701de2bec57c8b3d16762b6c56e80eb0c46263a077caf515c62bcc5848b1d01de2cca1fdc3fb1606101c1938b188803101c1938401163a2cd40058b4e8b4b16445cb433397562ea42d28b9906662e6a2d2c36116d2107c21a84138b222e521b0c4130b4a0ffc59a836108022c7a2d2cb4b07fe2cbc5928b2716922cf44ef8b3a87ff0d8458d8b19074a0d8e19a8afe86c30cd41fd8b04866b0ffc2d285a706c20d8c2d183348b4f0d7c56845a58b0e2b822d1c5a3131e2a7c2b68aa08b472a7c0298aa08b4331640038c5a8b3b32540028c968b37328c17c8ca487e7166c4c78d6507e6359a2cdcd65110a359a2ccc599132e37444828dd28b3326446e884751ba516564cb8dfd0abe37ea2c9ce1d0626387a201ce250012389a200c3fb1612100c2c3837715c90fee200859306be0fea2c9c58715c50d7e565835f131a022c566459197161a945c6458d990e1e5c644458b82c207840ed45899326079402284ac8b0f2b6c04b8adc8b072cec59e865b0cae0b920ebccd319ce33a466c8cdb199a282c66241d3810201e2057c99303a602bc0eb458185ca0bf4171457f933624f436b89308af71f542bd457d91e6290c476457b8fb60b922bcc5c90aae15422bbcdb5087636da2bac997116628fc45a457386a60d24171457188ea0e6a2b7c55f132d158e448889305c1158635c89908abf24fc4cd428d931e18d4146855d8c820b922a7c1fb03fa0b7a2a6c49f006e03822a5c75d050626422a4c16f05c5151e2338469134915164e682408a8726440c48541932205440f081bc8a7f09740a882428a7b038c07487590076264229dc49f05c600dc074453989b6098411f453782d2093229ac615050e038a299c1fd00f114c612e81fb029a090a297c7a90f5e0b8216cc0bb131d014e029899285530b4c15482d9134d0a364c78635051a18c2296c493063114ae45789968a53097412a40b1849a094c058852784be0b8a291c7590eba26341f085218112037a28fc2870e7d147611e89c7048112ee40384ba8a371a54376873e8a3312d44cc45158ed61b9c3a145138eb21cfa287c843107e0b92286c9e503b114265e38bdc8a0b303c1318c108a0721ec42c4501943e18ea27fc82f144a20a208cc119131d13f640e899489f720bc513882c853f264c0ee89e709590a7614f829c89f31a5427bc66f0ccd13be6f2830f1bcd13b64c7828f023513ae08d898e822b263c4e7811489d324b451e8932812f025c2dd898e89cb33f468944e39ae60c346ba44d99c0e1362188c3111c2113661888e0e89af201426844d393221d6426944d58be217ec31b44d38d360a864c886b905421ada188ce0b06223832265c4cb131d134637786ed05c1131e40084c6899f258c4c044cd8e8228f43a344cb8c6228a431944c990ea20b214ec29d0d6d131e3ff82e083bb07744c944c5929225344d344c38f261f22260c82d148e209a25fc2cf05c912f60b5847f03bd12ee40282e089731b9c4cd44b78cf2265a25ac99302d611fc1d944a385f6128a157c825055e) (ReplayFast.packedGroup 6 0x34e203dc07b0c391c6663a82bd18ed1c5e02784788e2b0f441dd47118bf209942fd470f9b3636b46de470d86660b8a135cddb0916377212cc25904d61042385c3bf140e0eea383cbef18051c0e00082e0854714ac15185f68e0316cc51283fe8dff263c31f85af0b8d1bf62da858e84971f7c3ee89a68493092412583b287eb02fc06082de857b0fd415e89948df7241c47c88f48df311b401d831684a709444f28252827f26442d286b90c2d04f609f813d13491bde39e8a330e851bd62a587428de71e143c686288de31a6434a82e08dd700bc29046e985be153c37046e5913a266a371c1670c3d1af64c680bf0d791b860a781850c3d15c61cd8571120a264236fc05f00c6039236bc2df0a9e052236ac18913221a7428946d3927a1722047c08f13191b3e14b87428d9b26440f28039037114364c9850d0959157e2af85c88d931a6c47f88f68d8f0bd406086ac8a43263413f85208d870a2c14889a48d7f1da43a684cc89330ae43104479805e03040c3802a8837264c0f384790932106c0ec46bd931a09fc03e80de8d770a5c39e41b5836a27ac0db46b983c20794171455f8abe265a35bc2830a290fee34d83fa8d6b264413f814f036d1ac64cd893b111e1722356c031032600aa355c305060e0b7a352c895112e0b8234fc8950d2f1e4c31443e390c60f8c4ca4693810a038a32ccd931b5518ee6c98da68893361c6ad84488c7334c46a246378b0e348231acd071a4118ce6838d1a8c63337c67a462f996a33222cdccb5199d15462a8859a8c33305461345a3982a30b22d0cbeb17fd16765f58c0489eb13d45ee440d881a2ee22cccb9f177116562068bb28b272e7c5d945918b1a18ec699458d8b0e18e468e45878b0e18dc6844587888e18d467b4447882e1684670441787f2167466543f98b0e0fe420b844718f9161e2c68cb687f316041fc8633187d16062a6863118511536288862f182d144627c8619180113e627c85a317d913e627a859917bd13d621085911791108620684211769103620a840d1741123e00e801b131a02ec2a6435386a61f643f083490b010a6617788970dda13e20acc29902b10b1624782c4813b13d404e42c18a220b0219ac3350cb10e8619a8b2b0742164c5a14415866a10542c38b2c89df13bc2ca465589de1952327c64f0ca91a466d98dc28d1f36c46e1468d9b663702345cdb11b811a266c78da08d0f363c6cf46859aa21132341cd291a7d1a066938d3e8cfb34a469e467b9a4e34f233cccfd1a2919d666a8cea8ce3335c675466d99ae33b2335c42719810f6661983d88ccf30d41ec4665981a307a331cc0b183d19866068c208cbf2f945fb400b80162f5232ec00b17a519665958414866b196419a8b008cb32bf458b44039c2a100a21ace130805107e70a8e188827384c70c40bd817a2ef21fbc0bd1775002e05e800b177d0d861fb8ba2817b19642098435083e02f41b08b6a8cb30fdc5d3465787ee2e92201ce1708050c4670483108b2b37e42ca46559bee16522dbcdf50b6d19466f985b689df373c277464f9b9a13ba2bccdcb0af1156e6e4857889c7371c2ad444d9ac61132225cd6108950fce6af84e307e635b2271c4e31af518ee68c86399a0a18de679863599ba1686663859d8b1a32ca213cc83084d10966408424883b31fc20e459b98f6105a2c6c4470b36167463c858d191516762ce8c988b37166c65343d9988e0f62207cc43081d0ff662083fc8aa330f41fc44478c66111c2d08c3b0aa2313a2d0c5a118b918ce6128631982618be5fe861997d2168e5ed8599978a16465d88421881a2e7220acb41074110362c98591084210545b18b3f081916462c88b8e8b272ca42c3cafd16250d7e548835e89232a3c1af44038922100c2c98e228807100c71544918922161c2c98e208b0f100c71444ef89de378c2cc8dd889df13bc6f645798af237842cc8dd68af313bc6f5455b8ab6377c2cc8dd48ab713bc6f4444d889a0fcc6b8444d89c635fa225c44b07e635ba225c4e31af9112622483f31ad511262718d78884f109c224858d192511262ce8ca0884f166c6574425884a109c2c68c90884f167464f44258b3632b220ec41d084a163464744258b3a327220ec59b1955105e20b841d0b1a323220ec59d1935105e2cd8ca887b30f6420b855118ad105e2d08c64881f1134207855118a9103e2d08c6287fb112c1fe855118a50ff62d08c6087f311241fc855118a10fe62d08c5e87ef0fdc21380bd16ce10721fbc59117250e861d08425082e103c5b243a18b222e421afc3fd0b0e0d7c1fc83a107ee168a2a4c55b007a26321ebcd5707ae3552159c001063e0e6c2a482b28a8b0d7429782e10ad615e2299c2e9012a14ca0a4c2ef032205940a443138626257c4bd407985d201f403c453785d202dc04a80788a53264447f86790d79101e4b684068a4b09740a885450a7d145e4a789510a6e266227bc2e70af1135617784f6899f057c29440098012133a259c99912a212ca252c4d5131d1206240800907da142c292411b931e018c02c811a853b263430c8a21094906ee1e9831308d2141c28b41b9932206e44f081ba82330a744c84115822a046205ac2fd016910a621489988c5b1afc4c8437b86f62652314c0010f01189e45889968c4b0c4c28b40e381c626322e2c2fd0b89188e40b89948133))) (q (ReplayFast.packedGroup 6 0x155c072492f8a920c5a496c7e7133524ae3de831e8bb3154c07740c3818617644c643d787ae1a1a1a8ccb1197100be05c8187005d0d361a683511349247e48f85a9132913ae4c78117138613aa3c8c06f00e608fa32ccd910cb236fc32a83110f22136432885791b76369431d49299a6a249e2e78d4907e5249601080190a4e024c1294923917a36da0fccbc103f22f0a490c09b014608fa03bc077013e08fa39ac021003e00642938734923f34ac1ca8d2c824f008400f8b3d16761c7c093898d0fae263a3e5cd911b2e36bc348864f06221e4426c86510f96156a48dc76b131d24664a285f28a97152c48bc74114721cfa1a8ccd906a2336a489c5630f0e18a21a6ccdb069a3362487ccd91416336a31cc639089121ee4c7887b0879243643d890b90c22162482c991037e26fc0de48fb879a2652479c73d14561d12406c80d131923c60bd82e291d3300c60c4835931a2c4441a470f8ab611ec387458b8b16264a472c8790eed238601a81e503811cd624f87348a4f097429348df931a00ec13f80dc82e710a40b984308dd726341e8898d01821baa46bc9970ce614aa3fbc7f70ff60b82195c12102460cac24f48d585720c82469c55701dd233e22089a4919b0c6c4fe831880c3018403280dc816f02dc05c82de8b5b16942d682e2918f11ec6cd48c59322063445148b793fa0dfa45ac99908fe10a2459c99908fe10c2458c443133122be2f385e505c1044e08889d302251b8e0c886e2915b26541f0808906fd22a63788512914b0c344d3489d913a265a023c0470229023e3ac814f1321022e045808e914726442368892913f178400182e2909f213c4c9489d8c4e28c42fb4893807606da446c0370a5b0bb4296488b806e1eda444c297000d221e0228804910b263409b827b01b9220e12a89cf04a121de4c981d91382076a437c14f04fe08ea436c98d006e0f84072486b850e08ea433c05f005207623aec75d0eb2037401b898c90c705c4171484f808a213614783b29097178c4c7474b8bae178c3a5898c9093021c1bf484787ba01c408844bb8bce12ea422ccc519ca32c431745dd8bba1bf2421c99b0e4a1fe42e8483b81be01dc070455d8c7e157230bc1b701aa185a07fc23b01fe08fa41bc2bb063d187e0908123134905760a6815d0c3d20d61938415024a2c92419c4970e291e5618a8a0506391e064c9816103c20762342c30905c9138e4ca87810c450d862488baf132626445cd876106c22edc5e543d787ae1a12224c79507ae1122135c26b09c50fce1eb83f28caf124432b45518e3215421fcc4910e320d7c1fc8cce883b1c6420e44258e321092335c7190cd50fde24883f6906312441b0440d86be124420640bd892202f22c3c35f0e3212442c38d1a882f124438c835f082d1446248835f0a2116361af871909221632223c35f09221c642238cf48b2b0d7c24885948b0312441af85808a9b0d7c248854d184d13d6248835f09e91086248835f08411056248835f08290c9e248835f064d13e6248835f09f2301232fc00b0cbd18de248871906be18da327c26b0c9d13be13584ee8cab09ac32a457984d615e22adc26b0ab51a263ca86888d0f1e54343444b87ae112a226c3d71aa611322e7c7951b1511ee3ca8d8c86c7173c2e982e0852713c423d83f10526142c1b1481d8b9e174c1d8481b82d2187a40cc98d07aa017240bc99902d6095240ac5051835204e47c88fd134d20462318dc4901f1ef420289a4901b03944dc80e28fe71fcc3fa82e0901311fc0b383b2900f05dc171462d932218b45188560900b07544f681dc8ffb33641a98cda8fe326341ea803101bd1fb6607827918211fa61a0803706391f7e17882f705bd1f6e4cd86e7129e17b23ebcb3d0c8e2cea33bc0eb0cee090a3eac6e70a2a1dac519873c8cbb1a9432e82e08f9736fc6d28da88f8b36d42f08db68f870d7c2488baf09e91f0644789690bd11ef619e833f13491eee3d687b990ea21623dbc98d01c2271c07245658aca155407747b18106097c12147a5931a00ec1f085208f4705ac0ed47a18e821d142ef84d08f3f0c4432884d90f211e764b5899a8f3711144cc478d8eb202244c6465d932e24ec3c3852a8017124432e879b175a1e643c6800a8f370fdc00547998ec22e623cacd810dca360a248cb5f01d62d82135c99904d6264a1afc79506be152424847959322124401f835e8f23386c201478d86c202f23c5c47d0851178646188c105c9122e245847f11e9049659e812516750b0e025887b131d0ab62ee85e105c109a616182ad105d00be017802a846f08dc1348410846b171c11a843c8f07190c32289a68f03288427e477f931e0b942b4828c808700b4021802a8efb11fc232477b859a1882325c033005519263258649134d01ee048807a801325340044779812e09323bbc94f0b7220921d0cbc103ee2f0a19acbaf0b250c9e19a832707411dd665c8ccc8ee72f043628bc28ee323a447285c88ec736d44618db680bb038c02e80de8ec32f040f48bc282a726640a989ff08611d5e6cb8da88eab2f9c5f7474b823e263a334c35d0cd11cee09b82e28013242400447378916264a39ac09301691cbe3e68a410f9d1cb66818d0a8e4f01140ea472589e62662390c82f052a2092334c66905491c7e59e8b3b026b04d409d82e28e3b0a94170471b9a46) (q (ReplayFast.packedGroup 6 0x266c4a08952944b127c08a4a23931e21fc2dc85c69443024c1714a1f99b2092c66d4a1d8ab2190414e4a1b94360b82508c26104b6284250dc2e70a89033e067831694230f4c50849f58f060a724e6c55d053926264b8869b0e7d239e1f583c907791a5e297878711221a5a3dcc7870d2d1e7e2bc879e8eff1f8c3dc421b84361dfa40dc14f10351f663c3869e8fa71c942f44275981e09d460845b3944a16ca3e7c7b310f221622ecc56706621764170471985fa0b9232cc8e311ce1722020c9690f562432016c02d008119463e78a1f0fa516463ec82e4896f0f4c4d2831f03020f12248c65109b11126297869e87e712dc32c435b86b627d44e683f286bf0d6c4e689f51312112438c835f092216446a247cb896e1f2a3e1c9f5139a1f0a318c35b0c610fe64fa89cd13120fe233cc35b0cf113961ad84e4881b2734206458786b627344fa89890b0d105e4e689f5082d14464e689f50a2116361ad89f5139a26242c64595939a16522c0c9cd13ea16022a6c9cd13ea1532210c9cd08410c9e4e683268a1327d428444f993ea273427c465f93ea197a005c9f500162f945fc463786b627d44e689890c6d0c4625b831089b312dc26c4a1986b633e250bc9f517c528564fa8be094270d6c67d4a11863e0e6c0be8526836f258c0db47b98f561ee2280c5010b8d283e43f856b0f910106020802a941b0eec4ec83c292570f4c4954a0b8066031a3dcc86112e2175c3dc4a09931e172c43f86ff0efd281e1ea86f8888f27d41ad89cd082e18c43f584468f3f12dc32a879e940b26dc17e85e0912711d447f88931321280649d8089132927fe4cd87ef0d6113d64fa89cd0b2a14243cc84f48b47168c1fe49fd88ea23b24fdc5d1149626724fcc17f025e0b8a478c0a100ca23c23f5c90f198912de4cc8e0309e638121adccef06b633bc3f58cf086b726541ad8cf084f3302425b427584f209d417149f78316264a4facbd704022f6240acbfb180e20524f9c06305c50e0e6d48d35070527b601c83411199279e43584cc8db734e436d49e5918e36b24f1c7a70f5a0b8227ec4a909f9277e29289d493bb18bc4edc6190aa100fe2a4803f1321275e319863893ab149c17180870485274e5f3850517de23a24e8c27f0f610efe1e08a09077d273e16784fe93970fbc05d83c08fef175c4e5462985c21fdc31448fb90061fe43f388fb078120d62938256882b273420a8834939b2be40618afa93632fc460189b08e1f112c66846db92961c3a36cc6d90db60b82138c49304e21ef220ac415064e1f5c59349cb8eb21d0209ec61f027a0ffa4e4c08b0112188a11ac4a71042208c11a49c78d420a924e1c0eb0a550f2e1f483cb07790f4e1e483d28ae733642b98cda93830ff460c8c2a8d0b33643428cda815302a41264383924e365a04dc37b01360e0a1f9c98907e6124438c835f0b22352a1fec98907f915464c48550881f262420746679312199a1ecc98907b1105e4c48416888f2624223490d8b9a24324dec3e113291f36029804f05861f324ddc96b0b81031e063804b005525863c189610ebe1d02036c06900da09323aacc1b096e16ac3aa49b791621e6c17149b588de15d24d9cbc10d962f0a3f0ccd90fc2336a4d8c5051831227e3cd889e935f1d343ad89a6935b0014172489f9162227a4d5c08301d1225e05984328e6b020c39a478b8f16266226ac89709a926a64cc816b1169268e130825b134913ae04984ea934309740b18882933f149c19b499d9336200c2f6447588ea265c47f8990931725ac479498998720a0c61b40bd817a2ebc5db47378e6e266238ec6a50e3908be01f822f063611d423688ec930f15bc49d837e8c9b193432982e4930b172c4c749838ade17ba40dc1fb0816206a4c0c08904fe08ec4bfc9f1047125f62af888f132d25ee0ad8171070125e60bf8179070118860bb837a892b263416f83f509290b26164862092ef24dc3e049758bb6177c17041e783ce078c4d24973910221d41e1496f85c6149c043896780ee24843c880b492cb013403181d492b70bac4ad47498b961d224b1c03f01dd257e044823a92bb24e449b89a689ef080c27b43d387a626924adc3cd078521f63f9887c848309044e682429227021c17144f786ba13da467c995070227341c148ad92761a22332c76b0e7919863328661181e304460389f917f51a264cd85c9147617a2343c5db0bbe0ec223dc0c30e7d1136226847a883b113434343fd87fa10721fbc3f7179d02f605e8bd088f711ec344476588f63672213c3f31a62352a212c4250e32109c66145cf884a32fa225c42519790fce1f985ce850f353c2254283850626441438765131921f61038912902f082444c852f057a18a232ec65d132d20262b788ac900b253c39288168f831f044cd47fb832220223bdc5cb0ed2190c1ff469f8ffe1a7a356c2fb0d59137e2b784de85ff0bfc3bd402f809600ba2eec7fb0bb91a163ec85730fc21a122bbcdb51b6e15dc46746e388161b8a3dac8051325002643e8008885726640b7817d08550afe15e82be8b33195c2cc46938d26263208bc98f0126045a3d9c7b50f660b824acc94f0ba1255e204895588160b7a4a9c6dd0b91254649d899a8ef710243bd494b9a9a112a4a3c4f30bd1251623986249287263401880e4927f0ec42f64933911e24ec2f449318a92) (ReplayFast.packedGroup 6 0x227455c88bd095105664cd87e709e624ca0aac48513361f9c56a8997028a12cc49941479336265c49d8ad515420af447f8147017e05544cd87e7090a0514259893282ab1b5c4478a6a828f12144cd87e715422b544cb893b159e0e8c564899909020f541e2814706da0afc160836906ce004c03e806b090a2b2415f82c509c20b1c0ac899b077a178c3ea899711fe0ddc4cc816b057a22340e581cf09be1ddc129824d04ba0a5c0aa89e6911b266c4cb893b133205ac56c81530732094c2f584408eef266c3f384f31265110612f825d11190e8e242899b0fce2a8456a899712762b3c4cc816b057a0fa41f6844101860e8c05f87d511fe1ddc0a28ad91546054c1cc85eb0ef91dde4cd89970fce1214259893288830fb41f48881090a266c3f38aa115aa265c49d8acf07aa0af456b850715b61e5c3bb888f08812b6e242899713361f9c259893295af22044cd899712761214564899902d61f9c15e88ff15ae265c4cd893b0fce05140a384b30f820eea56bcad70f2e0c8c3bb8ad902a60e642f584650632223c5518037088214ac03e8527050a19da2f5c46908ce151c21d89a303420cdc2f54ad993361f9c279893295af12144cd87e7096624ca56ac96b13352b4e0998ad182720b8a220c99902d622743e98153073210ee220843b13492b3e4cd82010a9e17440a284b2959b26dc0adc15b0c3525fe2df83c083db07b40f5c1eb134921ae4bf886a95970fd41e04ac982f2056c56249339266266a240c4f105221202563c10d04712b164cc816b085d2b0e3ac85cb09992b061fa83d507892afe14784b49547064c5514abd816604b443b427782da0eca139c27704e60b8a19ac3350f32292255dc161085d248e4918db4957325c43d98858956f0fb41de4ab581aa076a4b3c08312cd15962b282e0956705dc2934ab180a6014421e488d911a149a557c0e904f6151a556c2830eb2037a555c16b04992a9e3a886d90e7d23a65f788e907f90dde2368376866b166419a896086af1dac1ab4a25931e2a9c5124aa98f2e2092553c15b02ea0ce2275c98f023a13aa552c16b04aa12d4024852694f3263c0c9819105be16fc53c4aa383220b7a385c3f50e152a8602786c6953f149c1294a9d8dba1d4454c4a9b92d6266a08bc98f023a045a54cc73f145a1d1254bc5d70e7d2a5660c840e950f112c54345b38b9616ca070c03b07aa0382549cce70cf116ae4ed85ab10f92a4623a852a94ab07844824a41932209fc451482b87aa2832201c49714a90c461888402905320ac5208828951f247c31c4a7188da00ec53845038bc6140a546cd35050d2a2e0a78148940f173c6684891806a06e240dcd37050d06360c6881a8c2f185c171443585ea281a209c4130869193659e864d16751ee644887b895130c9c2c94a8799a22a166738a1494cf345c3194a55879a2832514c03b07aa037a50ecd910c75284e5f38bef0b3a299a44fcd251a7109ae6dc826a90fb2f9c288850513b509c64d1834b14a905a60b4888284df09c413787bc8d2f1a8434b83308cd736d444f8db68bb3174c0e885d88ccf080c104887c884b199c21243d987b2109220fc3d90cd50c46188841e88270c442094679942619e250bca131a2128565098d0e87ef0fdc50b40bd817a285a207cc31081d25865e68a14845f28a44b0422d845a08ba29ec2830a791f9650e898c80831fbc02047b98fca1ee24fdc9fb133513de0e884f6902f081c40b4a838dca157a540c053052e03dc1ff47fb8ff6264a3bdc77b131d0156029805482ab03ac0aa49f9814627e236dcd230db5011e4c7811f008d14de03e853694db2cf459d8a6d0e3d29fe31786311a1929f669c8d171a4529ee141873e94f302540884a0b85ee282a53bc0810a6524664c881850d6921a643489188aa3061c0c282de8a9b15342a84a0b830e282a53ac9710f5623aa539c24d00e60952537cc190b45297e53789b094ab295429348619a2e347a368c0eb047516ce3688a5e851b263c2ae85b305191f3e284859c8b9b21842e687ce86c30d8450a4a1999ca2862537ca6f183129c61ea832094af264c5d78761088d16de1e683c089df1f7c325412b967a04ac59d44d9967a2cec52b871e84d713bc13583110b6e107c26c84028e871da43a14a3592ea19923a1ca350e85297e3a98a5f146b28d43a34a6f8b562fea30cc6190aa129b6002864c837f06fc535c0eb0a551f863b28dac8fbb33643ee8cda8c33293430c459199b2336c3f08590921f1ff451348459432243c422491b94d202ec48d4a6981861cf2533c50518310e66145839894c3263401d83d514c22972532cc2f081d298e6da89b71b6d298635e87de94bf1b443a987428f971d943e54a5d8076254a524cbcb142923be4778a4911d5296e19d8836915b266c44788ac94b3338c50c4a578612193252ac3451345294e141824294a327c41274a4f8dce262a4f0c23d13c208fa2e2c50917e1167e2cf85c4949b14242d049dd93ba18c2522ccbb1999290e2d089da947f338c50c8d0a947b11cc4d24a3b82a2124a51ccd1f125124d649d893487fb30ac1fe492b85d624aa4dfc31f137e0c722c0c5810aa128de6da8a051b6d1ab64b5888f0d9102e602580b90d5928ce4ba82e1146315ac077473b82621cea015c031005528ae3198a278c5e18c24a9c3d5062d044e089898e9283)))) (q (q (ReplayFast.packedGroup 6 0xc8c4cc848107aa0444016848504b6097c130825d0a4e124c1658ac502fe10043ca854701a607d209ec9971336223c4cd84a1132e24ec09e81110b9626640d085e9100a1a6c0aa432387aa00b43f4413d8fce266a088c98d027a263c05c8997133624ec25087e706ce26640b5828f02221b9420584090fa6153c15f82de8223265c250898d027a044215fc0950499072e26885c8822312144cd893b0fce263c05c89990bb60a3c02880bb07de13ac0238111012a0afc4c783ef051e014416582cd05c629e40e542bf896624ca0e5c15d05bd068624285db0022013c28c413d8342117409e41b1931a09fc51441a1890a12844cb899b0fce26640b581cb132e12844cc81b10596266c49d87e706ce26341ea802d0fd2149c21a886b090a2a842ed813d0a0e12040b584230732068422a813c83431a6c18b892b153a15240d0843f066e0f7414188ff0bf1072e21884f3126506c624284a1132e266c3f384b3126504f61dd8879131a0c8c4cb899b12761f9c2508367133205ac016848507aa2a8424081cb0dca102c20489410bd21f4c2a782df07ea0e6443587e9027a0f543f4807d133212040b5848507de0fa41cf807900f6025c15f83d50fd221ac4db843b08022844249810d087e147412181b1096d0afe30d87970596130429382e3100a0c2414b8234827b0f2c0358253049a097c130825d0a4e0a5c24982cb08020ce430d84690a8e014c4fc813c8397265c4cd893b0fce12844cc898d15420f541dd8323090a1a6c2ed86bf10f2265c4cd893b0fce12841b3899902d600b424286b112661bb437784f309661fa455c88b302e61e5c0e5852710160afc129413d827a101221dc4690a8e26d44d181a1066d0f2e17f8ac08777265c4cd893b0fce12841b3899902d6263401683d5154212041dd86e5081610243e985eb0a9e0fd416f8399079601ac129825f04c209742a3849308010eee4c683d5132e266c49d87e709420d9c4cc8481154205ac01684850d3623fc1bb85db0cba12844cb899b12761f9c1b3898d0d360c8c01683e90e160fa44cb88ff090a265c4cd893b0fce26644c68aa10bb612041ea816b1266223c27984b3073222cc0b982cd087601f405f881909be0eea32ec3bd017e24cc44784f312922534259839911660b3421d86d7061a03ac2ba87e90cb91c2e2428997133624ec3f389991542176c2408283050a1d0414b899b0fce265c499880510d6268a353c9a309ce09522f5c2ff0e1510ee55186d708ca03ac234843b0ae9176e4cd82010a9e174416684b28647265c4cd893b0fce12841b3899902d600b424280c30bbe178c2ed83cb0d4a0f545508481128217243e983bd07760804268839900021e1c44e832308160b7c035825304be098412e854709260c8401b883905c50c8e4cd89970d4a172410089990fa605ac24288ff0d4e22cc2f58323080120e64db8838911b139433d4869920621a2435c467067e1002137c33b068209ba423c2cb06760ce241cc2cb0c351dde04882528e9323844ea45198402153c37b8193052e1462353c99b135212cc3e985d10dde1a9234ac1890d72077a33bc3f50775197650288bd135e1c42137c27304dd169e02885a68b3f0a3c2de4215931a172c4cb893b0eb21a5410a86f08a5b20c45248baf176d1386141886a89bf149c0358252894325ac4cd42158cba1e1c33986a7113a104410a829c88831c44502414182820762208c98d0eb22732016c30100590f76293896705c50e8e21b8a2d08210b163ac82c486db1d643a4402d8d3600b21b4c28f0a310d9e4cd86e712b10b1e4f1890c857f025c416421591721e0a0bcc98f051e014424283ef0b7e29e41ee884713e6077a089caa305be013c25a402d842a266c3f38485132e24ec4cc816b005a08544cb899902d6266c49d8113131a1f9c15e848502aa054c37287db0b921f4c100815b02f100b64c7828f058e1b940a5840b0fb617a42e487d30402056c402824d0a4e025415f8aa30b7e00b2163c485132e263c147805113361f9c1f789330966051453c8518858b0d8c39f42c183de0b8a0fac3e9080905e60b582550a4e0124130825f099e0e642408aa508a21ed40fa805f07a614b20adc17902b5054e4cd898d02aa172c3ac87e5132e26640b5893b0fce1ac410086e705821c9448e880502a6093444e8263012e178441c863f0b3d0b064cd87e71266265a10ac96b1335073e14784a082ab0a5c56141478a4e085440c41139332121455081131332051c372899b132e24ec0a5840b07ea2a8416f83d50fce153c0aa87db0bd21f4c0e74113931e014414780bb07de2894089809515360afc4cb899b1276097414787e7159e201449942bf829625520e7c07d13321b9415e889d132e05ac242845d08a605640e7880504a619dc14b806b05060eec2f184cc839f097c12e852d006e2b34293415592d6266a0a3c99b0fce265c56a81470dba1ac20a3c99b132e24ec56a8aa1057a12140a380bf02aa1b5c0758159932e23fc447852a82ab266c4cb87e7028a12cc499414793362b544cb899902d60af40a385e310f21afc0aa899b0fce13cc49941558396054a0a3c155028e12144cd87e715422b544cb893b159e0e8c564899907aa0f041b682bf05820da41b3806b02b21154456844104a5072e4cd899712761f9c3588933111e1bb43778949129a) (q (ReplayFast.packedGroup 6 0x2644198899512d61b9c48d8457102237141e883bf07d60fc41f781a50ece1db4440899308fe18843f280af06fe039401e8997108218b42fc82a10cde0b8429782310f921f44483826d0a1e209c2d8857b12ba17ba115cdc511b2238c46183b082f3264447f85f9045600f438e80e501f205e20dec96b0dce246c6e2899507a20efc408899308fe203431080ae834b0a5c4ca83d11b8a264c23f86e712d60d8c40e85f50ca616242c581bd01d6271c0b68877034a16120decdc5132611fc2c4858b04fe06f2329c9910c4a19bc4cb4625932217e447f8996837b26541e88dc5132611fc4b58585037a21dc0b68299132d16166e286210fca0b8c1c881e704b3141c3124237932a25ac19886e7123620446e283d1077e264c23f823711e61dac4c780890c4202bc29e4237932a25ac373891b102237141e883bf01fa02241418dc5132611fc373896b00ba037c07182370c4202ba11bc03d01d62204373896b132a263c2dc876b146a226c152816d0cfe243411b838f098108de4c7888101421304171850f01aa194c12c82371206161248bc6ab05be102415b490d86fe0e042b78997057a2104295490380a6076207ec283132a25ac373891b102237141e883bf132611fc48187510f1a038c31080af131e28d444d87e509c102be08e80f9020203f407980ae8c43265c44787e50c420dfa408cdc508c2204438a4903932a25ac373891b1179115e6e2845708aa1c52480c99507a20dec50085ee918708c43e44693823a1a4a45ecdc507ce118445148bb92f225ec21746698cfe19a215bc2b70591212617186b903ee0d921c8c99509b60e4442448b983d221da45bc46d11991b663a986d9153122b61f7897e912f1e5c30d405983b601641d9489193d60752441c0c30bae0f02435c3d113952086410899a90d3080436e853e908323fc01d8990907b030c2eb87a490730fd43f882de9047266c4b687f910430d9c52587da887724ec21d44bf91ae12fc2fb426f892609bc40cc08713c1202e4308d3a8fcb15bc2f74789912e10a208dc69b132102be05784ad02360b8a2c3c83d1082269a0b7c16f106d0d7e2c3863906be1dde2d48d028a3b149c171851d015a220a15ac2b50591128625083fc898721d4261470b9a6e249a354c28f10091a264c682b9057602dc171849f10d9197615d83208c7f11fc4cc45eb815a03543da434791522632058c01900ea02c2138c25d04be09c41a3834f05c5178644882e28bb709fc4af416193261ae4171816110ed11be02987c8811b023405141bf88de06fa2d1c1e102be076a27ec993031212141c243a5874a13f22a6c27f0a4e0f740a8851c89f3264c24280510b3d04ce4c6808507b604cc06e437d932a22dc1be40a3932a028c45b84f8866b195c4c98baf176e0cd228ccbef102a30243aa44f9814602341be41ef83de264a275c28304021cfa271c52f14650506029814089bf26444c6803b107604fa26ac99902c221dc096842e896f135416244a1882a195c5db8a4917e213e452f829c88a3102c20483f4888325ac19889168877266c4b687ef0b91108e4c981db02e61ae220bc8ff11d906fe4c881e5006a06fa208c54f0a4e1dda1e9cbfb0a990f2e1f883eb03cd0f2616f86ab018d0e8602582de85832f045e1899307420b021ddc6e70bd90e6610086dd13c10e160f280490a190db65f38bfb0a0a105a191cbe717f61414521431f9b320fca14ec4150cae2edc52485930a12284c5f385110a0a168a13bc0c3099909862bc8a1d1b7500b6180802c846b266c49d86a50b9102ce09680b303bd08561c68384828305041d941a18eb22a5a0bcc29704ed04464cb84410ae900b64cb802d022104f64cd85c90bd208044024111931e0fbc028899b1276128424287e706ce26640b5828f02221b9420584090b921f4c1008925099e05e424982cb067104464cd893b0fce1284447898f06ce0a3c4cc816b00a2266c24285c90bd21f4c10084b302e6133c16685bd02f100b64cb899b1276128409e86e50342172437785e90222172c3ac88691292253411a802d02aa1a6410a89010d5227d2016c235132e266c49d84a1027a1b940d086890b9208042f48725133205ac1cc8481129a252408885cb0eb221a40168485100a133c12f826109260c8c14e831f0eb2172c3f28997053a18fc3c185e1120222742ba87890ce6104218fc7830c360c3c16583d30a4e0c7c3ca804908a2017c0ef43238a920c6c3ca83c90a8d08d64cb899b1276128409e86e50342172410085e90e4a26640b5840908161bbc08885cb0eb221a42428aa107ea0b7c1918297051e05543788787113a08d446188c1141108d630d8797046a220443c88210ada138a11ac94d129224ec1b68823046a0eec2e3436d89c60db426043239336265c49d84a1027a1b940d08689133210242058aa105be0fd41ea85c9040217a4392816b073212040168805099e093412f826100d6124c200844f0646151a1ddc8bb0f050db604b81d286470fa41e241a18fce266a0a9c76b0dce0db209ec69b133612142508111027a0c8c1dd83cb129a25244cb8999059624ec2e581a102d61d6443486b102a6055437686ef0f0e1e2440282e104be149c2ab8049053a104434a878312020a821e5c933132d0eee4cb84a10646266c24284b312650c8e3f3899a83eb0804454413d827a) (ReplayFast.packedGroup 6 0xa5c0a1816f052e1f9c52388030f3a223c10087e5020505be4c8875911fe19bc14c85f902da24bc1d982b90742264a0a1c3310402265417082c505ce26442a782b90932233c1bd809b02e2083c48286b91325040e4ca83cd1326162450585a30a9e0ae424c88cf0136218a01cc0b3131a20043ff87f91b8a0bd440187e7132a0f34506846108b6115422e85070a16028c0a18dc508c2116c22a845d0a0e142c17a8995079a030c0b7825f04ba09c408182ef137616fc4c882b90932235401c88cf02e2149a0b7cdc508c2371407e8998828723ec53b80d70662371417a8995079a097c12e827102de371417a8995079a0bbc0bc875911fe19bc0be803f028617e20becdc505ea23320bcc9951322050c466416f86c6040a0a1c995006600e416f8527057212640b888ce82070cc4170852f0286014c08180ee828703e418c82e300be1432081c03f063103f64c9828f157e040c24e40d79b8a035c4cc40f9932a0aec41b80e582f6233a06cc2830166263440087ff0ff2371417a88030fce26541e68a0d0662118422d845508ba1e740518a4713260a3c06c89931b8a26541e689d90a66039417786ed0fca0dec15c82df00962afc4cc40e58a66264c1478331132a3714170852f06c60b9c27580f905be0ae41bd821901ae266206cc8fb110611ec27586ed09a203640298045020614bc077803f0aae16940dc81c7106903664c98dc5157e266206bc993051e2afc083849c81671fe46e282f510061f9c4ca83cd141a118422d845d0146200452387ff017623ec0598201011226644c98abf02d60a3c08388bb02f902ce6e282f5132a0f345068331016621ac230845b08aa1174283850b0f3a0364141873f050637144c980b901760cc417a8995079a03f405780e50506264c4408331132a371401e89b901ae036c0a18dc501720ae44cb817901d614cc36b414388020dec2b785ef11b2238c46583b104560a8411887970e5e13541a940e5919a0c5c4cb82b9111e17bc2b7893d1402039413f82710a9e17d419b862481b337144c980b901760bd44ca83cd141a118422d845508ba1e740cd80d91b8a264c05c80bb132a1e743ac8991117a02242998997029e0b7c44782b90fca240206cc73f06c6207407e82ef0bde02bc2b78809028603640b7414382860c5a0cdcdc5132a0bd405d83cd141a118422d845508ba264c4ca80fd015e0224071417d808a20d207cc9930b7a2a2c02980f9132224c4077416f86f60ae429982de82870dc407440fd932a20dc0b7817d158902ce05d8dc505ea26541e68a0d08c2116c22a845d0f3a262c3a282831326137c3c680e3023a02bc07c853300460aec2cf82b31071028e4c986e710021ffc198896b04da1fe46e282f50fce26541e680a30f2e200c4cc80b30ed6263c506845d08aa118407e847b0176030c141898d1152264424c85bf05de1fec04782e10a5e014c0db40fd996202cc3b580a30f2e37143fc82f510061f9c4ca83cd131e28344cc826d103e34b468b8d411002291c3ff88fb02d61dac4c783ef198a0fac6118b27064e195c05e800b066a2fd4330841f1b8a11844cc847f08ba13546f784550a0e142c5d78da50dce0cc44b58995079a340c0ed83b3116a10bc0cd80f9033e2cec0f389a513222e640a181f30b262f0c2848bf118121d54532844b19a219b4272867b01fa06f4454889b0cd21ff46738a151a4634e44a5844d054a1d643b5898f132a02240d242a5961e128465c8ccd14b2342c68f8d35124e1d946d68691063e18e431986310c5e21f438484ae81fb263404480e2816737144cc847f0dce20043ff833112d609b43fc82f50fce26541e680a30f2e291c4018a4f0e8a1cf44c682830186115c408871509be23ec22e85230f1a00dc07186210166263c51a868701fa17bc0758809054a02840b68ab505c502ce4cc849f01f202cc55d426d93260a3c4c982970ff2371417a87e7132a0f3405187971002291c40187ff131e09b44b583310dce2a641f3873d146a293c141845d08aa116c2308687131a137c2f785230f1a15bc404803701c60dec0508997057a23fc33782990c1605b44db842e88070ae41bd426d92d60cc437380c30cc908de50085ee83df012425641bd8f3a1b9c16240a3837a26344b586e70ffe200405189911152207419888f30ed6263c06182c504da26643fc87e7132a291c4018dc5079a0bd447d83e7046e22042f784610ade0dfc0f78997072a0a6438288268147265c4478dc5132606244cc847f0dce25ac40087ff066206f44c688f3052e1dac4c7858904da1f9c4ca8a4710060f3450585ef0afe15bc1bd862105720584051854f13c109b640087ff037a26346e289990ff21f9c4ca88030a92100c236826c8a931b9c4b58331131a23cc3b5898f1b8a264445482c501860bbc04080870d5608dc0f7846107cd100e043899484db02046e2899308fe0624373896b066223cc14b876b131e16240b0858b04da0bbc3fd814f05c20b141b180530f5e152c0db426d9b8a1aac1e68a0b08060aec16f845d056508de0618dc508aa0f9a0f7c9910eb237144c9847f132e23fc337829906ca17e40b6854910ee0f340f785a5109106f64cc88010ffe1fe43f38995148e200c044896b06621b9c48d8dc5132a0f441df8881046e110454c898f07de08ac1f883eb0e8a204422b81a5037a))) (q (ReplayFast.packedGroup 6 0x6ec23680330c96069409f83af041e0e4410842fb932211b40f081b885630aec18e42118712079a107c20f04220df2150c9930326012c15841cb931e21fc150418f83962642065c18f05f6192a064c0cb01920dea257c99303b627140ee44ad931e16e443c876b0bc6171a250c7730e320b0224ec993090e05ac4b2448385d62ada23dc2e10f2618a222bc5630d91104644784108867170c001809c885f266c3f38234882324f4134402f860e00ba1e3c3eb078e0efa207c46d00761692201c33306f10ff604b85b904a10fde2aa83f38ace03ba1e4c80510490f0e0eb87fc8443265c04580891402272411084be877701c412943a581761eda1d1ca5104990e86493838594ce34da1bbc94f06dd0dc63d487b886df1f9c447893486db0a0c2664369932611fc3d1435d83720094286435783121df214dc4f3133108864ca820d0442129c3f38622824b088c11081250c9a263a14ac29b052a08c21a9c3f7178202f44188b9b173227bc5e14329874a26520bcc37102f106060c0899a8647005420841138226264a18fc7e30b9903b619884e2815f03b4057430390722632176caa307910b3e1b489928567080c2ec406d929e01b2058c02101610ac655f8992854b0e144c940e181c22632150c357131d0a1e176837684db0bd45384269933617bc52385c8846f13a44cd42318746263a115c3030e2d08660fe8536813b02746954217803a006416041d78046007c16041cb80761ad20e3c2970ed609320dec98d1322246435e82de836f0a3c42586ce836b15bc49e8a0110dd06960da899083470a1c69a8d370b52340c31940ab88062652054c0ab0151067e1dd899a833709a417241838612170a0c0c7251086292c2f6417d8396266a0bcc2bd06de1b44295406d8e4a26640b5806c82e32654044837b06fe03fc0bb83dc82df36e46f7879e828f266421989e9085d050e180886a82072654044837b01fb265c44787e4814b1b2c2b040a3879e0f1c0f3407989ce093a02bc297051e1e844c7405584ba07840c1403980aa1ffc40080fd00722c940518997131e1fe43f380791b8a264c02a818908da1ffc40080fd05c20b9c4cb888f0072263c17a87e7132a0f345238803007625ac19885df00ae0af415d82b9014a040c2b78915127a2a6453d89810c22053c24a410382061b742f74103879a09fc2a785250e92153c13f803b01d6053c0ac82df07ea01ec09f40a58ffe200401c898f01fa0cc42714079931a2c3c1938657017a0cd45fa8815001619845fd87d7175e264c27a89b1081e109417089951a0625ac198807912d61b743a98a9880f301e4271409d9a5a247c38640998a160fb41e140798a0a2f9c3eb87611b8a06242368d9105ea0f345fd8d41007e155c2a98b9b19621694225829d0d9a06e42c08cb9146e1ae42cd81d719a6247c50a866d09ca19f46f783d718460db42238a191a16349431a8d391a6a252c49388c71b2e1a346d783f30c72345c31940579b8a0bd42368a5c80ab1ffc40080fd05c20b9c4c98997111e00e43fc8dc505ea1f9c4ca83cd0146291c401899100f225ac052803f0aae0c5c4c6879508b21154233846908ae0f0c05f8181119e02240bd837b03461f943618201065226640b584b5097a015441a805700ea027404c40a58ffe200407e8039131e26441ae84e280f31ffc400899101fa0b8403c8039131e0b9c2a240798fce265415c82bb057a00e45928327175e2e642c98997132223fc3ff880106ba03f417082e70cae02f4005833517ea1984051881513263644447898f0ff2371417a8bfb1a82340c5238803131a2c44611896b0bbe299454e842513a6153c1fe85cf014a24546f78159113a235c07580791b8a1b8c4cc407985be0fd403d807911f6345c1608097110214241918cbb03ae334c50a866d1a46139434183d7020634ac2e1836f0006267a081cd391296231c08184d90562050a052c995131a022415c82bb079a2a6435d87e50a3e0df427080ff047e248417181470eba0fd4031804d014a1ed20a1c2cf104d040e2828be71b222fec0818bfb17ce14145cc83f9143232c41b641039a16347c69a89271b2e36bc0818b991962111a081c69113ae0fca07ec997111e00e44c787e7132a0f344008a4710061ffc0ff82ef01fa050c3ff87e710061fe452388010072263c4cb80fd05de07fc4c9888f132a0f346e289bb12d60cc437689910db22a6435d86d508da0a0c3f286cd0a8206ec08182bb057225bc17185270a9e021c1c882390bde00cc4c380eb03720e2438e81e702da120c28583b3004e0f9a0a1c98d12d60cc43768a990506050c1418995131a0f3401d816f057202243f2837a82df26341e6849507ea08dc3f8414393222a9c3c687e506f6138415d82b907ea20e40a381fd047d040e23682f5132a0f34467809b06f60b8c040817102f60c8401982df093210244cc40fd8b96223c4ca83cd131a25ac19886ed01862a6411b82830bde1fc42b7893d06f6138415d82b9028e153c11f40d9931e157417285af086d035e0c48990807300e44cb40b393221d6449785f88073223c059898d10021ffc3fc8dc505ea200c3f38995079a2834198846108b6115422e879d148e00e43fc8dc505ea200c3f38995079a283423080a301b2085c10580d711f603f44cc40d9911e036201cc039040207f40fd88f30fca) (q (ReplayFast.packedGroup 6 0xf543db402980be00a40ea43b18e72030c37786ed040225ac3d985e30976179c2eb88af131e0ec44c688eb0e6e264c1478417023e011408a84ed11020e5c04b87930f6e0f2402f824703a9105e10086e70bc61bb44c9898f051e22bc25d88750f2626640b58627132600844cb86ed0dde1ecc39c896b0bce0ec4476847511d61cdc20b84428c4f149c41a80970791110e4cc816b0bae263437785e707621bb445784bb0f6625ac4c8827f007620f44cb81a5132a03ac0a8893b0f0e199c31382e30fa61e5c221861a8d3b1a742c242c5840a081c37782c48a4326341e885208e7b080414b873c882b10544b08baf0b110d2e033805b06961b0c0ea46218c42264a3a4c97912f6186a3a3ca7f1a3d14264c780df01d2172c3238500829314240a447458f9e14144e0472f924e10cc69a4595931e2c943eb85948e5b29243cc83268e4f29343cc85a0859b1024166878a8e4b266423e81468e3b0a9c4d347198cfe26422d3c5a715610e166c88d03150a289c33e838507ae3494405892712961f2a38bc58914991a5623f86948e2b2fec282871398062a52192c32506310c9e1938961175e2a221ecc65f07b1103637b840c8e1b33a450a470599d2285a33ccce90cf1173e6738a168b27173c2c946fd8b9e334a225c44b0b250d4e1a98bf2817b02f45f946c7817a2fd2005c0bd001516763e1859c8b431f0c2d045998f862fc220ac4150b31195e20a8656864f0c9c2cc44a38946264a2b0c561131911ee4f1847a8647006419145b18b62263a21dc43b133507260e489928a8324ec2a046938d262632159c1ff0565031606286c68a0314044c745538aa6264a26fc1fb09bd0db6061836c8b7f0d5405543d98cc216fc1ec4335866a2ebc1a9441f97f61414331433580160cd45f986611846107a27bc7af09ed031e17b80c68def0c9c32b45b392d6223c1fd44f78ad613da19acbe71846107c37b86fd066a0c9c20a8b2716221dac2d9455597f614142aa4085823a0214074470185760dea37ecbfb0016141433146f780162fd433046e1893e03a236cc35317ce002c5f9866081af00b406b46d18856056c18a46cb830a05940ee43478176030c1a343d38a220f4a363c35914ed0ef61ea82f5077916ae50081b501560b7a1e9c5ab07a51ad6044886e8d230a5c37b4683932607dc33b467f932612240b58631051e0144448467793260a3c3934671857a10d2336c99b0fce253c11b461793220aec23686168cd300f401d85f88ccb263405b849f010a250a329c745145e1d1a1c2cd030c6a0e121d2c3a5131919366da8db7118222c425089910ec2264a325c84514b118f6401899a8c7322642be462f94b228643f5862e815726f405546319326014424485848c53266c40088208363263403e81b08c4b0d644a88994879f017c01487b484b3137414083cf04b1154e0c48023003e006c23f816087e7154c1f9453f84fe14fa29cc0890a71188e39b847f11dd188644883b28c3b1d641b0460b823e00d407445f3911e265a15fc29b129e0afa2ecc88f0af9173608e89aa8b8700ec23683d505ea16922dfc51914c916c63228873086d132604b84c88a6714cc4c945af8dca0a6c11b4183830602722d1c9910aae18b21aec35d1a55167e1e886768b2719b433887eb19a1162620a85928b0f16e443f863c8b0b264c0b5884c8b031f8c485457f976e29222bdc7df0acf0f5433b42d585ae0b4416a89a68ac71f9c3e9456180c200dc3ca407f80fe18722aec29b100627ea0bac8f1093e05d41bc4555980e306a0a9c6f102a512864d984a08a972f9c282858084370834109821a853b2ebc4c9899117360a722a4c6e70bdd15062b78a0106f514de3c285f689af25ac2b7898309ae1f020e3c98f07fe10dc04b81c68a67057c0f084ae8a570aec1bc44a382d6014c25184b511dd147e3c789cf0c1513d627a89928a2725ac4cd450981d6053c2fc44f589120eca09dc13b01b913ce2d4872c89d3125c05544e389ba25120f4c99111fe1a6c4c984af03d217ea26fc1650dc107a60f486c513211356695838b1a5902d6372845313f902364ca8921010e023405a433b88ea23fc36642b186760ac225fc47510820c5a25ec96d11fa1d7c43289390be512c64c7864510e2171a251c0530e6e0eca21fc737076510f6380898e88230aec4df44078822266a1bec25d09610d762c38d2c853b1d8414e432b8536260a161c0530ff507c60f889a48497017c18e421190021bf2056c0d5015a12ba067c3e1019d07be4c981e503dd083e14b828f080e263a105c32b087210fc30f41c9851e05ac3da41bb8d36144a012c025132d009e29e873e804b264c0fd81fd094625b4100888f004a0b7c21d8995079a0ae424b802703fa07ec01282df111e178c4b68201079a125c3fc82690abe24ec055878d1311009e4c8846d03121b3407c80270ade02ac04d820b0a820b8a013c20104d100963fc8999111e25b410085c91276264c2f18995126e24e42b785ed032607ec0fe84a313e211fc0b582a1004a264c2f1876b04921c4c02982c3087900960dd8027004a072429189888393264c01282c3004e014c4ca829b0326264423687a5119a0d743bd81c9049e025c118894d0f06092c48387ab0f9906ee4c9816b08fe26541e6819303f607f425182010d8e12d40ec898d05221b3c3ac82831322) (ReplayFast.packedGroup 6 0x16ae2cb85dc858f1fbc16342619b3209820b7cdbd02dd09866d2868f1b5236fc2d5831104c21242209c9291b22365c34085a10e5e104a095c12b0cb6060a346c68d0ec9207e65884468b43369434745838b06168224ac49503051d9e3308d030e161c34685871b14b21fc40c1467d87ae252c33e465f9a06197a385cd170cc2347c331870c8db726646d285770ecd19f64f289290cf91b2e21584108cfb36f46cb8da902dd18ee6d483111b7e1b2a2eacdbd1a3e0e0c0b7c66502dd15e63858d971b5236fc2d58311092215e46dc863b151e298a1a8ca0706a1171633e8a5907ae1a2c685864f113e17122c0c5d50b01197e6628d1719721b7466686610cbe0f5c685868b14b2193c3f8820d0622060c36d45c58622252c2e2457f8c9e15fa40ec49106211de614d8778882b0a5c558426b951a27946de855b0cfa24a41eb8d970d1a36a413541f183e2105240ccdc50ab51d0e52687430e4d20561c788148acb0ab42b247478e8e24a21a8c35107910e1e1c3838d1349125624a86328e5f36944cc8dbd1b7e36d46db87631b52111439747fd880e265a023c98f0176011a3cec4890f011e6668b865e8ecf1a2c3b347658c9e1d922bfc6cb062107c63cc857e83d707c400181ea881b0c9c3cc840c8ca70a5c32944138c9e104a2e2c9e50b891b6e36d84908f2332c422541eb9a5634b404e8393071607aa32fc6611a3e0f5c32f868b12961d9e32789e50ecb0c442e2cdbd0d9509e641886c7164a09e42e28baf15111c361eb894b0d1627943278dbd0827104c365c55b09210d6e2c68d3706b5109e69a84268c7718ec6dd468d8eca1a32340c7651b5d1996463868c8cc7349469d46619a461a0232fcd231a75195632f86628017002c330464f9bde193a2d5cdef0ca912466f784908117022c2c7414983f605222cec56f127616aa277c0110cc9077625781dc89af0a6c26b43b1801a13ba179c2f30ecd023600983b080ef1e4403b808c82cf059c4c945998d96264a25dc2eb0e190c8e006832288d7174c3fe443186aa1e72166c2cd13310b26164859c84b311ac12c42b38f5e0aca164c4150b3109f625d843084cf1f7c16441e38a9e1df2098c1e304fa0a2c09882668b0f1dac2e58586849f025c127440d881a292240ac83f09b1204602681d8901b083452c4167830a059c43b480b8ff225b40c044bb85362aa40a3435f9a2e0d7a237c923097622942bb41dd90ee077439b846e9013213c55e82e28123024441a47d18fa20d243ca4773841a060a1e1c77307851db602281dc8c831db400445b785d616da2c3c5690c82161a208c3cd082112ae2558ab8900b1ebc4774695808a1a523fec69911a51926361836887cb248c25d83e50c91105e20b89da8fc736d46db8763088a29b2382c0530969173e3b989b30fc507562e781d50e09196e59e865b1675192e65d8ccd0c9512561068a2684c726341ea82b9092908966088263181d084e01180210ae5083610682130b21088e11182250b211fc600c801b0ae51fae14d81728dbb32c43c5440793361b7420347e3935a0b022ecc96b0bb119266da8db712461f1445f86488fb70a5c31047cd857212fa3e5c1d714d91f261fa807a8f87014c39b8620863f25c418f438593222e643b9838484cf099c00347b98f9e1d423d9c62f1a151cb65db872c880f25ac203475397f61d4a125c0670495032e06582de8f53188c31047a3810e0e44051479f88c212d23cec2f109311e2e65c878a83e334ac696818307260e2c0f847538b8a1d4a3c7c5c50f9d1e361c782c08e272fbc389478b8dfa0c6a3c2cc230ea11df629388048ecf11b41e688d48c631b9422984750af9035e4c980d70c610f0e2d089db1962289c1e184468ebf0a3c555461997f6141430c472f8e5e365a3aac50511d11d4e60187518a0a27023a2c193132513863a884e08777008400f801905061d443ac83dd1319027e04f83ba8e87049c1604733831223822cdccbb0b3504be0978ac68da71b4c4cd470d891201441f7884685930b7c24b82c88d0f288441a4195832a264a31cc991031211b436644bb9b6a22fc6db44439336131c410441f93361ffc3ed43c99526075433c43898b961d3c3a140a3932a079c051838906fd0ec605f8832805300a44c885b3132d0e165448a4c80bf097c40c4029932e1b9c36e8be700be172c59386f7017a155432f841f184629942128cb108961bb41b187ff131e207401483b11a821ce42828bfb0dde08044b58dc50a5e0fec2be869f06e226645cd836113262ebc4538d030cfe2a245f787610fa613946628a4d0e8a24944d0870f13b632e42b9809d1bde0e142cd864b1a15017e4cc805f131e1b9c4c683d50e72030c37786ed040225ac4cb888f0a5e15f41fd88ef13260f2442089910e6e05ac14787e712761edc31087d301e2093202fc7390e561ccc061896b0f42017c1e48371132d105e2508a4c879326543d2899111fe265a18dca850e1a07563f58ccc80bf25ac39c86870af900a60148992808f263c1f780468053030c37681d50e7226640b580c300520a3c4c785cb131a00dc4c683d512d618e423a87ff0f26205c02f8065062900a64b586ef0dda14bc39c889911d61cdc31c84750ffe1e4c40b80c312ca00a402f85cb131e19dc033831b14060c520eac97506c6263c4c6811f006e0f543db405f931a))))) (q (q (q (ReplayFast.packedGroup 6 0x149417d80550f3a1114141803300a61d0416f828d11a20cc425d853680bf26640c6825908da120410082ff05ea0f3418d856f0976017c13782df05c600cc32e4321892e233a18dc99b111e2664373818d02d6080423e87d302e60b8c02f832309b60b7c3de8033116d0a1e0ea899b0ff200e46a0857e83d70bd44c9818908da13f40c6816b05fe0f34299811314b60242065cd911336059c37388951326266417f872f131e13f417a8997031211b4447818d04b226342e5816b090208041e6828b019624ec2b18a5b0641032e14b8993050e22545f38b0f0cae2ebc0f88bef017a14644cd81670dce1c545fd8c030a0a266417f872f014629bc2ca8c230ec2186465d86fd0e1a10942c983c9068626344c787d7164a0d1c5cd83f914b2075443784fd031209642e5816b090208046818d0b0cc6107406580550f3a10e412e841903d60ff42d38412819722545f38993161e195c5d781f117de02f428c899b02ce1b9c38a8bfb180614144cc82ff0e5e028c537859518461d8430c8cbb0dfa1c34212859307920d0c4c6898f0fae2c941a38b9b07f229640ea886f1a06342c331841d052e1bbc37684fd06360a1c236820105ea0f3404e841314b60b8c02f80cb0ade16ba065c99b0dce13f41e682f508da26344cc8a5b05c6149c14b818d1326062412c82ff0e5e263c2e5816b09020804065899305160a5c4c685cb133205ac1e683a7075e296c29382e307fa094c1c880710b4e01d43de841b101d0c86293832107fa21fc20a432185c6017c191837509b60c8416f40cb87fa0c8c2d380ca882726344c785cb132e36946a0894b1a2e279468f89291b2e36a40b7887f043628da1a3c6e709fa06344c9818908da0bfc397898f02d6080417a83cd131a1a6c0aa853309ea12bc0898091035a0cb432e431b99761bf41e4898d0fae22544cb8be71b4a266c58787e70ff21ffc01c84c71a063504173831b10de104c2a2882682cf266417f85b7112a265c4cd82f508da264c0c4888f04d224ec6818be7161e195c5d781f117de02f428c81670e2a2fec6018c230a0a27044cc82ff0e5e028c4ed8cbb0dfa0c6c1a18761131a263c3eb8b250b9606341e684fd0976044c3488b9b07f229646858663052e1bd416f804f08fa1e0438684250b26139443784810ade09641a384fd031a200c3ff880110c60cc443543478ba225341a38d4107ae263444a89930712266c2e585ab09fa265c236888f04d224e42b78da513320a5c14586f508de150c04e83471a8217522dbc9910b6e26342e581ba8b6f1cbc4c741539336208431487ff02a512ee2b7862510c50d1e27e899b14b600944b74167932e266c17a8993111e09a449d856f04b2266423e82ff079a253c4118629083e267404c8167132e266c44789970ee626320b3c98f0b6e22b425d834702ce1e8c4484863810207f44314895880e265a3ecc99b0ffe225411b435788da10241ab43c38786207a3dccdb51b6e1d8c46080d88b170dc450d4415932612243c084150b151b6e3d387d88c771ee432f44d58c761b6c26a84268e87364431d42ff85720bfa2d6c7f90fa629cc2d6449982d6126415a8742881b10344c948919322264c2a988878c720b8a1a8ccc506a1212e6858a3910f1021e4c98baf010d1c5e68b84948d9f264c0f288868d2b0a3c4c286ce81472ebc4c9898d131e1f5c42540878ec21c5a03cc99302d60a3c0fd89f103fa1aac15082930a9e125c4ab82b70aa6062412c869505c60da4049808700f2028a2e2cd910b8917464cd85d10bd9220e1d088788fdb28dc531820d0fda277243cc94b089a364431d48778cb6340a340c6e3092d18ee6cb86810b42193c6d2863a8f3718d43cd4773933625ac3b98629083e0cc2336c99b127619b233ec99b0dde19f2279c18d018a1a1c24b89168827340c68b841309e51e6e54d8d9106991cbe4c9828f018a13e408944139b6a36dc3b18a630f360bf4209457f9a2e15fc54d468d884e10ca2e8ca4b0ba10bfe1aa82fe8aff347c1a6c86f0cc60f5c4a589e50d1e1cbc2bf427384261fc41a6827309b609044f081511225164622684338fc22a6c34644138b2210cc52c8d0b0e36347c4a5844d0825171654285c490e736d4531841914e51dde4948777074121c66018bef081a264a1d0c6350741198e430866290df345c330405582a20152435c6bb0225218e4f0837f15660dea24aca8d092a206a112c225138121364c788790dfd160e4ed8649000a160a3bcc9070f0513fe260877909fd212e5878b250b2a1c9a34ac0190d29212600083628e871e5c31342738fe209cc1a6464997ce2fec282874287270f3424b83c083d734ac69684d503d60e4c324458397322c3c4c683850b051d0e3a189da908f25ac37686a10e7d1db60f2876c901b35043cc467d8dda19f2048c09105c51dce3b58a4e8ecf1fc43b945978b961a8c19884d10b2d13ce279880d0ecd2116160861890872f9c3e78764907308040dd45b787de16da2d5c96b03750b1e16386ef0b5519f668b85a9063e198438d8d1f1a8219f2386c0bd001517564a589e51a2e1752385c1ad062d0c8601987bd064113ce0ea86610e1a1c2c279871a906f1bbc18f4595961e16544c6482797360fe23f7ca650dba08944e047658a0a2a5232dcda50b5224a43f08d910d1e1cbc2bf45dd8c96342a2cbc5970421) (q (ReplayFast.packedGroup 6 0x59c00083710a9e054c16f41679336134417085d105de0a6c1c98107074505764cd869b058a02cc68b8957051e05ac2e088390a5e11ac170800106e20b7c658815280f326445cd86390ec2154c0c686e90b121f3c112809d092e0ad44478d1706a2281c33d8891024e024c1e98cbb0c96075438d80791042208c6a0803880f313cc1d1820105360cac1b7807882a7340c0ae8d911a161a1c4f28d1f042628ac2bc403993361f9c01c8d03109505065878b990b122fec5f38582821b255c0b5846d0dd206b415c8316820b0a3c42783cf0cee2a8c03382b90f2902ce4cd86e7104218a43ff86f1096e1c2447940a58066264c4cc847f05ea265c4cd898d10fe05ac14782a1018a255c05280331332264c4cb82a1018a255c0b5898d0b9611fc4cd875902a6170403689990b961704147816b10fe06ec34d883909ee1bbc56184c705c218ac3c986270fd62092052c9910c72063431086e9092e0414087888f072623ec3b98025093101b6147884f0d9e1a0c36a81951546168c37787028067264c17a83cd006626344c785cb1322266c2e0899710fe266444781bb0d3623fc27b86ef00be2b0c35f84c709a214bc3b780010f26205c34f86f30d92241c03780a508c211640c88193154602cc24d88ab00da17a2052c98f10fe0da438280a480df266c25e806f157103e64cd87e70ff2340c056cd41110502964c88759131e172c34d88ff0146036433986c506c9028e4c885590149024666283c280df217401fc9a7098a25da019c055131e21fc4c685cb0fae2ebc2ca8b25112a2f9c4c98b0f0cae07c45f780bd0a32266423f8cc505ea1c344cb8da5133609643b08843084a1e440378b9b0c720a741a88a07184621f465d864b199a0754437850502d602445fd881f1a1a198c01986ef100216d410885d1053600fc14b84a50d2900fe65886cb0efa00946a080ca806726344c787d7112a2c94587806f053a01544c9876117362ebc4cb8c2310fa32ec32b8be7017a07c428c8bef0b2a210c6628a071332369412c86390e1a10943c88351199a0244086899b112a01544c9806f0c722c3c32b8be7017a2ebc0f8851917de16543b088430e1a10943c8898d131e1f5c592829d06a22e6c4cb8c2310fa32ec6628a071332369412c8ccd0b96024401287f902d60624236887f08fe0bd41e687ab0a0600cc3d587f911ba0cc43c98817098619444df831700a60d2428685270356069c120403380661bb4423820f1016180c056403388da263c17a83cd0066000415c80a301d900ce4c6877f133622544cb888f131e264c2e580250ff226640c6816b0c720964236887f05ea0f3401f82030f26205c4df83170066125c16f80f9119e218c25d85270332136c26b87c1027a1b0c1fe894d12920a5c187822f0b8d00fe3fc87ab0a0626343bf8997111e06340b58639031211b417a83cd05c203b4173803f0c1e0b7c17d81b900ae12ec2d6410d9a822c3c44a89930ec22c944c6898f0fae308c43e8cbb0cae2f9c05e81f10a322fbc2ca8843198a281c32581d5132e14145fd881f1a1a198c38684250f220d44437894b089a32c42888da51336223c0658d91021a266c3f38039010104360868d0312760dc434b817d0dda172c29783f3146e19f2086c9e50d1e18d41d085791b2e16346d4820d146e05ba065c99b112a265c447894b089a2c3c5f3898d131e1f5c5928c230a0a207c6628da504d20e2449d89371272340c1d088790fc2098401c85d1129a287c1af40ad8e0a071a051c03f062d02460b58189131e172c23f899b1042208c0e585870d6e1f9c01c8d4100a61c140a08183146e340c124829104e61712037c99308da26344c7899905ea0f34037899a810333146818d0b0cbe0d343f6863480df172c2e0818903761a6c27b84d100be131c3c988170e160da2034cd0b058e340a002c005106a1df404b82ae80bf0a3c0aa898e80ab22544c9899b1b22059c373899905fe1cbc02a8991131a1d644c786ed04020bd41e68997111e1a6c47f815500d2017c267825d0fa615bc03780eb015a17ac08685f908be116401f83250e4901be4c986e3047a0204089405f931a265c4c98d9102ce08044cd86e70dda266417f872f131e01544c8802d05ea11f40b5869b02aa017c034888f00de06440c980910ade028a037c98d132e264c6c881670402266c37386ed13320bfc397898f00aa264401682f508fa05ac3ac869b02aa017c03488ff111e0f3427a804f014615bc488809108161b8c0a480eb0a5200fc132855703d20ac4268883505c601d403782fd06f20b9415e851e8123264c0b582ff079a044c24b80810e020242051c99902d611f41e6899b0bd21f4c3be82cb057605cc30d840b02fe0c82034c99b09ee131a02fc05906820f3c22c88cc80ab0bd444a8997132606244cd888f1b22059c37384fd1332063412c82ff0e5e263c24086ed0dde080423e898d068e07ac14580cb08ba01543f3893b0ac60c7c18d878905f61e7412e832f0066094c16f8069072501564c9899b1b22059c3738999112a265c10081eb01961174145829706861d842828c2317f6263417f872f131e1f5c5878be70cae2ebc0f88bef1806028c53785950c3232ec592834717360fe452c80bd0a321c5437e870d084a164c1e48189111e13f40c685cb02d61bbc1e68da51a06342c143805f0612) (ReplayFast.packedGroup 6 0x19fc4cc4039912a2f9c4c98b0f0cae2ebc0f88bef017a14640198dc50e1a265c4cc899b131a263c59285950fae00e466285b310fe26445cd829d0ec2210c212879106a2281c0278bfb0a0a05ac2a58cbb0c9607544378069007e00cc01c8069131a263c3eb8895164a2c3c4cb899b0b660a7432b8be7017a264c5d781f10a321c345f7859513221d8442184250f220d440278bfb1736152c65d8cc5140e192c0ea886f0a0a223c6e286a10d46131c611881f1a1a198c02a8d0300de1cc43b4876f04d224dc49c8a1f016602b2037c98d133622544cb8033131e00e402a8d03198a1f5c5928b0f0b660a740278bfb132626443b08b9b175e152c3258be70a0a308c40f8d0d1976195c05e81f10a322fbc2ca8843140e075438684250f220d446e28da500de00cc01c8069131a263c2e5887f0436060c44a8997146e1f5c5928b0f133616cc14e804f17f6264c4c8876117362ebc2a58cbb198a195c5f380bd03e214645f785951086281c32581d50a0a308c40f8d0d0cc61c34212879106a221bc6e28da50efe32c468186350e2e113421984271a2e18ca037cd410f3500fe2ec8cb111f223f401f886f112a14144c7887f198a26342e587d7164a2ebc4cb8be71b4a266c58782970d76086c004874118461bbc37681830e9e207c686866301f201bc6a088790f3624a468186371266252450f403f80f2266c2ec88fd11f216cc4c8898f10fe223c3fc8a750f56140c48487c310ba1dec01f40799a82308c40f8d0d0cc6032c07c894b10f21bbc376844d074214bc68188ef1266196c48487c3129218dc3bd8a1e80d326344c787d7112a2c945878997133616cc14e865717ce02f44c98baf03e214643868bef0b2a26443b08843084a1e441a8804f17f62e6c2a58cbb198a281c32581d510de26640b585051b8a000c3f880691322264c0f28003131a263c3eb8895164a2c3c14e8bfb0ec22e6c5d7854b1976331432b8be7017a07c428c8bef0b2a210c503864b03aa26640b585050e1a10943c8835110fe172c4cd8997111e36940c586cd067611cc6c88c23103e343403c886f0cc610743f88003112a14144c98761131e21fc4c685cb0fae2c945d7899717ce3694587829705160a4437f87c50f3235043bf8cb11a0618dc2c6881b09a901e602c829f0916014c3d587b9101901a66588a271a1a308c331863701f201e44cb899b0bb223f447c898d131e21fc2e58dc51b4a0a5c35d80090dfe1d0437786ed0f8a1d3c037835d1b2201a203cc105133622544cb8cb1132616cc4c887611736263c43f898d0b961f5c5928baf111e37145f38da5161e29d43bf87c31a061ee42c6807910361642082cd41129621e42268877074101a66a0826a809f263c2e5899b111e1b9c314876b0b72107c3208a2304d212c41988643126e204c2ec4039932626642448039132226344cd8895132e00cc447898f0ee605ac0828621009e01243eb8b25161e0a743b08b9b17ce2ebc61183d31976195c05e81f10a322fbc2ca88430dfa0d0c2828bfb07f229640ea870d084a164c1e482eb1b8a0f346d2887f065a04344c98999091200e44c8898d133622544cb8033111e263c3b9816b020a1884196804f00921f5c5928b0f053a1d845cd8be7175e308c1e98cbb0cae02f40f8851917de165442186fd068614145fd83f914b2075438684250b260f2417583cd0d421a8c03484c70e6226fc20885ed0572078a086ccb1137e104452b82b91a1a36442a7857f050e189c6a087bf14e902ce4c98761131a263c3eb8b25175e22544cb8be713362c3c0598cb103fe08143768637085e340c0524105961e195c44a8be7017a264c5d781f10a322fbc2ca803913221d84421898d131e1f5c592829d1736308c1e98cbb0dfa1c34212859307920d0c4cd89970066223c3b9850517f60fe452c81d510de0bac2e583cd052e01a4479873d0e821bbc3768283112a14944c9899902d614144c6898f0fae2c944cd8997111e37145f38b0f0bb221fc2978cb108ea23bc52b8a5b13da1f1c686852712de132c331856f07fa03e43e9406993262664244818b054a1a8443788950a0a26344c785cb0fae2c946e2899717ce36944cd8b0f10fe086c37f81830f8a041444a8505131a263c3eb8b2517ce2c3c6d2899b0efe01a46588d030cc6295c31a8a8d089a10cc2138d170c6504166a08cb114ae34343cd80551a0502ce4c98761131a263c3eb8b25175e22544cb8be713362c3c6588637014a340c41b86b0814b0f4c38b844d0e8601e668b835a80ab0dc42cb40399336265c2d98033912a01544c98cc505ea2c3c32b8be7017a265c4cc899b175e07c428c8bef006602945938c2307b229943c8816b051e0a84062895700f200cc4cc82a1018a255c4c9816b08fe0bd41e68997133626340598105007206445518497051e26342308a0d12e61fe42eb8839093100e661188950a0a2f9c02a8993161e195c5d781f117de26344cb80b317f6300c4e080a5164e266c4cc83cd05ea00cc15080c5051e0da423f858500a604340a08cbb017a14645328cc5140e192c0ea895711fe05ac3ac810507b21e441a88d171b4a1a6c16280a3030628dc33d803913361a6c162888f0eb21fe42eb88750f5606843fb85c10d9211ac26882db120e000403786d7054e14a201ccd410e36252c226868b0072057406185d31962))) (q (ReplayFast.packedGroup 6 0x7f4019827f031200941ea803b131e02ec017828f0b9a255c211401f85ea09941ce801f0066266423f827f0312170c236803b0d720c640e0815105c6016c2864265803e00cc13f8189133206342e1826108da0f5401d83570d720c640e0899b07ea0544070805f06d1098613f818904c2054445142618b86221a00fc999132e0064010801f02d609940198261060e11e4029802f0bc605ac3fe8019004209fc00f83dd0ade097c4cd87f912da17cc09e87d3052e0ff443d4265931e0a3c343882284c309943fe803304fe266c4b687f90032008400f83dd0ade0982132c7fd006609fc3d8814f133605ac4cb80190042007c1ee82df12ae099445a8145086909963fc856f05361f02130c5f306ce1f4c0364253859a0b7a0cfc99b111e067a0d2c8ff034909264cb81a50bb108f64b4899a82ef261c0bb8540835f265426d823f035e0dfa117c7f9133504ce1ed813315a2037202ec37f00ba248440341a38f162a140d18a6e845308a436b404b80a6012c3bd85b1134d067e4cd894f033d07960f2899a825714145fd8be70dee02f42aa812a843f087c29389f90a55015628c805483cb253c2a44129933624ec0e586ad0dde1fd432c411b84fe046c05640d581aa04a2095c3270e2504263f0868f021204ac0f2422d804200746c88a630219089e17082ad146104a60948238844b048c1ed80e884471fcc35841a5932209fc23a884103490586019899304fe26640b088930915086e4b586b084230c1c0c9804281c3038441d85ba827702ec2e64035806a04ea071c083023a038a107c0bb07a2038a106c58915122c445618b26840b11d442085a507f61edc18c8991040a06920f3c991134a079c23881b8840b05442dd41f181120a1426e823e83d70e5c08a41e98506194a0f2ca9b0621078e5228343147d06b64408875077904ae24881ad025501ce5928b9915120e14592898f149a1f2c03941d5868a10120e5c52f0d5906ee51f82130446068c20b41ad9b221d5a0d1c2130fe209d2059cd170165059e38d86630b52059a059c0b30cc6347c0d1419b8e42066a0d5c0f9111a1e2c6958d2d123e1e343a941a78b361eca086c9e50cca04320ccccc50bb90436084810d103905fe65887b282cf340c51f405f8d36017a0aec69b0fed056e3b78008820b345c082400f803e003c277408d87be0a04271400d801a02320a9c65703e2264a0a0c9930dee1cb2095cdbf103104366de88188213371432741058cf2198207cc4e50cc1032e3178d0c8167296468640ad85061cfa052c4fb09fd021e431899481030aec1334079911e135a039c727132501be00783b080db00841914069884a1e4202aca6507b21e42027c471134900ce4cd896b006500e64cd8937129217a2019c9971336263401989950fce00e44c8804f131e1ac437686ef0b15013e4c6803913221d644cd89970066265449d87e7111e1a6c47f857d1332264c23f836705420a3c0b5899b0b9217a43e9813d04021bb415f8a7312ae22cc0b988090a4e2a8c424806c807f04241d140399332265c4cd8033132a1f9c01c8993051e05ac49d898d111e1ac449983710fa6080437786ed066213441b1852f0c461884029804512c603bc3be815b02e610ac318822d14061b4201cc033132e266c4ca87e7132626344cc816b1276223c35889330fa625344a486ed0dde0804447898f0b9624ec1b8887f00aa14bc07684d1044e1dec0e386450bfa17fc40983130ef223da019c039112a2f9c4c98b0f0cae2ebc0f88bef017a14644cd89970066223c6e2870d133226342d9899117361d84505858910861f3c212803f198a1e44027828f0bb232c4387808117f614140b580c5010e345c53783511972029461186190c96075443780690b521f9c49d877f0e361f4c09e8d41074601cc12e88790ae61d1a034c99b132e00cc6588cb9198a1c3c32581d510de308c68b888f1b8a36944cc898d1a0601e46858d410cc6347c3fc85d714ea21d424a8909089a01a431980ad1336176447e88f90b6626446e2818306ba0acc3a7806f0e7d02b62138742814b03144c983cd008a079419d85990aa21f7c15c857081032c3c32b889517ce02f44c98baf03e214645f78997133600cc2d98b9b0b1226443b08843007e013c65885d90e1a10943c8888f1b8a3694373882306ee09a46a08d03114213946c88db7184618ea027cb0f0cae22545f380bd13262ebc0f8851917de265c4cd80330b662e6c2c489910ec2210c3868425007e1e4466287cf0072223c6e28da51332062c35086a30886131c5fd850502d60a3c0438a6f06a2281c0278081007222544cb899b006616cc4c889930316266435086a3088605ac147804f161e195c5f380bd175e07c428c8bef173616243b08843007e1c3421287910f9e2fec043850514de0d4468b80c5098e3314505888f1b8a36944c685d710ea1dfc25e87ab10b232c468186fb10ba1e2c4378c230c32192c68586631a3e125422680690c660294093812b14c61a32052c06f101602944cd85ed07121312052c3a3164e024c0528a63041a10cc0c184268103350461186191976192c0ea8cb100f224ec1b8817c80f33644040406f82d6266c10084d100021e4c374862710e6008c219809d084d01a63f6868b0c9e0c44248855b1b7a36444f2404f8eda264a01fc997133600cc2d989910072) (q (ReplayFast.packedGroup 6 0x266a155c62713350296052899a854f1f9c4cd42a192d6266a14fc5d9133500a6014899a853b16cc4cd42998b3a266a149c5f313350a362ae899a80f301e44cd42898a82266a143c36d13350a06356899a844308844cd41b5836a266a02bc0571335040e081899a84fb21a44cd42778732266a13ac7e7133509ce220899a82ab05544cd426184ee266a0acc1591335091e3f3899a846b2b0c4cd40418082266a109ca011335083e40b899a84171f544cd41eb8f42266a004c0091335077e35f899a83bb145c4cd41cd8a36266a0e4c515133506b614c899a832b12cc4cd4181898e266a0bac4c1133505a6262899a82bf13344cd41578ffe266a0a3ca47133504be400899a825b25344cd411f8dde266a08ec88f1335045e376899a822b21fc16c81ac822712a425540f38fb61422077c083013e03a2071c34b132503563e482de816f00cc47a88eb13ee224a056c2bd15210256055803b012702dc370405d81fe0172045c2611321009e4c984f9051e044a012c42902e61e5c29388e504a9003e1008033001e00944cd87f9040225b44cc818102d6208c045828f074611fc019801f0176009c4c8811f008a1a7408a84eb03420e5c2474025804a266a045c99b004a263a013c2010066039c4b6801f132207f44cc816b08fe1fe42e8829b0126009c049899902d611fc14d81fd12da1fe417386990f5a0fdc3dd854f12ae0f8c25981730f2e055c0a282e309920c2428784a7119d009e013820113320a4c01980bb012e007c4c880e703fa07ec355816b08fe1fe44b685d110ea022c4cc8195157a0a844ab827c811713ac39f81a1011626641498097003e264401980e70d2205ac23f87fd0112083c0788095006602244cc812f09ba082a04ac27d1506255c06a874503bd022e4ca842f0876022c37283d50a7a0c0c13e84b301e6055c10585070789009e17181730172255a011c997003e2644073899b0ffa25b44c7828f017621d43fc80270612006c01184cf04ba057c1be877d0c4e025c04a88290f2e18fc3c989990526060427386ef0dda13441ea86f113c60b9c1fb8957094e051c4ca8439025a02240f8861f126203bc02981c8804f265c4c78027132e007c4c880e7133625b44c7828f01761fe434c87bb07aa266423f816b015a25b4147899902d611fc3d682e7132e21d43fc858103d21a1c0b481cf023902b64ca8089015a266c4cc82e7132a03144ab808902d611fc3d6801f13221a64073896d051e22ec1aa8aa3094611ac077803d024502b624f8687126214d4341862c804f009c056847f133102b64cd828f022e26541e8801f13221a6c4cd828f022e07344cd828f022e2654062808910ea1fe405686ef0dda13444f180010d3e1e4c15e80b905be0594343819b053605ca056c0bb133625b4073801f132202b40d080e305c605d20e6c995018a02e44ab899883371f64417856f080505d64b687f90ba20a6c35489990ebe091c0b9411792da1fe407b8999030202e40b581cf023a1a1a013c98f0176266c4b6801f1322047c0228115072e266423f869d11fe009c044899501ee06840f44027931e047c05d804509da02540df899b0ff226644ab847f003e264434e8115072e25b443a80e7004e263c08f80bb008a13b404a81bf0a6a1cfc2688001022e0b7c3098148804f21643d384d1004d05a614d893282470a4c2d283a508ce11a409081230d4e26920b1c2130fe21a1a073c5e301cd03de36d84d081cf265c4c785d70186264c073874b022e01140f540e781ee263c4c9828f001e179c4cd84d100021bb442a88510f261b6c4ca80b90112031416f80e7154605943ec81dd059e0a6c4cc81cd023903de4c78993051e003c2f3899b09a21ff4100885310a21df429387d90ade24ec19b899501ee0b8c3c98735072a20ba08ec95702e5045e0f4898e81ef003c48882890bce1a9426886ed0e721cac4298851003e0c2423d82ab114e1c440cd40e7801e24442b7899507a20a24352885310a2039c1998793105d039e1bc82bd08f5026e268899a801f2664139899b129e0f5417a829b10a6215c06185e3131e17942f385d703d205d411a8995018a026c15c82bb132e149c35286d30abe03dc007854f02c5026e11a899502ea030c1ea85e3131e09cc4cd894f0bae179c2f28293023a0bd414d885310ae039c2f1899b046a26542eb85e70bca0f5442988570186007c4c8869b132e045c352839f0abe026a073c9970d4a1b4c2e4855f0a820de41d6835502d2119c23480f7071a039c1c34169818a179c2f282f510aa215c00f899108ae1cdc2328aa31325058e0b482de81cf187c13d80e681ef07a4171851d02c6153c3a2802b128603dc07883a2846b179c2f2885310ae08d44cb41758bce179442988570112265411a8996823b09cc4cd894f0536214c42b86e50b9215bc4cb893b1402266413a840b132a0f5417a80c3018a175c4ab89430e8a00c4015811d01e203dc1d181630d1205d418e42758bc6263a0f4c11f1115045e4c7869303d2045a139c85710a617942f3893f133509ae0a783f484cf09fc0a888690abe2602132c4350b8611b401d82b9119a153c16f8065029e277a00fc01f1325084610086e713410706074864701bd06fe0608210805f1ae413f8189037e09fc0c485430bc1007e4cb801f040226640b5847f13361fe44b685d10536) (ReplayFast.packedGroup 6 0x1c6c51f841d1a3e2a341164061932a1dfc34b8205053d012e6808d030efe1482012c7ab1322007c4cc8971132605ac019803b023a0f8c1178875004a169423a829f09161a8c34b833108f626543c982bd01121b2c14d819a804b1eac4c8899912e2264c0b58033007609fc08e83e3045e00940208613132a03b42928539040600043c9820f14ba26fc25f84730916038c2a682e313be01e413580ee804b00cc4c8803b04fe047411786bd004a1a8c34b833108f6265400082bd011214944df830300c2053c4ea40258066264401d86bd02b625c400f89930f56047437d827f045e00e414f824908ea23f425f8151029e0c6415e80e1075e0304130829904c61da4194400992e21eac0118991003e264c08e86fb0066003c01d827f045e00e408f811710ea21641f187290c2a1c8c14f82490d7a002423a8151029e1f7c1548a610b4a0c6415e80e108f602ec4c7856b0879008e007811d045e25c401c84b9023e045c3fe82010f5621d442c83e300661a6c14e86c905ea264c39b8907121226640b5802505061d643a689af09520c341688995016614e4025803d0046089c3c9820f105e05d4052829b05160a441fe85470a4e10ac200404b8f5625c40198875045e216408e80390d92241c48480250e9a12a44ca8089001e0a0c1f189930eb212e405982a90e4626640b58737053a0bd43fe8201155a10b401183af08a2140421e81711176025c2b58079153d00963d589710066003c658833509720acc2aa829d1326308c532844b1a2e26640b5801f1732369408e86c91212241c5d782f50d3614145fd87fd17ce047c08b820110ea08bc42c83e30e820a5c025869b12e20a743d58033001e264c3a08297133205ac08e86c90e6e23fc1008875045e21641f1885f05ae26544a3813d0112009401b80310cd2149c07586810e9100964b8822f132604743d5887510b20b5c09e8999001e12e44a3816b0d921cdc14e82f50d3608041f180330046019c2938025016a1692025c04b05ba21743ee82d310b60b441ae8b11167a340c44681530b121c1c4e0878b0e3602440b5822f10ea00f401182270f260292048cd910046107403380a5000a1e4c3df8565198a28dc3ba8a3f1a3e2a344f2816f0eae109c3198a270122186459281230941012e34d8971053a1eac019800f0972264c08e86c91212241c17a822f007208044d381df0045003e4cb87ab12e200cc117811d0b92084c43a885905ae15bc2e8812d05361ac44ca88210072101c07b899902360f8c02589970f5625c4019822f023a1724109856f0ba204b414d88210d62101c4cc811b10ea21641f1869b053a1b2417a89930e6e241c007816b0d76008c11d823f049a06840ef809701660b544168897043a087c4ca404b932226040a7899302d60324303860d0c2a06dc1d180970b1e1cfc4b8801f13261eac37d856f133221d435086a313ee11ec02588a70915012e4c9803b132a0ecc0ed80530352012c21b86d1092e0252064c03b132a1e9437588df04c60ebc06440f792e200cc08d8997045e25c408e84070d6217244ca856f0426082407f8991053a003c4c940df84ce057201ac033006e0b641ea80351326037c01982d90f5625c4093898f10ea08bc42c885f10b600d434d8997050224cc48381df02d1037e059805f00ce265a059c995011200dc3d580b301ba018406f8063009a0ed44cb8281053a1cdc286845911aa2a8a059c07d017e037a01ac03305b2049c4c787fd02b61eac43a8971045e21644c8801f006a216c42f82db0402047c4c98997023a0dc44a8893301ee1a5c01c86fb1332251c0b4856b02d61da40e382a903d500d668189951736085c00e801b00661c7c16c8127164a0c9c13c88310d8e25c44c8801f07aa00dc3f88cc517ce022401a803317ce340c5cd82d9024e2c9419387ab12e2264400f898f02b621d411788590fe2085c00c8cc510ca21743038cb1095a0cd45d78bfb025619d454485050e0e1c3c4cb8d91149a2a1408e8a6f00721bec6d28775134e041451f87690cc6213420e866b021a02cc5138c2313b500d6588803501ba148409988850592108425683b718461e143b28993175e2fec0468055024a0b3c50385051b2229140cc881f020a198c05989991b4a107408685770522127216dc23d132d049e1ea801d0036006405d81270a7602244ca42d980660a0c4b882d904fe26443a08297006e0f544cb806793261eac140829d0e6e0bd44cc816b00b2116418c806700b61ed216cc69b04fe2642133c991050204743168907121200e438e41278efe123a092cb110ffa2f9c59286f7017a1554532850517f61b7409389c1024a21c2093cb110ffa2f9c59286f7017a15545328cc50a0a2fec36e89c10e0e10340938cb10d0a2a1a104c08904ce266a02ec05d06f500be4c88019005d081e10382090892266a071c34f01c504ce099898c844f278c11342cf8ffa19220f4c1e9131905de1098177133500d601a898c859b158c4cd42c792fa266a0cfc513033d08f611e89fe83c7078c0cc42c58fc600ca15fc9950576066a056c8cd015a0c7215acbaf0ffa1b62159cbaf0ffa2f9c1a940f781ee266a108c21113350926124899a804b00944cd42af92d6266a07ec0fd13350ab64a7899a841b08344cd421b8436266a111c2231335056e0ad899a80bf017c4cd4005800a)))) (q (q (ReplayFast.packedGroup 6 0xf8401d8cb11a062ebc1b0851900aa2994387804f05f20bdc0338997132a0f842b782890532021c18586cc80cf07945fd87070fde27043ba8105002a2a245938b25018a02ec14782df01d2053c0b280fb087e02da027ccb1002633143fe8be70066265c14e8b9b106202f41b0851914ca1c3c02a8baf0ec200444ca804b1a8209fc1f08089009a06bc01a82af023a019401d8d0300ce013c5928a890f1e1d443f78775020a00542b781b513c201dc1fa8acb0b3e096c09f80e9032e070c03d40159b220f5c4cb811d198a340c0f286190332198c4a58da5021a04243b1890f074100460198997132a0134157811d07c20054000801105720bc414c84bf0afa1a8c198812f02f901360198997023a26541f082010a26013415c828904d101364ca803307c2012c0fd81fd0fbe019c4cb829d00ca00d4044803b0a9e0fd42bd8acb00c201bc0cb81c30e760134171899301420e441bf84dd03cd0186019827f0076030407440138066265401d87fd01120f8413f807101d2030446f8065010a0bac0098079055e265c08e807f053201841f483ed012a096c120814f05be000415c8317097e06a4444808c80c300cc03c82af132a265c08e8013009600ec04483e104fe01c407480c105d601fc14c81e507720244019899500761ff404483e104fe01c407480c1006a019403c801305d60ac44cb811d075606cc0e2829900c22654075814f015a0b7c24982b901620e02030c06113bd0246009803300f226544cb803b01120f8413f807101d20304175807f0532237c0328085006a0abc08e809101d6053c05682df09260cf400082b904be025418b84bf0352001c14b808c812300cc1f0803b0562265c3fe827f0112224c2ed824313be137412d82710fd202540bc8404811b030c0198269023e026c19888ed04660984302843c80ff0f8401d82b10ffa09fc048849680e32654019803b0ffa019402583e105d60ac40098079006a2b4c39d8071014a2654032807905d601c401983e100760ac400980350ffa265c08e827f011203041d580cd053201fc4ca80eb029e02b4131809280ff176c04684dd00fd029604a83ed011a0f040a7835505be08ac4c9409587c200ec15887fd04fe14e403d89ed119a149c0f887bc812723c41c0408d806609fc03089de80e3012c01983e100760ac43fe827f011a01c406080cd00fe0fb44ad8091092d01c63fe808d00660f8401d82b10e762b4c025827f090601c4466853900f5024635a814f06d61fa44ef407f87c200ec158873b15a61ff413f8071119a26fc03d826309b61ad2038c7bd09b609ba009c03300f22654032804b002a004c3fe827f132a02241f0803b05d60d6405f82b100fe06bc56580e900e2065c1f6849305c6233409b807b88e228f203cc1fd040200cc03d814f0a2601e416f822b1325021604483e105d602ec15886e080f7144c4ca8033132e04743fe807b0ade260203dc20104d101e6019899501120f8415c83550156040c0a382c680cb00d40a8803304fe264c0f08905053a265a030c993091a07140f74035806a264a027c7fd04fe02241f0803b0176182c042853b0a4e0544104827d0472051c3f2404b907a002201ac033132e27dc01a8151034a0a7a01ac999006606140c38513132a125c4fb83e10076018401a82bb119e05ec208831505f227f201ac033007609fc0c28187009601842898997132a27dc04483e100f215bc26d84dd04d2080401a809302d6125c13f808907c200ec16f83f503a603a403d809705c604e40328137009a013c01d82f90c4603ca027c59f159623340e1804e80f305ac0c281870ffa265c4ca849704fe02241f0803b0156260401282df07ea06744f0854d03a603a41228065009a233417c87a880cf265415d80e5082100d64cb899513ee005401a829e80c3265c08e404b932a20f4004404182d6071a01ac18500660f842a887df0f990096274854e804702ec1ea82830eb214f41818531093d007e4c8827f02a2078448289f70491003e4c8827f029e2312004c997001e12e42828bfb0ffa2f9c08f82010f5621d44b8822f10b20f8c019811d19620cd401189911736007c13f803b106202f44c98baf06c226646d2855502d61d843838a950896012c00489710f56008c4c8801f023a1bec007822f0072047c08b887510b2056c030800f09721eac4b88875045e216410087fd022e047c0118009004a0ed41758991132600cc01d827f07c60224292852101d20104309803501ea03b414780c5093e1e4c15f81dd0fbd00d63d58971006621d4117885910ca21743098615006a265c34d822f12e21eac14e801f01bd00d64b88cb1198a2ebc592814113261ff45f387ab10ea08bc42c80330c0e12b45fd8707056614642828a950e1e0ad4034898f0082340c42e886502b600d44c88b9b003e1d8454489971b22293408e803914de068c37d8da50eea269c082877b0ad228dc5f38cc5184618640cc8663083a0434430871680c3265442f869702261da40af404b931e2c9c05d867f051e049c2e68a890096345c6628a4d0e1e29bc0d1877501f20184019899104fe00ec05d85cd12e2007c4c98a0b0f5626640b5811d045e0bc41d482190fbe15443748299029e24640b085af016a02dc18586970e6e233c4ca817106e61d22030c06104fe00ec2e68d910112149429d809d02c6) (q (ReplayFast.packedGroup 6 0x2241e880111a06077c3ad806f0d662ebc483890919622e6403b8141041a0ae436e8d17005a06ac2b0835d1296107404a407b84ca2642029c033013e013428280bb164a1bdc05e800b14d212e42aa8c2314ca01a46c88997022e047c061815f131e265404483d10022340c4cc8da5031a26445cc8077046a077c3ad806f0dba264c5d78b110e6e241c48480250322345c016835d07ae21fc4a5807b1962014c042809480f700cc04f8d9113ca12e45fd899713221c8c3a687590eb61cac1ff8b1106ba0f94039816f13b602643ab405d80661ff411a899501120f545348a990a460a0c0188013092e017203bc04d17320c9c611801480c71b944ab82e702f901363fe8be680933314007c00f132500b668b80a50e36108469580471a59009e0c0807a801f00240198997009a003c4c8802d132a02241e8848506021a6c47f8aa1004e01243f4803706820ae418c807708aa114c00686d701d614344c881f700c61d742fd407780660024230800d1545011e40a8032804f00cc026800f13221214023802d132e2a840488117023e32c42898d03132a009c61187fd17ce21fc03787c700ee00cc026800f13221214023802d1542024408b811f133205ac03787bf10fe12e41008a1b02ae028402f82aa80ef2c445d7802b8066027c6d28991173220c405e8b25064e146453284b9002a01dc5fd83d90896364468b8505151206ac05283d712962794039809513b634ac696891f0b360e3c14a883f14c6173c26c816f088e00ac3ab40a18066055c026800f132200b44ca808907a2121418082cb057e296c2298194812b00cc04f8da51b222794347899909722fec4cb8b25173201cc4ed80a11a3e24a42bc87570c6605bc32680948133028451c40918066047434d85130ffa265404483d104d22a642b7828309c2004c0b883bb01fe125c14682e302ca029c0b9408582d61a6c28984b510ce143414b815500c6021406e404d801e26442898997023a0fea007c00f009a265a007c033001e2654016808b0066003c4ca899701222544115892d1332063404c829b023a08da04cc99902d601b4129404d806600e404c83d505d6013204cc0990d460a7a04cc11d0a26003c4ca895104d2026c3c38206801f00cc1e889970456003c2a782b903f6125c14482010a260474134400f80661ff4044853f001e124c01c803300121ff413f853904b20f44180822b09260cf419f80b113a226940a784970131003e019803b045609fc0078997053a00cc01d82eb116d003e059818905e609b400786390c2e125c06a40b380661ff4044853f00662664244899700720f44175804d00760a7c0c582a505620b8a058c131006502b62a7800103e902a610585df0885029625c8d170e36198c6958d2d123e02841c78844814332c40d34027804e02844cc8997053a1c62013c99500220024019814306aa0d6401389988143035c4cc4047931e011c050899901ae2652050c0090066263c4cc804702860d543974047802200e4023899680a300cc1ea80bb1322290413f840f007605442e682e2808f263c4cc82a712a2144c358811d059a084417580331332011c17182cb131e0fbc4c98051091205ac2158338813f00246a04095858a111a049c38302dd024625c82ad12a20a4c12385f0808300cc0208991031211b401d81b90972002415685d1012200cc4c7876b0b9607243028a22812300cc31e803b07aa09fc05d813b04ea20ac1e086b9132a141c1e582bb0112136c10a408d8a2603f2043c03313260d8c2fa81ad0cde1b040b688b902310216141874080ff151c2d2407b800205140a5809b032a174203bccb10f1500a66628c2300ee2ebc544401d829a1b8a00dc033003a006c4c782030d3215ac0f5843d026a1d72004c0330012039c014407982fe1b74331407797ce06ec0f140718002031416f406f8396266a033c6671335019668b81670ece1c6a015c0cb005501863518804809f26dc2fb40298052265a026c033007611d40d28a3b063100a60148010807300e44c88997053900a600480290479012e3d783f680830044289811d12a2079201cc0390096263a01cc999009a15bc4cb815b10fe0044496851306ce012c019808307aa047410d803906e20b341008117023e00a404d852f066215ac47686fb1326010447e809f0f06237a026c033010600444cb825f125a09dc10d404b806600ec13f83d50275010e2d48a7c806b26440a88a548057347c3bb40259a06345c07c401597f61d52008c011132d004e0fd80248023004414e89908023265c4c98011006a00cc4ca808907c20d641aa8013040218f4019827f0076144c0cf828d133227c40fd854f02d61f7c1fa830300c2031c015898f00a621fc2e581c104622a041274013932a004401a863d00661ff413f808907c200ec00980bb018e0894074829d033e125c09081b5031e137c29c828f00f616bc0548999090e03c42c240139962004c66289950ffa00d4008863d053a2e6c592819f02561c3c0198335089609fc2828bfb009635046c882af1a2e0d541ac876100ca2f9c6818361175e36945448707149a29bc0d180f907ae308c30c8015033215bc0da8663092e1f7c1fa894b008608b41ee40119326308c3b080110ffa2f9c0098033132e0a745cd8831017a26540258d41006a01341578505023a3314032827f0112) (ReplayFast.packedGroup 6 0x13401980050022308c0058015175e050459381531622172c5928361132a02e44cb8a9b000207ec056807103a2004a000c04d0ffa00240198011002e142c28380051846002c00a800700762e642968bc1178607cc0fc81d7006e2ebc0a08b2501720bd40a98b1101a6036c1478001132a0f4429c89a507d615b40b28687070e075200bc04d001200cc00280111846002c00a8baf02822c9405c828f132a2c9c000849b077a043c31f85bc800f01340048033000a0044611800b002a2ebc0a08b25051e2c9c000899501120f4417a800703f6059400e804d0ffa00cc00381fb00220bd40028c23001600545d78141164a00044ca808907a2142c010804d006600442858507000e05940fd8017000a308c0058015175e050459280b905ea0a3c4ca80c501120f4413f827b173214b410b81d703f21a1c15d83870b4a0de42278228804304ec07482250a6214e429d812100fd007647383bd07e2043c080810b0b7a03a412b8477050a268a003c04d001200cc00280111846002c00a8baf02822c9405c82f5132a0314593800101120f4424b849b05da15b41e3850b0572001c080895309b62aba009c04d013600140088c23001600545d78141164e054c588861d0b962c941478361039a1cfc0c089990ba205ac23f869d053600fa005c997003a01342828049013e00cc2898d910026263c592899900422ebc00588ff0d3621fc0028bfb0caa0044611802314ca01a468186dd004a0f5c08e847f19621dd4032894b005600f401d80310122047c08b80ed0a5e055c37980291622172c02f875909a60da438280a301b100a6282804d131e21fc68b8d0300522652015c0330092027c282804d1a06308c002802314ca1b74658877500ca252c2898d910026263c59289990042002c34d887f17f61954034802507ae345c000899501120f445568a99005600cc08b811f000200444ca84350f4a0af41038a1a805700ac019800f0a261a6c008899507a202240008aad1532047c08b852f0402008443f816b000a017c27b8a1b0e0a06041038793057a1f44155402b962200a200ec01103260072014c095005615a40c1400b8a0a01340078033013e01240028bfb0caa308c0118a6500d2340c36e802507ae369468b8991173609fc3b08a890016293430c894b0332279468f85a10af218cc01a809d12521d5c0b78cb10fd90086019801108fe05ac0df801d00b20a5c000899501120f4431c869b046a1b7c408886c803b00cc0048001002226540c8846308c220ca009c04d0a0a012404f80331332004c0148201002202e4147800517f61954611802314ca01a468186dd004a0f5c289816b1b4a32c43ba80651296008400e802c8043027c4f28d17000a340c0b1809d0d0e28fc0108d1f14c6024a016c009006600444ca80c512ae0bd40028001106615b4040879f020e20d2014c0330012004405c82f5051e00044ca80450ff61e7c4194013806626640088995018a02e44ab828f023a144c23f816b000a02241e882690ade001c0098aa305be00740148033132a02241e888bb051a05ca014c0590d0d009e17a805080470acc2aa400b9a061b7468b871b006a0272002c001132a00440028513132e008c00589968047264417a87a50082264a005c513023a107c31483310972002c00487fd0066004400084b9132a0ab4289811d133a0f9c22d8461000e23fc1e885ef02ee0efc1988089018a008c1398087132602bc0f480b90f6e149c2a783370cd1002e4c7876b01520bbc02e400589720ab40464001806600444cc8451018202fc4ca899302d6000434d8004800326440c686e9092e144c0198001132e00444cc847f000a26541e886a10d46009c0c0809b05121dc2003c033132a02242df4005933200cc4ca800501120d5405584dd09b60f4415c8011060a02ec4c7800b132611fc4cb829701821be44c8802d000e08040484007813e0124007804d0ffa00cc4ca800506aa00441828451056e002c14b80bb131e0ae404480ab09b6137401685271a2e0f4437c89910ed6308c5928baf028200545cc8bfb1a0632c43ba80291a3e1bdc05e855514ca1b74032894b10fe10c43cb88cf132605ac41a804704aa025c03a8b1109e205d417180d1019a033c1c581ed000e151a023c0330a0a013404f80bb131e21fc3cb8d17132605ac6118b250dee02f45d7814100aa340c3b5855514ca005436e80251b220f5c5fd8297132a20d404b80751b4a05d41608a6313ca011c40f868b0a2618cc2bc402d806600444c9847f02d626541e883cf01c61e52002c0330176263c0058993132e1dac14b80c3018202fc00883f50a9e2a8c1778165005a2c444cc8451031a11fc37182c306d2264402c80eb011e23fc1b28711029221fc36280d90aae0604002402d93320124019809f009a141468180bb131e002c3b58c23164a2ebc0a080150dee02f42aa8a6517f600441fa818d00e6276c522807912960a5c4c98165017e2a8c23f8059132203042a7801d0a26015436e80251b220f5c4cb8d17013a024465880948017144c3fe80330176263c534811f022e014c1fa80010182265400880bf0d56030c0af828701120f44076803d0c22037403d8033013e013428280c302be014c1fa800114d2045c05d898f023e03b43088b11164a1bdc05e800b097215546118a6500d236444cb8287132a))) (q (q (ReplayFast.packedGroup 4 0x2a1403b80430a26086c4a5817d001e2ebc04a4013800a000449689990006002c28980628023022c150806d06e2018a005c99706e20002003c9970002000c372866c800700cc4cc847f02d60f5417a8003057a001c01b839b04961e5422c805b03b1001e4cb8001000a001c4c8899902d6144c08e82cd1166000c3c380110002265c289811d13221a6c47f8019001603ac2ba8111140a265c00080050d360474289892d04d205f4395804a802311fc0b9869b11fe26dc29382e30c1219bc00881d1125a09a409e821100ae263c35780ec802300044cb85130136088a001c0050002265c00389910a2604744cc82cd13521e5c0b588b30d36056444e80eb0cde04a446d80670022265c00080050066000c00389910a2604744cc82cd13521e5c0ac866f0252236c03388ff054611fc0b5869b03ca24b413484a7044205f400780590746118404b811502e9004600589b6801f00cc1ea8297051e015c395801a801700cc00080050ffa020c12f892d04d204f41008a5300ad001e4cc846d0002265c0028513023a0b344d4879708fe05ac0b988b3132e00040028033001e0624338811d0a2624b41b8826902fa08043d7800701d6270c0ac88c9005e009c507898e800f00cc3fe8005132e19c413f811d034a1ccc4e8804e800b265c4a880019326) (ReplayFast.packedGroup 3 0x460198841132d002600485130021000628989971266000200dc0130d72005a006c00d002d00660b58998800b00242898004802f264400ac003053a265a009c00300710016000800505990046002817c801f265c1b88000801b00ec019400b925a0002004c11d132d001e1ea80328007264c001845d0066001400089971332001c001892d0b5e004402480330012265c000809f000a01342828c23000e008c5328cb10e1e000c4cc840905ea102c2b3892d0b5e16a468b845102d62fec32a80690dca364400982e900fa07f4006806d00d6073c68083a304a2263c592800b111a0a5c12e86f107ae08d42b98b110362)) (q (ReplayFast.packedGroup 2 0x180401940138026080443f8005038d004e2898a988017004c171400980160022008c01913250006005800f0002002417380030d461cdc00e899308ea00440038017002a24640194017802e00840a581450329008600a81bc802f298400b40038006144c0308996803f00540018033003d0076001829f132d) (ReplayFast.packedGroup 1 0x264c0008011000e003400f800f001207fc0e880030d461ebc2e98737003a11d400580050da1002e00d800b0cee263c519856b0026184401940138026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008090000800400000000000000400100840200004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008090000800400000000000000400100840200004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008090000800400000000000000400100840200004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 77, 86, 91, 100, 114, 174, 187, 204, 207, 215, 230, 235] 0x840008090000800400000000000000400100840200004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
