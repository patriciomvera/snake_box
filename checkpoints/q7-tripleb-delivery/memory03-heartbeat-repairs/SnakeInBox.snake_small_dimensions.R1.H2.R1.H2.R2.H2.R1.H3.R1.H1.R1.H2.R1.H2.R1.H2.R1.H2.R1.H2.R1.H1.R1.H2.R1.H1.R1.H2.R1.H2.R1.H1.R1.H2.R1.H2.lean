import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x12a8a4)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0xb5563234)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x11ee36270)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2744a893) (leaf 0x152874))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x106e06262)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd4da2246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13ae6e280)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5602c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfbdf025c)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11f88e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x13e2744d81b) (leaf 0x2bf))) (.fork (.fork (leaf 0x102151) (leaf 0x111e1c268)) (leaf 0x1ea3646a855))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe0dba24c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x145e84286)) (leaf 0x1f63dc79873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14622c41803) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf3de0258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x11d80a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x126645274)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x185703604))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdbdb035e)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1428d4)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x12620c09803)) (.fork (leaf 0x11018f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1308b0)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xcd593242)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134e624c2)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11762726c)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xe65c5250)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14c69128a)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 29 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1021f43d875) (leaf 0x149862))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12b8a6)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xb956b236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x122e3e272)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15a29416825)) (.fork (leaf 0x16e2644b893) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c416)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd85a9248)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x13d673282)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x79072)) (.fork (leaf 0x19a2b44680d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfedf625e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x120890)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x132e5e27c)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec568ab)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xb215422815) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xe35bf37c)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x148e8a288)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2023fc60881)) (.fork (leaf 0x1922a444809) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10210418821) (leaf 0xf85e925a)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x11e88c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12a64d276)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c440871)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1348b8)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12689c)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x142e7e284)) (leaf 0x3dc3f8780ef1d43385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xba1340e80d)) (.fork (leaf 0x16228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e00260)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xd159b244)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x137e684ce)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xb155b2b4)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x102159) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x129822)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x14f69728c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 41 7 (by decide))⟩,(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xee5d5254)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x11b806)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1398c2)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x153876))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd65a5348)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13be70280)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x6604c)) (.fork (leaf 0x19a2b44888d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfcdf23e2)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xc758730c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x13065927a)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be36c4f89b)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11361f26a)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x144858)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x18628c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10613f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xc05792f0)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x128649276)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722644b889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14426)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdcdb2362)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x141e7c284)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1322240c809)) (.fork (leaf 0x16224447889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe260)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x136e664ca)) (leaf 0x1da39471865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d239c728e3)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x118e2a26c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xe75c7250)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14d69328a)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 12 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2022043c841) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf1ddc256)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbc5712e0)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x10aa13) (leaf 0x124e42274)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x10ae0e41a)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x12581a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13ee76282)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x640a813024043084)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14e86c))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xffdf825e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xcb58f240)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x133e604be)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x17e2ec5b8b3)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x115623444)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xe45c1380)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x7)) (.fork (leaf 0x15623c45883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12e8ac)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xc3d802fe)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c651278)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3345688d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x2b7))) (.fork (.fork (leaf 0xe214427811) (leaf 0x110e1a268)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xdfdb824c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x144e82286)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x105603262)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xd2d9e33a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1408d0)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xb355f2bc)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x138840)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14785e)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(prev h 0 7 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xf61cc3583b) (leaf 0x148860))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xed5d3254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xb6565234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11fe38270)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16a2744c895) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x132834)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd5da4246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13b66f280)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5a034)) (.fork (leaf 0x19a2b44688b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfc5f13e0)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xc6d8623e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba36c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13583a)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x12781e)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x146685286)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x110a1f)) (.fork (leaf 0x14624c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xbf57723a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13b846)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1942a845)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10d613424)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdc5b1360)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14167b284)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x18620c21803)) (.fork (leaf 0x12223c46889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1025fd260)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xce595242)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13666527e)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x117e2826c)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe6dc6250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14ce9228a)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 4 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf0dda256)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xba56d236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x13a844)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee19c1b827)) (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d418)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd95ab248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13de744e6)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x610a212422843084)) (.fork (leaf 0x10f18d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xff5f725e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xca58d240)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13365f4bc)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x17a2ec5a8b3)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe3dc037e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14968b288)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 7 4 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x5)) (.fork (leaf 0x13623445883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf95eb25a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc357f23c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13c8c8)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f44087d)) (.fork (leaf 0x1b22844c889) (leaf 0x2b3))) (.fork (.fork (leaf 0xc214427811) (leaf 0x110619268)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xdf5b724c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x143856)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xda1341680d)) (.fork (leaf 0x1a22c448889) (leaf 0x151872))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x131832)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd1d9c336)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1386694d0)) (leaf 0x1d239c53867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xb255d2b8)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x11be3026e)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x15069928c)) (leaf 0x10e1f5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x10a13d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xb8569236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x121e3c272)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14227c1081f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b414)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x124898)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141852)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x73066)) (.fork (leaf 0x15a2744680d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x12f8ae)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc8589310)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13165b27a)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d4568a5)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x113e2043e)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x148689288)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15224444809) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xf75e725a)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xc157b2f4)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12964b276)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1422644a889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615428)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xdd5b3364)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x14267d284)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19222424809)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x122894)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1376674cc)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc738e3)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1378be)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe7dc8250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x14685c)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 12 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 38 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x20220430841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12c828)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xbd5732e4)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ae27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10c611266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdb5af24a)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f6774ec)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x107147) (leaf 0x1005f93f0)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x121812)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1346614c0)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1368bc)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1288a0)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14585a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(prev h 22 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x4e01c)) (.fork (leaf 0x19626c45883) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfb5ef25c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xc4d82302)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12d653278)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x17627c4e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11161b268)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe05b924c)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x145683286)) (leaf 0x1ea3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x13a2540e815)) (.fork (leaf 0x16a2644a893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x105e04406)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x123896)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x13a66d280)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xb4561234)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11de34270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x152e9e28e)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 21 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xf61cc3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xecdd2254)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xb5d64234)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x11f637270)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x107607262)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd55a3246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13ae6e4da)) (leaf 0x1ce31c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5702e)) (.fork (leaf 0x15a2444688b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfbdf03de)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xc658523e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x13d8ca)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b62744d893) (leaf 0x63e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x111e1c436)) (leaf 0x1b23544a855))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x145e84506)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 21 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10ea1b)) (.fork (leaf 0x18622c41803) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf45e1258)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x11d88a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xda19426845)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15687c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xdc5b124a)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x140e7a284)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14620c11803)) (.fork (leaf 0x11518f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x101dfc260)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xcdd94242)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13f8ce)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba36c6a8d3)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11762744c)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe65c5388)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14c691520)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf05d9256)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xb9d6c236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x12363f272)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ae2644b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd8daa248)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13de74282)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2102202402803004)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfedf63ea)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc9d8c240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13365f27c)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1722dc5a8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x114e2226a)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe3dc024e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x148e8a512)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 37 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 43 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023e478881)) (.fork (leaf 0x11e23445883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf8dea25a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc2d7e23c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13c848)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e440879)) (.fork (leaf 0x1722844c889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x10fe18268)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x142e7e4fa)) (leaf 0x1161ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1a228448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x103e003fe)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xd1d9c244)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13866927e)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x11b62f26e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1298a2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14fe9828c)) (leaf 0x3e83f07c0f51e43906a074))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 5 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee39c5b877)) (.fork (leaf 0xf61ac2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x10813d) (leaf 0xee5d53a8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xb7d68236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12163b272)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1422741081d)) (.fork (leaf 0x16a2744a815) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10960b264)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x124818)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13be704de)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12f82e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xc7d8830e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x130e5a27a)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f636c5d89b)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xe615429813) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe2dbe24e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1448d8)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13224444809) (leaf 0x14b866))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12d82a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc0d7a2f2)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x128e4a276)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1b22644b889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10e615266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdd5b324a)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x141e7c4f6)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x15222414809)) (.fork (leaf 0x1a224447889) (leaf 0x150870))) (.fork (.fork (leaf 0xd212422809) (leaf 0x102dfe3fa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x122814)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13766727e)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc728e3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe75c738c)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x14d693524)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 12 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x20220438841) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xf25dd256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xbcd722e2)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x133836)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12589a)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13f677282)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x101147) (leaf 0xffdf83ee)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xcbd9031e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13466127c)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13683c)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x128820)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x87)) (.fork (leaf 0x19623c45883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfadee25c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xc4581300)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12ce52278)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x13e2744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110e1a432)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xdfdb836e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x144e82502)) (leaf 0x1ea3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xba1540e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x105e04262)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x123816)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x139e6c280)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x11a804)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1388c0)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xeadce252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1478de)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xeddd4254)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0xb6d66234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x139842)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1328b4)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13b66f4dc)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x19a2744888d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xca15426845) (leaf 0xfcdf225c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xc758723e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12fe5827a)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17e2ec4f89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1358ba)) (leaf 0x1ea35462855))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12789e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x146685508)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x18624c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xf55e3258)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xbfd782ee)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13b8c6)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xa213c2684b)) (.fork (leaf 0x1422644b889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10de14266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xdcdb224a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x14167b4f4)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12222408809)) (.fork (leaf 0x14224447889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1025fd3f8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xced96242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x136e6627e)) (leaf 0x1d239471865)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63cc6d8d3)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe6dc638a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14ce92522)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 12 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf15db256)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xbbd702de)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x10615f) (leaf 0x13a8c4)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ae0e264)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd9dac248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13e675282)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2444788b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xff5f73ec)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xcad8e240)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133e6027c)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11562326a)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xe45c124e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14968b514)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(bitC h 46 0 2 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 7 5 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x85)) (.fork (leaf 0x15623445883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x12e82c)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xc357f2fc)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12be50278)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b22e44c889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x110619430)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xdf5b736c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x144681286)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x12e25449883) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1318b2)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd259d338)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x140850)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xb2d5e2ba)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11c63126e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x150e9a28c)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 13 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 42 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x102a03) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12b826)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xb8d6a236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12263d272)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0xda19416825)) (.fork (leaf 0x13e2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c264)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd7da8248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1418d2)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x7506a)) (.fork (leaf 0x19a2744680d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce12423843) (leaf 0xfe5f525e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x120810)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13e84c)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee39c5b8a7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x11462126a)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xe35bf24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x148689510)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19226444809) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xf7de825a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x11e80c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x129e4c276)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x20238440861)) (.fork (leaf 0x1722644a889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x134838)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12681c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x14267d4f8)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1a224446889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd0d9a244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x137e6827e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb0d5a2b2)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11a62d26e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe7dc838e)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x108177) (leaf 0x1468dc)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x12622c41803) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12c8a8)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbdd742e6)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x125e44274)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x20230440841)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x10ce12266)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xdbdb024a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x142854)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11620c05803)) (.fork (leaf 0x10d18f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x130830)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x121892)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x134e6227c)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1ba36c668cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x116e2626c)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe5dc4250)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14be9028a)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 29 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x4f01e)) (.fork (leaf 0x1962ac45883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfb5ef3dc)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x11f80e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12de54278)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2bd))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11161b434)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe05b9370)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x145683504)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16a2744a893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x106605262)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd45a1246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x102169) (leaf 0x13a66d4d8)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb4d62234)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11e635270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12a824)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x15369f28e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 21 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1671e898e9d0739244b94e439c86258a740ce4312c1391672289549c7339144a94e4f928a393c71c89369cff393c4994e7d9076117273dc83b08b539e641d84589cef20dc2294e7590720962739c835029139c641c809c9cdf20e404d4e6d84ee0e2a735c64f0f1a19b2734ce1509061a9423d4e67821e20fa732cb250cba2c9a731cb071c322c22730c9ff0a66280272fc5cf0ba2174c2ea8e110d221a5442e4e5d831e210a72dc8391c76057272cc08d010d395e424828d19e60a5271ac96b12da38be24588449c6327c470b89f29c7f283c5088e3b9086056c29d884c9c6f27fc4488a009c67287470f8a1e9c83132c06a88469ca727744ed89af111626c2726c9c501e6271a72ace5513ae27144e38e471caa392c71e89d71c9a26144ca89a71caa38f472489d71c9a27644de89bf135e26c44d189931ca6260a723c9991112266a726c9c7138a25ec440897c9cab39547268e3d132e392c4c48e4712f2390c4b48e411c6638dc71d8e3f1c6238bc6608cbf11f138be71789069c6338c448a4e3f9c7e247a71dce3b125938de71b893c9c6738cc4a64e419c82256a726ce3d1c9639247218e45135626b44cc899b132a26144c3897b12fa25d44b189551c9a38e471a8935126e24c44928d83124539364a2893f128203fc7264e559c7a392c72489c1138626bc4d88e51134e26544c38e5392e625ac43e896c9ca326c44d78999110e266a727ce4f1242384c4914e4f9c6a2492726c4f1107d38f64c58e1d1319392e7248e4712ed39267248e4b1c7a38e471a89471292250449a8937126224946c089229c9739144ab4e499c862592723ce471c8a39044ac4e479c86259a722c94f1c362542721c95d1c2a257a720ce331c7a252a719ce371c6624ea71bce3b1c6e24aa71dce3f1c76247271fce3f1c8232fc65e88f69c8338bc4824e3f9c62244a71ece331c7224e2719ce371c6624a271bce3b1c6e246a71dce3b1c7a32f465d88f49c7b38bc4814e3b9c62244271cce331c6a249a719ce371c66246271bce371c7232ec65c88f29c7338bc4804e379c62243a71ace33122e38d471b8cb7196a23ba71bce2f11f938d6718890a9c6738cc71a8cb9196e23c271ace2f11fd38ce4868e3190722422717c83511f538b600488b7001538ae00488b5001538a600488b30015389e00488b10015389600488af0015388e004889f00153886002886d000d387e002886b000d38760028869000d386e0028867000d386600088650005385e00088630005385600088610005384e000885f0005384641d883710b1383e41c883510ad383641b883b10a9382e41a883910a5382600588330011381e005883100113816416800a9c0720ac0054e01904e002a6ffc813001537f6408800a9bf7203c0054df98f6a002a6fbc757001537d63aa800a9be71d4c0054df18ea2002a6f7c66b000d37b633480069bd7199c0034de98cca001a6f3c663000d379633080069bc7197c0034de18c82000a6efc63f0005377631e80029bb718ec0014dd98c72000a6ebc6370005375631a80029ba718c40054dd18a9a001a6e7c54b000d37362a480069b97151c0034dc98a8a001a6e3c543000d37162a080069b8714fc0034dc18a7a001a6dfc523000536f629080029b77147c0014db98a3a000a6dbc51b000536d625b80069b6712d40034db18966001a6d7c4b1000d36b625780069b5712b40034da98956001a6d3c4a9000d369625380069b4711e40014da188ee000a6cfc475000d367623980069b3711c40034d9988de001a6cbc46d000d365623580069b2711a40034d9188ce001a6c7c465000d363621f80029b1710f40014d898876000a6c3c4390005361621b80029b0710d40014d818866000a6bfc007086200126bec007085e00126bdc007085a00126bcc007085600126bbc003085200026bac003084e00026b9c003084a00026b8c003084600026b7c003084200026b6c003083e00026b5c009083a002a6b4c0090836002a6b3c0090832002a6b2c4150011358e20880089ac30fdc0044d5f87ea00226aec3f30011356e1f880089ab30eb40044d57875600226aac3a90011354e1d380089aa30c8c0044d4f864200226a6c31f0011352e18e80089a930c6c0044d4784e200126a2c26f0009350e13680049a8309ac0024d3f84d2001269ec267000934ee13280049a73098c0024d3784c2001269ac25f000934ce11b80009a6308d40004d2f84660002696c231001134ae11780089a5308b40044d2784560022692c16b0009348e0b480049a43059c0024d1f82ca001268ec1630009346e0b080049a3304e40004d17826e000268ac0b10009344e05780049a2302b40024d0f81560012686c0a90009342e05380049a1302940024d07810a0002682c0830001340e04080009a0301fc0004cff80fa000267ec07b000133ee03c800099f301d40024cf780e6001267ac071000933ce037800499e301b40024cef80d60012676c069000933ae033800499d301940024ce780c60012672c0310001338e017800099c300b40004cdf8056000266ec0290001336e0028027000d33660028025000d335e0028023000d33560028021000d334e002801f000d3346002801d000d333e00080170005333600080150005332e00080130005332600080110005331e000800f00053316000800d0005) (ReplayFast.packedGroup 6 0x3a244d48e8b1f76392c4c24e899d123f1471a8e829f8b3eec4c14e3592d621144b68e351dd220f2732cb27164a399412b884c9f8721143f185310b5d3f060a9819d032d3efe42181a11f7b014c76d4fbb92f612944be4fb993b6277428c85131c213ede421818f1a3a064a7dac8490d061a242248de31c213ece4228531108a1f8c30d85b49f6316d44224faf987a0dc461f4fad8d4e120423d4fab908a37146e085b09f531b2c4254e6d9cda213a7d3c56910813e962838e109f47212414a8e5706820ce46a28d231c1d3e861c8839b10b53e7e30386050c1620f4420804701d13806274883c9ba70d741af8e0e9beb37d46e98e0110b93e7605f80c31c153e6e15382a910f21d3441f4f998d1e1a647084f97850a213a6d2c83f09fe369427d4f959d620a3a7c9c6cd10953e461ed83d09f1f144442e4f8d987a1e4461f4f8b8e3e232c3904f8987c6092c3b6833a9f0f0e644274f85828a3c2a7c1c285070d3e061c4884e9e4304547088e211d793dfe42582eb07be092c1694f41973e1af45d04da38af615dc42e4cdf8af215fc42e4f3590860a9476d82a1031e34dc68e8e0e9df71adc77d4f69908e15442cf85f299bb338466e8e13006a00ec6788cf3007200dc7b48f3519be214442088491b46213a66fc83f1e6a21447b48037108200e44248035107a33bc66e8cdf1c26210c7a08f611ed6045442386270c1a213c423840708061ccc26487470bee3dfc38d4da3907a3c5c2038403080a211c39984bf0c1a368c3a682a49b47211c421871b0e3a19bc6d18e0d1db6154479085f49eff165c2ca8f7d8cde38327bdc6b51ef5375e4248dd71ef719bc38c4f359e6a33cc6708cdd05493de626186b70e313cae6408c831e563dde3f3884a9e6b3da401c8849006a20f44278f350e9a3cdc01a883d006e210479a88470c1a12f47b4881f1eeb211c31185990bed3cd666f8cdd19de00d441e803710823cd4421883f022a3d8411288470b32183478d4f738c1a17ca7b8c6ff0df2384279bc7331e6d3dbe44981949edb299453d4f6b822620fa7b4cce11ead377e36a884a9baf21246eb8ddf0d013d9e37388c10dc93c763fb8f1c9ecb07c44234f6386ee216a79ccf3910813d8641f821702293d7e4208dc31e7217227aec5290a493d6e1c1884e9eb30e0c4274f578706213a7aac84d0ffe3b4c3c24f5398d6389c6364f51987a30fc3cc879b1c213d3e10f81149e9b045441f4f4b9c22193436a4f49907e21fc0874f4797362ec27a2cc051c4a301a738cc8d1ce13d0e41f8217021d3d0679a8cf319c233741524f3f915a0f326b2c3a504b93c6e42384c9103a17da714ce29192d39c67148c949e6f102c20684bf0d561c72797cf2f10953cd679a8f3719e233746688e71108633746788f351e363c8476d4e7190a2041c2518cc51ce2027c00c8229062e213c4218d650e9a041c2028403108e0c5476d8d6b0c5606540e482269e7b1e2c3c4885c9e4318ac10d88469e373cd40838cc519a2128c73880a10036057c421874d19e233747098edb032a38ec0e48ef51dc6211c78d86b11e413cee25f84e49b8f21042b48dc70acd373e6e788409e6f3cdc4274f099b5e3c2279ccdcd1b92159279bcce107053c267848e109b87370c4204dcb897611ea6e7cdcf1b961592784c8491e1237b433f4f35907e04146788cdd1db53cce1d2815e9e63132440e871c9e5f0b6445282da9e1336bc7844f2d987a0d8461f4f2b99020f8c6414f298df62172714cc911c52324a793c66f0d6a19143214dc39b82370c2b24f258b42167c7064f239da61f3a789c6b31e253c866798cf119a6338466e8cc71086084c40186dd1086065415382571cb53c7e2fa88db0bf53c763fe885c9b6b36d47084f1b8b3a166c7064ef59c76072477a4f198986138a78bc4051e0a211a78ac84703723bfa789c6b11c193c460cc88429b6336c46e48e109ceb39d4787c65d10993c366d98e109e170cf4452833e9e1337ac7084f0782b2066a782c83d0c1a3baa781c7af070d3c060f988469d773aec4254eff83de211a77ec5991002170277dc6b51c193be671483f89def211c10b81f69deb16647714ef383ee211a778c3cb10a13bbe71482eb07f13bb632386809dd720f439984c909c539be2528e6e9dd3024c246884a9dcf0ce41a08d2306ba383a772c84302b23972762c27b1d893b0e0468ec30fca212a6f3c6dd1bce1b8a771c8030b813b860ac834e9dbf196436e4edd83ee226c0f94edb8326210a76cc8150fbe1eb44144ed78fca1fa416a4ed590a21f5c47387d29da71d8c3b28e0c9da3211c20281bf03dd3b3e273883c9d9b0fa41e34ecb8e821d0c42e4ec78dd63b1a764c72b0e4a217275dcebb0da23b1e3778e109d8b09e47054ec3811e16ba760c3e907d6171a75fc48d091220f40778ebd8232046c7074ebb90961b346f586d09d730b1c1618e0a9d6f0b2c1648e0a9d6b0c3c1898eb38d361c72758c2ad055e383a757ccb31985398e7318b129d5b398c5884eab9cc62c3a754ce6316193a9e7318b0a9c6738cc5144ea59c66289a751ce3314493a867198a229d3f38cc5104e3f9c7e286a74ece3f14313a6e71f8a169d3338fc50a4e979c7e284a718ce3113f93a5671889fa9d2738c44fc4e919c6227da747ce3113e93a3672a89ec9d1738f44ca4e899c7a264a743ce3d1321)) (q (ReplayFast.packedGroup 6 0x3f246014e399e8a303a740ce811f923002740cf45181938d671a8fc917f938d67a28c089d233a4471a8e65166138d67e68b3e9d233f2c5a64e999d323a447328b2e9d233f3459e4e999f962d2a74dce9b1d3239945964e999f9a2cea74dcfcb16913a8e7518e9b1cca2caa74dcfcd16713a8e7e58b469cc7398c7518ffb15ed3a8e7e78b049d5b3ab47518ffb15e93a8e7e78b029d573aac7518ffb15e53a8e7e78b009d533aa47518ffb15e13a8e7e78afe9d433a847518e93140e3a6a750ca2b14613eee7dd8ea11d323a445024fbb945628ba742ce851f7638d47408e391cfe3f4287bc535108943d62269017107943ce5f78bed21e62fb41838beea1e71cbc42550f18e9a0c4c41f4f21894220fc25284991e4143be70b815502753f9e3f187e90fca3f9c1a050ed9c2e050409d50eb9c2a02d404c80869f5b38547d650e990a20f6c1e74f5d9c2e3d727c2c35f1f093c9e70c8f269cd7388473550e79fba213a734c4d90b1a39a2872c83f19ea33ac08a50e38e32232439050e1908a16dc45e85b49a8b34f46a2833c9e933d247b54f1f9e3e211a86fce1d016543761e68850a1b70f1c42850d9879e214286bc34f109943562d98844a1a716c442250d18b6e2112711ce230c65433e2b78840a19b0b5442550cb9c32190a864ce270f6d431e3c2884ca18b388433650c38f0e2132860ce2b082542fe075883ca17b138c41e50bb89c220f285cc4e5107942de2fb8846a16b17cc42350b39c3a12e2858c6d3109542be367884aa15b386411c50ab8da2212a854c6891091429e3438848a14b385c09d50a385a6212a850c2d71095427e16c884aa13b0b744254e259c4a0c9284dc2db1095426670f854ea12f3854043509581ca20f2849c0ef10794246073883ca11f03a441e508d81da20f2845c28d109142267098032a10f0654421508585162122841ce2104e542061aa884ca0ff0d4c426507d86a2213283dc191108541e60c38840a0ef060442050759c3601da839c183108141c60c28840a0df0e24427506d870e213a835c385109d41a670b8524a0cf0a54424506585262122831c38b109d41862b58840a0bf1594420505d8ada210282dc567108141663408848a0af38ac41450558d0a2122829c7d310a138b6716882ea0a31f3c428504f8bf2211a826c5af1089412e3ec8850a0931f5442850478fa22142822c10d107d410e085883ea0830f24428503f83ea211a76ecedd108d40f6280883ea077385423d503989f620fa81bc4fd107d40d62fd8846a06317d442350338be2211a7eace2d082d391e1b1836710b5405e0258049109211444204e939d26405c4f289e713ba276c7298e47202e279472989db13ba279c284883f138e272c4da8fd5133239044cd4e47907a048441f89c5139626d47ea8e439332135c4cd5017a02e390c4e389c51c8e390c4e29033202e40c47ea89b7133a3a147dd8e351d0238e47e88e7f125e21cc49850339c86271480b883d136226d48188fd49c8f26bc4da8e471fa940c64cc80bd133540be5e48f7117953da6423860d1ed140b642284890fca14cc2d7502b82fe2102814c27f0506382a813c0d1019a382a812c83d0c0e122476750238afa3b1a810c84302aa397280fc71711be1c727f9c84f07120e1c41088ab1fe53c1e67c8ced1e0d4076088883ea037213c1c488ab070d3f467e889429c87390c4e74f2b9e56321a80ccf2b1909405e72189d09c6b38d44b74fbb9f7625fa80ac845090e4042809c6831091404642285d30b65403e5bb82b116f1403655785d71561402e42285d10a5a16da6e0c8450ba216dc6e085c8a013211442e8fdf0baa16ca803cbc90de22f2a802ce4d0e8e13e40865003813240063a2883e9fff1ccc7bd87190ce238327fecf9705021c627fdcaed1c9a2baa7fccabd155e22745584ff7907a039c44180e49feb134c2f84ff39f2e1c5a7f8c15906a53fbe14a8fed90e20a427f5cd171cb93fa612382d49fcf091c4254fe5832e210a7f1ce4d0c46210c41f805f1cb93f860ab88429fbf1f7c3ee885c9fbb0e2445483829fb73b2438e4fd98dda1ba442e4ecd9d9a21427ebc24707b60ce2727c4a11dc53a3622286809c9b3934746822510853a36315883e9c9b211c10e862f107d394642381fd1ec938f60e081bf1c15392e25084fa9c930b9c378884a9cab0e5419c4e899c261102745c35b1e1538c629b85d10b8938fe35286a11c1938ce5bb82bd16f138de38d88e30e2d3f4e7e98e371c6638fc74a8a0d1c623a2c7448e551c92392c71e89ed13b627bc4cc8e511c9a266c4cc89dd13b625ac4b680d709be20f2726c973130e39344cd899913ba276c4bd897d01e213b441f4e4d932a260c4c989a9137a39344e94e899d12268c7468e5313713a2e7468e531d1626f44ea8e5513dd38de5158a349fa729245238fd3146e38dc51c4fd39d2a282474e8ea51c8b28ac5194e959d2a391472189d51fa63a2c4df4e4593d6390c4e789c5138e27a44ee888d13b5390e7e989bb137239447eace87133d3f4e7438e8913493a1e7438fd31faa390c7228fd11c9d3f5671a89709fa73eec4c04fd190862504030893e9f9f2be47118afa9f9b2ccc7108b349f972d047cb8b429f932fec3a38bf89f8f31647c38c5a9e573cac64183dd19013cae79588509d07328c7158ca49f8b32ac7168cac9d17) (ReplayFast.packedGroup 6 0x30c2915ca87151d48a608d883ea44f085c7804dc58b8e37142e05225908a14b430a8fb0a44745a46cc5221812e437a90fd21f072e210290fc84908921ebc8f0521d908e07f47805209908a1744904521b97422ea290cc84d185a3cb489e8c35188a47b290bcb1504962c5a90ac23f1c15484e75e908ca2e32fb48b88beea4232c548b48b16a3d30d6c8f44da98dce36a436e520f8ca21dba906c1ff03f6216a901c5cf2405482e45c90a6a36717448d95209908a08040fe8fb10a5a2102903c9dd13b604bc0988e0ea40b20fc10b9042a407175442e520197822f528ffc089212d47f65ea8be4a3f7213c1408f56a3f3211c10b8efea3ef095485651f59d8e1b8a78ac2151e29365e82d8d9720b947ce61191f1986a31128f7ce491c1d47b68878fc91c5244447528e711d2547ae7238e0ea3d30d6442d50379b2a367481b51e78ba638428edd1db109947965478aa2a3c715f482f51e1a026237482a51df890640ea786c83f09421b8c6f38f0d207947762e985c6a3b70d6483f51d98ba612642e34e01907a21242239013237e367445d8e00a3af11fc81d51d58892404c6cf8fa6a3a717442e44f4b8ca2366682c8d9921513aee4258ebb1d8e121c7a551d1888e141c70051cf909e0e5c7c051cd872e0e328e5c84b0ca21fbc7c951c99092112c3d49058a38f127481d51c5907a1ce4225883d0912185c85e51c38fe20f8c42551c19096121c8b351bf9b3a366485c4dada09a36b47d851bd8386071472e51bb8182031470551b98c0a46b42fe51b79b36417a8dac849073e011c84551b38a6e17228c7c3db231d41e64209077111e41e28d8c1350266216a8d7d03311a242da8d6c5530aa23832744c4451d1146ae0ab90a4a353212c24187ef22cd3d762a88f5ca2cf212c3289166a34f14bc86951a58eb61d7470651a38c92432a8d0c4950ba6467e2e588cf0b8d46761f183db2091466e6788cf5211946660da90eea32f1e343c78e10a32b024c8c9ce2f107946467268213216d3dbe4218f6f1db5463e1f19046a31b2004426518b828a41c28c4c1bd0376382a8c3c6210bfe42da8c2c1fd040e42da8c1c155214946060ce81a11c1d45fe42482470746422a8bec3db07a145ee10981fd03f145e61aa884ca2ef21040229175834241ca8b9c03f211145c6185873b109545be3af87611c1945b62c38844a2d745ac3978307109545ae39a8848a2d309243298848a2cf212c3948f929cdb0e5473651658d1e0ac44244ed98e6238ac30c8ed8a2c720f4849887b211d45861ca827720d9457e60e8c32a2bb30746174e3598262fc471a515b979a2f7a8acd107177d455e5d28bbea2ab2e945dc515396fa2e4a7e5cfcb16cd45465a98b669f9b2d4c5b64fcf9f9e3f3287ecab51595440e55a8ad0a20b43ec54f4ea795162a7a751ca8b15493a3e7478a7aa1f343e452b4ea9947a295a7fdd0f914a1442651e8a50a21b442c8868bcea217441c8858bbaa20f441c8848ba6a20f39948838b949ccb39947fd8b7e9ccb3f2c7328b689f973f2c7548ea31d4e2c727e5cfcb16a93aa68808ea9220a2b8a880d10122062b32880d0ff22022ada87fd0fb21fe2a8287dd0fb21fa2a3287dce8f21f629f2747ce971d1e299a8a7ccd319aa386c41f8ebd00aa3dac14d80769d2f43e474b8a529cb338546658eb71cb143e674f90f9147d3c0e781884e9b971acc23f8e150b2612746e54ef5894a393477a514d8c3238ac39b87ad0fda20a28a5c74f08c545264128460a28f208c3fa51458632028a795c3a502953a0e207837e9f8f103c1784e87881e0b0274ace951d0d3eee74a89cb1f763f1c4f14e9f9d2a3a7c74189cc9ea73d4c79551139ea6444a887d10f2225450e61d8c4aa28330e4625513f9876312289ecc39189144ee60c8c28a2733064613513797d238e289acbc717b544ce5e28bdaa2632f1c5ec512f978a2f62896cb9b176544ae5ce8bb0a2532dcc5c4512796ea2e2a892ce9116bd398e56b8e62a2472b647315121955a2b0288fcaab158144765568ac2a2372a0c54b4fd39fa629ca88ccfd314e13a1e4e58e9e9d2b3a5474389a09d2b26744db4eaf99363aba749cc991d5d3a7664d8c9e9d4b326464f5117a22e296a722d11714b13f4e88b8fd314b93a867508a40a22f445c7228ea51d3a3a4c74a8a0aa22f3a8452251159d42290a757cc9d1d5d38a66478e289e5731fc795511398fa3caa80ccc7b2031444663c90189ea7315c7a9510f98aa3d4a7e8cc531fa13f266288fd09cff313c73f4e3997ee38e2740cbf51d013d165f98f451f922ffa7a2cf45181544365db910b974644265c8910796f63fee5b28e659f962d42748cb231d213a665908e989d372c7c74d4fcd96363a8a7e5cea71f963f3458c8e6516513f367e68b369f973f2c5a24e6395d2398a756cae71d593aae5728eaa9f9f2b847544ea7a20a3a9c7e78adf1ff62bba7e7cfcf15f9441656491039566440654e90ff951243f653c90fb94c63a3e5278e97a1f228ea74fc9e11f7543e67e390f91d3e3a5c50189df1d1d43e65158a2c9f8f2724741c99d13653a164988e849f8b24bc7424eaf9d5e3f147418ca89f8b3f146584eaf9d5e3f1c7418ca69f8f3f146574f539ea631a47e38c609ea73d4c6394fd19fa2319c7e38c5e9fa33d4c6384e7f9cfe31947e38c5c9cff3d4c6374e399c72))) (q (q (ReplayFast.packedGroup 6 0xdf43cd8f709f7b211c8d78e4d108606ac7de4eeb9a3e383a7cdc2a705523e6c43c901f2117134c41f52cf85a24654202884710420ecc1e192eb259e41b42018405108e208470b908b25d60b3c168919507f60ffc1d98f97108a3bac41e92ef25ba137426984db09b220fc08d92f125e63f0c19c83411a2e05046ac8cf119ce421a977ce17232a211c9758eeb107a0b449778845108e2104020917525d2068442152cfa59e211c97582d125f22112967c84121ea3f0c19c8341027e4b3a782c83d08963c1297cc14106721f8c97c88030d561f6a97cd0a50eb221340ab8842a5eb1d6497bc7ff0fb548a626484d3245220f26accd5f107a20fc08d8ccb22c6356469392f71aae4bd297bc85b1a9e4bd2693cd271fc94bd602a90749ab3357c6758d591a52216c1048d49041a3d247b591451cdd4bce42282d11082050419c87e322de200c3ed52f1907a181430588410082423a977d195108e43d48d78fc31c9a0ce47f58d1725db33ac7f25175908242dc4218e4d034241cc68b8fe49dd7211442384c90e66181c7bd8f790e3242d470687bd108636142a9904d1dd621040a380e322e94bae2c78844a11710141d983c3211609dc42452e98c0a182c83b52e79a72351c1a0875921013e7e78d8e4d1db5422e42482cf05a246544238fa320ce395c8458d431c1e4b8c41e804701c2036c42088451f3e4b962c78fc2a5c7211c971858f10894b8e42392e1108218347e152e1827a42940a688429a17399c6859042a5bf1ae4774909ea5bb136c77d52db817a135c41f52d98ffe3c4c3ed4deda15236646f68e10a38f133c8e352d79d7a0d9c96852d5a122343c8474fa58a0a3e92969c2471dad4b4608e811f10b54b3e6a38e0ea0d71eac3d4906b04ee2122966c85107b60f22965c40d080a411a791c85110023c8a964ce951d3e49f44e252c7a2d643c41798720a58b34a46938edaa587210c0a9819d210d47ae42690d7210234748f552c1a09e232c81a5137a2de468a934c84b0fca49a2924cc6324913a867428a4d1086210451c92331d422954534521998c648628f6cc6323d9496e92d91369c6b304492d8e349cff318c73f4f45a4b63d1288ace8522293f3e9088fce9d37484474d4e99a4223a62892d211224939167428e44a57f3a1475050f9a42e3a1487c51179d0a445a883d21724223a148838bb89f97485c74292111f9544167429217220943fe742921721fd442e90b92111d0a442a732d2171d0a48447328b929ff7485c7428ffaa2033a1490b91009d1f3a1490b8e8e9d2f3a1490b8e969d3f3a1490b8e9e9d2b3a1490b8e94a1f73a1490b90fb1549446e88c911aa2b33a14908921722b1443e631910e9ea7318c7a9511398c6444a7e8cc631fa13f266318fc8a277304489d5139982244e2740d25b1d0138e692d8beb1c714af66088c14a577304460b52b9a2d2092c42552b7907a046c0209092a56b133c35b8716a567383c6e9824506754ac68158cf120e14abe846886f217d42ae85788dd21554ab60ab8e5ca34f1cb48d34ee99dd22112955c8510b32200c82852a990064a9e24c86e0a54b277428489daa547211c2cc88471eea188c46885f0a543211c109903ea53f185c82d529da42e3a145268e8ea537211c0fe8ef2a53319c494bc7290e314a56427839f20d94a4e02383a303114a461098ef2a51f2d8c5c28b87251b403c8b8cb6b169e2d5a879ca5f246615e4420523997022e0c8078b4f22a13f166318c37248e450c8898fc9251738a48888e7125153f4e2e188d30b81394e31185971ca54a262c48844a1eb181442251199d0a446487a8a4b1cc24a247e950f59c8a3f4a730d233146d3a164ff8a011d0a39844224e85828e210290bd2171d0a43d47e252179082485c7429239107a113c7e2521790923f140268e84a423484490b884aa4b72fbc5f6925b21e645c4424525ba4b620f2945cca11d5d4a267509116a50f133c24d903aa43b211c05c821724394a167cc82a4a5071e843cf8e10a5030c04184885aa31706748c5527f8c8a1954865527d93ba04844ed527b8192031c38c5279899e13447064de59bda379436f522390921ca4911527780b649c26f1cdeb1bc61b9a93ac803101a4362939cded1bca1b9a938c03d211149be8b582ff0e3d49b6293905aa4d740f46c89038a3a320f4283844723a222ec85c51dd892a47728e8d1d1107949a64259169234f12247c94e2f9c5e12247975263a4c622ec8d3526799ba014484452659092429c854844f1f0e40aa8d3c8450ba2469a931c8450ba214bc7d85261847e497a6f4d0131bd241626e4d04d1b92435292fc253215949766f68de50dc1496e92d873f060e212292dc73d1095474e6a382ed1c1d3eae4228fab23a549662eb90d2a4af085c41f5255900246ca905d20b2151494e1598e0ea4a30e3c42d524f908e084c77f524d9006492e25086dca49330dc8a191ed248f31146238f2d185630c277cc5d71df149166188c40a487297c0d78a60a48338ec2e4523f949a442291ec15320fd3be61ef8ef8a477211430a85cf21c13eee5d48bbd17a1434e42290d3119a4352729c49b0b813a5674a8e531f7548e67e290171d0948de5ab8b6aa46b297c2ba8a6099df42fc6779090a467297c0d28a60a0f321047079181008241e2918c8410a5a15d482e522f8dde125c371522d983e) (ReplayFast.packedGroup 6 0x4c9668b8847215e1d6498a53238c0e21127dec8471f7a0504422848326322102990c60b10894c7e38c83971f05464e3968729107a40ac4244ee99dd2464a8b4c84b214a1a8c4239317231a210a7c9d1a909063e4c1cb9169067140ae420839f20554c7642393172637463442153198c0a46b485a53178b1e1f943ed52f3a5e6210a857cd2320fd3fbe793884b076e0f0c7f790af0cde458442453158b3220043ed50af8c9635c46ba916f0d46432c8578d170cb20cbc83f50afa14a19647f0884ca6073f84852502b808e40aa7f7d30f25e2100c793884b0d461014423882107660f0c38c916b0e5a1ca441e8849072a3fbc42483951a2e395419f8d3f1a3e383c0218f949fdf09dc7f78fa326060cb48525303867e04fc9814dd58d46375498987190d8a3ef2981d3031f2b212413b8f94a5e33c9c4258405108e136c26c92f11da620848578844a627191c8b48e5510914c3e3379015a2c22122857ce17108e163c3f292d8a62301547b552f1880a211c793882107f60ffc1d983b707862134978931102ae210a988d07f06524292978c84709b6136442586a325e245bc3f0859910061f6a978c84d108e132441e92f11dd24c440ab8842a623211c269884d107e41fc6af8dd306b2210c97e8fc303564c42978c84d108e212c7de833f0672374c8b48e1b1a8e211c269883f099220f442586a3214a053c2cc8ebd108a1f9497890af202a372498753119a9a216a987c7011c214bc626e84c910961a8c3f292f122d63e4a7dec1430282210442286050b1e49fe3f2904c9acb014c70751959c3638427f7cd3f1a863fba6acc849048e3e8a6aac659219534767188e10a61b1f8c3ed52cf908e18149844f279e4e4b3c2018405108e20841fd83ff07660edc1e183c126193bae30288449f37132426e922926154c36986906d108a1aac4208ced1f2e211c2c786051f36345c423858f0d5621047cb88431dd6211c42086050b1e1aac6768f971c2e132426e84d309b6136441e883f1c1a4bf468e8e0f1d7a35547e1930b1ab20b344249305226e0d02775d1af0e2e39343a292131cb93e6e8528f9b10063bac8ca883f1c363f5c19c8849059a4c04849811b1aca137426d84d91f8642346738e171c1a210c76d8f6f02ae39348ec884d23663b4c93f4d65a602046c66a88470b1e1aac6678ccb235e1c5c4218e4d1fc243c402a81551db6401467c8e6f0546359405053078ebe468a76bc6591dad49fe93f8e109acb359473a521380be20fa68ecd3f1a72351c973834121ae1f8c96c52fd9086421c43b8fe499db4bac09f90a4a61b41b47cb930d108a1aac4238141214a46547eb884921264c0442386050b1e42948ca92eb06723bac1668ced235e3dd472692fca61b211c98684c909ba134c41e883f108a050485291951a3a0ce419f886f059a34fc68f9212a61b1aac7cb871904ee45ac42487290e66433441e8d3f0282211c422858f214a465468e930d067e21bc68f91751c1d3e6e42384d31ee933b626e9229255d424e26487330e31349e02f8f34a5f7212418291b4a34719bc8d1530b907a010c182908c9daf196c86b4d1d9a2e3472986cd17108e2114302860b1a3b4ac48388d1d1dd53c9e9678403080a211c41083fb07fe0ecc1db83c307820e0479390a5072e385c42386ab027e4c3426484dd09a6136c26c883d107e383476b8e17214a04fc42288472616136426d8e0d09a620fc97d88471a86383c67c8cf31a4e424a76bc8450b1e0e54199832925f6212483f93051a86353c33787ff1da64b647078ebd05d63b5c67686e1258e3e6a986c847214a1aac09f8841261a4c2c1ca8849203e4c1c3a28d431f7a20fa986d0a5261a350c7078cf919da421a986c841108e4c1c4248fc71fca3fac6758e0f05ca0b7c7d04f9b894a3daa97dc6ab072a0ccc194884920fe19bc3ff8ed30fb63b5c96382a525f63e6a7decfbd1c1d4c2e2c788449aab33c467390869a9f353c6aa885a9f8f211c7268599235d3c9e42283971082211c9758eeb1a2e46541ca838f10923c9c19d92ff0d56333c70b8fc7203e3a0c7c55309908e1f3477d855321694c1e355901f21e21d141528f9b107e4bee02a92faa60b196432d9080a607010c7075301908e18142c7883d1e0a1324399847f216a3dec8d652ffa2d61ca48664e8389b613647be4f27a5720b3435588470b1e385c4218157109a3c9c4218e4d0c4620fc0298edb19f23f0c80f90f105493c9e8d784db09b2402e7068ed30cb219bc8654fc3899213748cd4eeb9a2e383c69f8d47232a0cea975c14d1085424e26484dd2452424a8c6c157231946563f188470b1e1aac40187db0eb221340ab8842a5fb3efc41f52cfa59e0e5c967838108061014423882107660edc1e192fd108e210487a82d1232a4bac422838f1dd63f0c68b853306524134868907f0f7a1eec3dc900b1c363dc470d88470ba6384432b8f270dc216e424f8e829f8721047e1833b25fe402c42052ff8d56386c7b88803214a333c70b88471f8e407c26d84d91c1a1b9c32c8fe110993bae7e18eeb108a04fc2998e0f209a34e46a187bd1f353bae852833b1a8e3baa97ec39510914bee69c8e0ea5cb4b9442252f98cae1b82979c05325df087c72e4e83a35a413a7e3cd5f19aa334c70d90f10e8a20fc02a82a1054a0d1473a82b5109a096c7e38e8305de)) (q (ReplayFast.packedGroup 6 0x132499b90b9089641b41cb88409cdf1d64737884ca673136c26c8e0ca67b46ac4214e6f9fc242928a2c84b048a4cea75fced322de21346e9833e9a4f429426d84d91da63f8442652f38f961f247f78403080a0ecc1e183c1108a211c979884710423e546938ee9108e1364241901f235e212c99d909f108609148b590a50e3205347cb932f1c1d349e769884d2356210a979d2f309b2127c81d52f3908e20847ca8ed3109a46ac4214e539086429471d90ef108e1364729901f235e20fc8788e4d25e6129481d8ee923b61c647cb932f1a4d4bce878883f00be33ae821888320894b5e25286dca3b745ac394909e9f2b211c26d9318a63b21243e587c90f76385c4238d17263a137426984db09b238347698de126623e543948f8b21e2211c42281411082181409f884d107e345c665884323b641fc97e8dd306ba4b5c6788ceb03564bcc75f8f6b041208348a28e6e9f2b4cec196907ea63b2124423931d22d61ca484f8ee926614c7638c8f7b1f063ef4199933aa66321140a081431082181482650259a2e211c421932d0992137426984db09b220fc769884d027e05040a191db20fe4bf4422884125ae0d6c6e981ab19e2181442d904d06063ba4846532da2ea1d8c7de884b048e4cb28bac8431a2e211c83f90d71a4634ec707804322ea46bc72692ed1fd545d6423884123020e7c42292e922e94c0e13b839520d94bae202884725d6136c70b84d91c1a0f041db83b31fde3fb496e84c9107a4c0c865866f10920f041d98405108e3fbc4108803263e4c5c42253039dae19647f0884c9d9f1664994c8030fb53fb626d8e1709b23834264883d25724cec3258647262604fc424839504ee3ac47f68fa2a5d74bac41e8e1708064ca477d8fef080a211c41083b307823b3c975883d08064ca47f78405108e20841e183c1260640949988847107a4c8c0a188450b1e4c04816904d1092212c4508e2ea04b05044205303a14a4c0c98d884d214a38ec70b8efb108e431c32c8f251c1a127c8eb88449d9f3b3c39687190e3a385c77d883d0e5a3ff44239323204a4c744235025a66e40944224ecf908e385c77d883d213a42848b58ee90e321c747fe93231d9e4cdc98ed30f1e494cde8788f1b1c9a13bc99b5331865a0ccc4228fe726022122975d3291fde100c202884710420ecc1e092eb26624c747ca933d108a211c2c78e171df604fc0a088410c0a14cc8d78e4d267241344258ee9048a427c707916b267e1c6299ed2eb2652101442388210786385c42390a5260638ec99e884ca67f3e5c67c531d9c2e4ca477d8fef080a211c41083b307860f0499d931d267e0f041d98fef26764ca42018405108e20849a092eb08064ca47f78405108e20841d983c1265a211499c8533108e18142c78e171df642bc38b53419092211c3948f7b1e4a3ef299fc14110814c7698e8844a67b200c96c90c70cb23c9299dc84b213a21ec8505339908e163c29986051c2e3bec98b904d0906383498787190d8a1b6c8655331a5d6385c20193291df63fbc202884710420ecc1e183c121e2407c38b871d10923e5c8b58f95265a46d44209331108a163c3028533215d4cc698e8844a15f4134241930f1c194c7698e90a49f2b101442388211c2e4ca477d92eb076e0f0c7ca9315215d3e562018405108e208470b93291df6407c424871d22d60e541218e0f00863e52857c84d029e42bc0a790a4a5d7100c9948fef080a211c41083b3076e0f0c1e087bf25d61f944224ced9a82383a975ce171df6212c98f8849203e43c4975931f109219bc7bd916b213a4ae48658659109a3f84981832d20fd4bae70692eb10f645ac85087191f2e211442387e3048a4c848d78e4d19f233b470752eba13e3ba424f903aa64321041cb81411e16429468f8e0f008241cc8c08842a6533fbc70b8403080a211c41083b307860f046b693290f7e1ef499093290fca2112990c84b26424c7c41e8d711ada3dcc420839f04ee41b2990c8490ce23ffc38c883d22d6427442287e3263221040a08245072e42947858d1f1c1e0104958932122e94c7e425824726593dce42391ad1ee54ca62028847104221142c786ab1f594cb6425830521394c666b88d6d2632211a973c6230b814c9e0ab88429f5b200c3ed4f2780be0a92978d16b0e313fbe20288471fde163c4224fef9fde4bc42018f2710961a8c70b8405108e20847d693271fde4bc42018f2710961a8c70b8405108e20841d992e7203e4a6439490f11c1a1c647cb932d235e4cbc423932d235e3934951883f1a4e210a973d32725e2100c793884b0d461014423882107660edc1e1884925ce4ca498f916b0e321c747cb90f125d60abc951883f1086014c15252eb9c1e4bac852531fa6520f0c9938849214a4bac7078043072a3e527d6c83d0e5a1c6438e8ffd1f5a212c351883d0e5a211c70b8fff09023c1498f88409f5b21247d690f1108e4cc48d78e4d09e64cda7d6cfad1c1a363485a860710894cde41f933590864cce67c8d26a66321041cf906ca65f39348788cf99086015c1528cf91db54cb642088451f27212c39486a30fca3e4a995c0551e914ca6202884710420edc1d98f27264e212442586a31a7e34e46a38e550fc242043ac88030fb54b9e4208047073e41cc42291691086460469f92e6a64f3fbc9788f271096101442388211f79) (ReplayFast.packedGroup 6 0x134c8ba5251872649427fccabf1ff22a6c5514fd7a07e221477f51758d561d1480f4fed907a185c96e5177a1e21aac80f52978d464a5a96ec83d0e66112c85c52df8e5a1c627b1cc3d187e3ebc7b14d27908207f483b4f0f84ae3c3a6dacdc50b8e36d437052f79da64bda7f4d16b0e661cb44248fe910954cfe99f871ca5db06c40d9885a9c5f051c2998840a5d702d405b8e0a9fdf100c202884710420ecc1db83c307823fbc9758e2f25da349c96f839525ba45dc26e84d31fda20fc8ba8fd7027e05040a1884510824c7c30293311b5a3ec47748dd1232a0d0412382431c1e3af470d80431c2242346f7916b1bbd3f5e1e083c3076e0ecc202884708063fbc9758e2f1a4e4b7c41092dd22ee136426d9175072a0cfc7eb836110962134769931b0fca21128cac36106f221347078799232945d62c78844a2ef211c8bb858f108945de96e839522ee211c4229175265a4c7c99887db1dd21dcc76488471f7a375498790ca9d93212c182909ea2ef395419f8fd704860d841bd884b1c1e21343c987971086211c8bb91af0c3e18947648fdb0e323e5c997531f8fca4c7a96ece17108e4b7498452df8d560f041db83b3080a0ffc1fd884710423fbc7178d2725be36147d687cb20493eb61e083b3080a211c4108fef1c5e349c6c2859910061f6a990cbd5264731145f28c351d024b6695d8c22a5bf0f041d98fef1c5e349c9758405108e20841e188431b0a46ac852884d029a166447493150d46212c99d830504824b7c7078e1b108a465c96c9010a637200c3ed52d98c0a182c8154d279c5e3fbc202884710420ecc1e088491a4e4b6498d8d17108e4c8c09f8fbd0282451442088431c1e46bc72680571cb94c6e424931b25b2349c1e083b30806101442388211fde38bc99192eb07864c8442486ab1f594c869849321108e3bac42390b5235a210c729918d21494c864208397067e0de4990916910894c2670b88470d46212c8a293211dd64c2298ec6090f4e415a7d6d31b080a211c4109323108a1f8c7d6531ba5b2349c1e083b70766100c202884710423fbc717932325d6385c1e187c90f86407c878931b1f2e19c4706931d267a0f041e183b707661014201884710423fbc9758e2f2646349c96c87c90f86407c878931b1f2e385c3388e0d263a4bcc420839706720cfc6a0884526423e4a98ec8471a2e4c743ac884d20fe348c99b90d71c1e095c70d928309261b846d7903aa63b04fc7de914510964c847078cf91c9a46ba98dcd270806101442388210f921eec1e083b31fde4c8c38c872923b63ba4998884b07820ecc7f78e2f25d60f0c3b3914526354cf63ac933d10994b6669383c1076e0ecc2018405108e20847f78e2f26460f0c35a866f1ef61ca48ed884b26763ba495c92d90f761d7c8a2933126374bcc9904d27880a211c26c8e1709b6383433783c1076e0ecc7f78fed25ba4bac96c8763109a0d846938d1720fd349e20288470786349a96cd0cb1dae19647f0884ca647163c4224f259ef61c643388f24a5db385c2018405108e208426492ed0806101442384c91c5e3fbc70b882107660f0c1e0932325b21014423858f10894b66852839525b24c6c85b88431c9a053498e8e6f0d464c248bb902c9cdf39bc6c287daa5db212497685a10f9a3ffa976c84725da212439986ab259d40b6425933b0482383a96cc6130c1a40aa991c1411082101442393231c5e3fbc1d983c125b21efc816931ea5b3101442388211c2e13249918e2f1fde0ecc1db83c125b21014423858f10894b6685a8553265a4b648ba4d858fc24c7a717d2eb1fde100c202884710420ecc1db83c3078238bc2c78844a603228484f4e2f9c5e05044228841260245844244e2f9c5e211c41e84c9214a4bb485b88431c9a053498e88490e661aac96752ed8c0e21128d3c3791c1d4c7672a82470486212c70786a30e5a4c72717c847107a13247178e17234e42949768d8522d61ccc3969303213e212477492e31c1e4c94420839f22ee210a6c2c847107a13248d390a51c2e361441e91a725da211c8528e2f0c0618446fe86ab1c0937f642384c9214a38ec70b9033108643bc8c685c90fb637f477d90f71b1a1c6a6c2d0b5259e3f8477d86a3109a36346c2884b217a42e47748dab213e42848cb92b9114246fc85353258c1a4c6c98487daa5db1f8c42250f7a35621343c48eca9c0b211c7988fe11c0a21343a08f3ca59f211c26487191f2e3cc487890b71086393498e8f3500be3dd441f51a7a34e1f8c42251a7908e20f42648e2f1c2e469c9678847107a132499190b71c9a43dc68b8e1b25da21346d69196a59f383c09e884510824b3c992531d89923cc499fc71921e24cfa981c84b22d61ccc84e824110914bb642192ed2559469e68b933720fe1aac3ff87daa66f0dac3c8884c9c5f1eec3e58e2f266d4bae7f78403080a211c41083b307860f0497587bb0f96469c1e083c3076e0ecc202840307fe0fec42388211fde4bac981931d10924bcc4208397214a21044218fe1029a21343ac833f067235047079181008241ca8d3d3371c5f20f44238141108a4cc44208ee9091238bc980884b214222844245337908e20f426487cb0f921eec73793371caa4ae4123884b234e211299bc8492126407c7cb93370c2618344208397067e0ce495892e119d94cde41e8733108e)))) (q (q (q (ReplayFast.packedGroup 6 0x4bac84651379aea44da8e3c69b0906471a9a6c27d05864982702c6a31c0945868b0884ea627192c98952c1a582211a7e3c2171f8d49de05b9276a4c7498c4225187a30e211a9a5d161109d45ce13d91729fe321341f48ff09cb3331472c5349a3861fca9a3c27f24bd4d1635691c6a60f1ad4983519586f646527ebcfd7108d42ae855884aa687161423e8491207547868f08848a35f46bc42350af8b16149c2a890689cdb39b442750f3a1e62982754d1151d514d0626891751092458442752cba596213a676d04925c3103442752f38b0a4bca825c7ff20954ac640e9092a37f1f9482450f790064122702c81d262d37f6293904ca64b194442452e38ffe2132780c71f1f163c0426680c910794c0e5f28e80a59f0174844502d87420d641a04e6f9bd23842941c52b20d1431e426878d0cae431a99bc7ed20ad3e4e19d83411c5e3e1c82d4d418b0e4ca2979c4831bdd390618782fc9d671cb475952dba5b6390441e4fe78ca2472280ec83f203a21dc7b55193a4b644e27edcf8d1099393e7278fdb10b537566ea900710953e760308842a4f720fc80e88791e994c265e89265a57a2f847a2502b84ee338c7fe532f94be337c5304eeb824a142441f4f43907e017c7a1518b9eee4012811ca5f14c248d48114dd597920bb45e54d4599b2335c4ee89db240e049441e92a5107d49a6311883ea52740c446c90b4a3fb2f048fe8e809d7f4ae486550259e5a3d444264fdb96ee0aec5bc4e539b2a3842727cb79056e2dda8add15b1c693bce6108fc49a671abc38b508fa1263df63388f7c9def211c85b8e4d0c46210c41f805f20893dde02f8842a67b10244108846a2d30484289883ca387470c42250158b0a127c8eb52d5898611fc2c28deea55f4abc41e4dbb9a86383a7d6ca9b201a2a8c55c529f9082112c94f4efb8d563bea964c83d13624b226dfcfc923e74aec8f94efb9df636fc70b8847109e3b4c426884322de0e5c837840d080a406c8368f971f5a36ec0ef81d925aa213c769884d1086211c8b7839720de36ec0ef8fad1df636fc2068405203641b47cb90151b0a43c4422916926794b567e092d51da62134427884322de0e5c83781df1f5a1034202884f072e21147bb87451ded4b56390916b25aa423c7bb8844a11f20f44218e0f230201048478edaa5ab45ac41e92d51a66011c671508f99d2423a699c84b107a4b54048803d255e344c6998f2e9f833f044214ef7a1e24cf27bbc84d22d30d7440191689a6734cc6838e0a9b773b4c426884f1086211c7d68efb1b7636fc1cb906f081a101480d906d1f2e3ddc427884710860e5c837840d203641b47cb8ef703fa075c0b6883d1db6405402f883e9def211c4218ef71de620fc72682131c9d3dde7bb8ed3109a211c7d681fd25363bdc72682131c9e20fa7bbc83d202a20fc10b8fbf1eee36144218847107e085c878933d907e210c02f8edb1a1646027d6c84f072e41b413f8fac9df7383477d8ddd267a1d14926533d9da645bc42188471df6383470c8ddd1bb24cf441f82171ca605c402f8eda9ca745bc769884d109e210c4238397203641b4837840d1df6383470c8ddd1bb24cf47d6883f042e3efc729883d25363f6c878928903fa1014812819d1eee383c685805f107d40964239289108620fc4278ed3109a41bc206840520da4bf40ab8153204a336440188451d7e470c8244ce38e5221227bbced3109a45bc66c835d10063afc7858f7720913f6e41e81fd1f2e210c390916b1fb6374c6718f0b067a212c39488492526090c8c04ce3828205e40b890911db633f46718e0a9ca7213c423839720363bec837840d20da3e5c6c28843108e20fc10b8ed3109a3efc8b78efb1c1a38647d68ddd1bb24cf4729926902e2017c76d4d858e42231438b5269a2de3b4c4268dd3109e0e5c785833d10961cb493488449f5b213c1cb906f081a406c8368f9719ca079c7d6883d202a20fc0658d84a67b213c423884d10860e5c837840d080a406c8368f97267a35144278847109a0e5c8378401081a0ff480d906d1f2e07f46ea8fad23163bac41f8ef710064cba8c5ccd9108e0e5c0fe918b21e23e5c425902b02821d14812502b81220e5c81590711d1621240d1819f10b604b41708301255e389439982b724c93756423839703fa462c206884d20f20d744018dd5108e07f42068405265e4c2493d8f9d0282464a984d309072e3f9a984cef7261137566ea884a9a8b20f480a883f1a8a032c06781e71b09351641f884d1086211c10b90f1072e394c02f8edb20864ab48c0902904a233fc1518ef702da351299ec397108621343908717118a20f496d81fd23163f6c83c835d100637547f3884a9b0b36147055169a0921f948e1884b048a0d02729c843108e20fc10b90f100be342a80ac84f21c61ccc80a4eeb909e438c3949014a04b211c41f8ebd1dee085c7a1901d19c633fc7054fad9f3a079c6c2c14123554c26871883ea65f1034202928920921f944224fe78e5221244228fe70b0e41227edc83d03fa45ac96a804710921ca4425883d01224abc08c924d107d375683c824506ba0d0442285872339488675e92209f7b435c69d907e9d9321142e890d2a65b49ac6e28f0ca6371aa43568e0c9bdf1ab424f903a9ba33f847f14dad859208f413a925ea66303f48b14e47823a047c7238ebca63f) (ReplayFast.packedGroup 6 0x3a9aa19cb7716f249b4349885ca8634064738542f9d4e43f2a16cb8128122ea2a15cb7705662de291cd23928114fee54893fa9f7338847dc5421a5b231dca1053fb95363eb455193faa853307ca13cbbd261150965678eaaa8473db45488aa2a84330d4a0fcc451f9f3f2494550659092419c43a9064a20344047e7541da27a4b648f8d1f123d9506e1bc837b1c1d50662239012a0ef080c83b52838a724a0a8b9c059016e45caa0bc2111ccd50560dd93eea827452422a4fcb9f9639948a99411a01e2d3aa07d15122a550363238d54a1571bbc8554ceb99d620fa886caaf0bae2ac2953c6ef254d3a167268fd6a39712248e5523996c62d645b592389c5b1d2c71652178a6e3842908ce1d1c21500666e94009c6b1e4c3cb885ca6ef21441e983e521b145764268c2b18624572888d1111ce14fb6396869b27e544ae1e983d710b54fce25f8db18e8a1c7a6cecd9d1b614fc69f893f322554f1e9f993c6a4334fcc74892189de74fcc7794e43a7e2390c9f693771c6a484490b8e85221a2f7a924d3f324913f169f98fc4a53b4fb4721929ca8174fcc90c51eda7e647b28a9d3f122a544b69f8912c9e8f4fc47a350f99c8643e2883d3f11c864fb49bb91069f97390c9f68fcaa20b390c9f69104a1ff390c9f690fea2174fc49f68e4326ee442a7fdce431ff5440672193ed22013a3e72193ed1d1d3a5e7218e969d2b390c74a4f6da7da3db287dd3ed1c8643ea88dd3ed223544669f6911915062a628acd3f127da390c9bb91589c534fcc7144e71a7e639c2a04d3f1172d501e9f68a80a80b4fb453f5403a7e22e628e5c739239550060279088a7ff214486c88992081479e2e891e6a7fb05048524e65a7da4fc47218b631cc94a2e9f9911325154fee55d8a871d4d36ee9f68e431ff63db47308e8e99eb213c8148f58a207440c7554ce999d233d476d4cf79a2633dc6dd53f9a52e21229fbc6511bbd421642483a321094fd642886a3237d4fce644880d19154fc65c686af171d3fe65548ff8a1ab39340f190b6a31f0f6c42891c3231e23b48244db1a09a36c486a53ef8282460a9f6ca75251229da9f5c85108060b14966516596ee45945bc53e999ea383a9ebcbd527ad4f9e96c8c34a7cb0c149f24e55848e395287ed0fd1f9d4f960218296a7c708540fe80b9080a07e29f0ce43107e271c93e8e96a7bf1b8447286dea5b7383498d90caa5933e5c7ab4e9f9c863a7c9644e439332266c72192db107d4f7695e8b6e9f53212c39c84891f514f6e1ed92cd113243629ecc6af25994f5e9818dbea54b162c2c68e0c9d3f3a7c74a92a5138d4f564278405239d377e42587291bbd4f4e382902aa7a3383c1228ee6a77b20f408d93bca79f3aac55c8ace9b9340446e4509d82820ce2688d0cd1a224272755d3771d553f3e9bb8fce9d5b4ddc7565123a6ee448a731d3771cc53f2e9bb8fca9ccb4ddc73253cd9006161c82853cb897e1ccc39153c99dd240ec2c98844a78f30ac4268e91186a49248a18c1f23da306c7c68c449bfb21142448dfca78b211c1098efea7870f541ec9368a7830f6486053bf908e101495053bd907a01048b153298d564ca29ddc84f27730e5c83653b7839e072c72e53b582b20d5a9d9c8491f0e0e5c6f493b1889621029d7c83d0e72112c85e53ad90a21f9434f9052a3e70a047ad512b96ae2dc49d59127173244ac5d6912f1782464c5ea913d260647cc8f653ab96e24a3a9d4c83f00be48129d3c851103a1aac82853a5897a181c2fe522b957a3fe4806922aa49f386c6e952a1908e4a84442924ea747297c2be8a60a7431d149cd515d9882310c7c68c1b22b94e7e93c9174a32b30f461f879b23294e765bb8b791c66494a792cf250b3e4ce29cdd2791c1a19c438f50cfa19e22e482e4e2f9c5e21129ccc6010c1e21728dad16b0e5246d29cbce211c214e5686b8d1f21014e4e72a83952723348c1a0538f903a4c529c6c84d02b2435a98fc81d263d4e2e71d90d6a713025c93d5387855221e4153538596ee3e645bc538380be0a829c0c53920d14dfe42182131dc94df628785151ea14dee3fc93798baa17129bbcadd26a22b6a88bd117149a29528cacc3d232a30fa6cdcd9b1c214dd6285850d1c214dce250932ca5e30bfc9785371894249aa69fc72922d6476c69f90cca6df093c8564ee1909a0fa4770536da09e1c4481a536ba5d639629b4c1a3033e216a9b3c6dd11c21b7a9b2c8450fca161c8694dfd908a1f9430b85911bf94d8e71e90a4a6c32f5498192d8a5bf38fc96f535f900a38b278acf15108d37266e48e10a6bb191c71f90caa6b7393410985c6a6b31ac476f513ba00e2f42794c6f31e513a6e42486492391447635587450e2d47ee427840b23f54486890911d155e2ac4553889d153536ae85c8dab21793c7e78f9031267a2142948d291108d4aee79a90b4a4db2ddc5bc900f0d2e2122938d2711082384c8448e0d202e49b292dd25b257538e671c92baa27338e489c4eab9d563a6a722ce4514d9445e88b8a6ea5774aec89d4e91a57630927a2cf45179a2f8a74cce9924223a445b053579d322d7295ece9916b53d167a292bc9d032f9c7405355a5b6130441f5353a5b6135c41f5351a6a2211430e820710794d46420861b10893cd696d84d5107d33e667c8f349e4b236c792522199b248829a7c83d0236)) (q (ReplayFast.packedGroup 6 0x54a269ac21f1dc9540e34d88211092549441f88490e52154434d88450c0a4ae49798f7d29ea488c90590591e4e157c34794aea3bf477c8d784a520094bce26c92f2aa53548c7ab84030d3621244109525107e211420286050b024aec96090b51c9a1364a9488210d362124a92883f00be3e6495c852d0a4e3df4a7a95031a6a2034a935529a7724e0aa93c80929dd54963a284d3203d4e0e6cb9382a48b21346168f2d24894e0e34d88450b0252bc870904f0dd616e42dd93df0dc63c3c87893829f3320f42448f04aa072124394869b21523e2c87892132a064a9c7cc5337902e4cdaa91cf8720d9548668f8d2525f9482e9058848aa3f38ec72e551d8c0a2112a8dc605258154661b28369282d545e91f8e612885545641f805f05760adca0b55138c3e413aa88cc4d1f91543e34b885caa1b054c83f550b82a606a4788550982a6066a6d1cda31f4d541e2e188d90b893e861f383e51f41541626d84d9296547264248f7d239144b68969152aa073c3c15055019dbe3832a7fcf9d00be40e29dac3e9276953f630292a5216953ee3948f7d0e3d53e61cf838ca47f3aa491f94049c97188c72554f79da63552a41c83f1f6e520aa7ac7291efa50ea69ac83f1a6a520aa79cf0f0db934d669a8d3d05554e2641f8119271153bea77884ca9e334d469e82a2a9df054c1af907ea95b16648b794aca9db34d469e9386a8ff51fc61e4e93950a2a3c7498844a9d741244769046a9d342d4463904ea57707b495d54e78c0e539626490b4a9c72ae475654e19d2a3a7c4e394651361521e4049486a173111c85c53e1907a26c49f0507999a641e27d4c8e11f5141e66688cd520f1537e5c29402a9bb43f48068844a9b72114882900d21f9536620286a310a14c969929058a9af38848f354d5a73a38749c254d3a84a53465478faca99f128437154cd90a2161c9d654cb8ebe4ce2a17ca9b285d3abe5b5942c9c5338a475754c9a3863aeaa63cebd1e99531671e945ca9873b4c9c754c1894a33aaa5fc81d0ffe381438c87650ec64ce2a5ece3d15894fc695e93f0a977403488150ab890e42aaa5ccbd11d01517605c945c9c8302ec72054b7a6ae2dbaa2ad455270943ae0de90eaa78308149e0535f90361d249af54b59182172aa59d1a523463832861d197234a430aa58cb6316b2524c5b58b4f201e5102a57c58123ce4382749cea31ab93a967528e92a95b20743f09328a957080c8b154a9a4061fec2e354a79f5a50929bac9dd26ea276aa52cb4f281d51760fe945ca9473a5488454a1970a501aa4fcbb522a952766108c31188e3f247a98ea5293a3a4aa24ce4f16de2e14a01912f289146c64ee91b113b551265b5940728822f04a24542f908a2a14806942ea93b50c473f8f2d1881526e5a79492a9333a448ad8ef2a92f12048475171a2e25102a4acbc317a938b64038e2ca9273f34a04912d96c64542858ce17267151ae618946aa257046408e811b2255377e3948ddf117a42c274cce471ccd3f3e7488c351e5a31148a18fcea6c7333c9b1536b999633349b5535d8cde35dc9ae5123a2463a62731ce631d31449689191249d3b398c8924e299c523a72752ce291d49500ea01912ca923500c5d75407a8062eb2722ce45280d445e88b94069d5b2b54756540594d650127c9d45f1f254ffe9ff8850a88b51144234ff59fea211a9f1c1b927c54f6e9ed8850a42743c43a2921305494ece1ca93b2a3e747cc427548f881a41ba8bbc30f22ed488666b9220a26f35c489b548da6a20822a32d465108d4a1e3529286a5071d7494151cba396212a86acf3521a94ab695688429ebb16543ae85391eb939ee7ce8e7a9ce738bc7394e799f3a39e2a45c041023606840299074a7af2f049eb548986e60dd475e5417907e4b44a0b885aa65720fc08d932aa90f14e4973545393ba276ca2992069c6b38d461f52e789424b9aa42c24d2159520e75e8e66a90343c4821541ba83630f2a3fc793187d51f65629424a8f716042fe54799572440a7c7cc3d187e1e5c61f8f5126fa1e4c7c75477976a2ef29ffc3db1d6e4ffaa3ad20321c151ce29c85830b8951c626184c71c1951be6c38e0ca5f320248f38ec725f147c689e91f0a8db3db4751546b988251a67e49018a8cf479c2e250738efe1dec7e95071a0e221bc8394ea19d425012a04cb832811519625e86232889518e726904ea8174b64a05512b823e44ac7734d5da01a2ae26b1cd631aba216aa30c843149a48cc732541f97aa2dac9818b811c72507c90c4e7193ba04ac4ed543f93ba276ca1f9206a0333d4c73f8e2920323a747388eaea8bf0d04447833aa8bb085c0fc545ba34246cc7085459917e38c2a2bd1c321b1515670f939ca8a738849ba4edd908e3f5c76e80c31c7951462798e68a89f087c8215091a1e24812a0fd4091f7649927c6cc351f8a450c60f8c1b1f1a507a67eccfd21213fd63118ff4a0ef067c83b544d9d2230d273ecf9d1cf94a0e2c19282a87b28e44208843149a48cca1e544b9c3e383aa24cbd517524c0c5de8e3926124862a23cad31d5951162c08607216d4fc663b93f0a88729a4a02528789064a1aa20cb81281150fe70f93749d572ae4755543da2123db2a1dd0f105ee3e2a943c585250d3aae5b58acf1d562d5aa0dd41b187d50e629b878f0a5e42662e89098a86f3db454854359eda) (ReplayFast.packedGroup 6 0x54bc34d87191e6a3e6467190f121c6160441f805f109a45343a087431fe2550499585e527523d0c252954724a54cae422952704ee212414087291f2e54bc428869b0e323cd47cc8ce321e2438c995914d0e821d0ca5885810c0a212429887ef0ca21ea47a594af1f62488c90554b198362d3c8068a9b212626c474f9115222e20fc93e89c721f2545c54a8aa7157a2a145478fad1d5a4af488c911f224a2d8c5b79127200e2ed44268f2d18ee30b45ee8ac5284a29349478dbb280650bc89794b12326524489e8bc117aa4c0c96c8c35188a4a2c6268fc8aa8f3b04a775541a4061a3472f4ff18b02181442487292416191c32693390a4e52bc870844924061e948f0547b89a651ea929c1191d7a494c12882a2a657213441f805f02b23d24995821f1fe20fa47de81192a82383a9c1c3e91de1366641f884d1a16399c08d8ebd23bf374caa2c2512101525e41e8739089642eaa93c8452a4e2144a97869f100646fa823c8510fc2411a9e5cf7d27954ebe24093aeaa1f1a4ca875047a2de411aa93d5270b02211271fc83f1cce34dc75e5253857a494aa98cdc71c21549ea979527107a183426495310aa615447ad91611c7e100ca4b8848aa6354c485a4eb586da0dcc9685527aa4e21241ca906caa7f20fc75e8e0f012a49eaa93c8450c0a549ca9f883f00be54bc75a8f3501723e54aa24eb5908a1814a9f883f00be54bc75a91df240a519c07b811919f1477ea918729108a1814a93953f107e017ca9785530aa254c48b08e3f23be136499c8f7d0c8e366482c90a90abe3c9c34794ae9d6b1ca442286052a4e54fc41f952f21e21a6c75a872109b219bc7be9531277246b4293952327054e469c88338aa8b42d42a88e3f23bd550ea9192709a6f34dc79355419a4a347c0cd53819da64e02a93c4031eb548169029526a8a348c476d553faa5e54fc7ad8405108a18147ca94e90aa2458471f9451109154fe2018f5aa8cf20fc02f8f4328c6399a69bcd370541477e39491af0e32407c7268f7d21e2477c08c8cf8a8a31ca426990e3235e407ca288f7ca92f20f4a4b8f04aa7b171497ccde723cd539630694e4aa3f3934a8f5377816e4222a9dd5191d7951ee311947aaa6310147ab54c98e8a49aaa9ccf47225d48f6878830f1c6d5466426951924793c361118fd4a8d74b645e88c3524ca311460f946aa4d749ac7865537a302066a8ead2771c1554b634d9524a89348d49d18e10a003017c80052f390921ca4422874125e65122a9ac69b0e8a53eaa97c8212a5e3e1c837552f908a54bc97985812a6a09dc4248f990c0a2a1441091cf0d36338c3a2883f00be1d0438190f105063e5c40e88511196206c40b94492a5a4754a9b952f102e206ca9a8f9704ee1a6c67187030e82211497994490b0218143a2883f00be232ca9c8dd102ae40d410b8e5caa7354bc34d953519c61d1441f827f04ee21244228f9925d640a42c086051042473c02f870321e23e5c40e8851119654b4a9c91d5299254c46809205206954de42688092a6e54ec9bb85e726c6085c05c8f2125f24384a9e919ea6ef160413b88492a5e3e64302869b19c61d1441f805f21e209fc40e88511196208481a95331c9a4ddc6758e5d0c9a129471d9466aa6f20fc02f8277109209fc428902925d654e4a648d012a6d54f67179182aa7706fc68c90351c9a3972a9bd2052a6d512642285810c0a21248d686471b324164a2490a8a993410496694c8a3ab47544245539838233fca9bd0351c9a33aaa9ac8211ead54ce10f9020aa63393467592ad1a0240a2671cf9704ee338c7c54ebb8fca3aea7a5cf4b109154be14088211ead366e6f48d9a9fcf212439c8fe710914a9e40492a6a0c73e1c831552d908a14b482e8dcd21c154ae29c90aeaa5354a442886a3103a21143f290f6a66f21442c787e529d53bae77592dca1ef21442cc90f6a8eb06a47074da38892368a8dfc8510b1e46fa698c1a710b53a3642486711d19549ea319042a5773fbc81454498abe4384a5792238d1a480a9b1c13f029a4d8aa94d529050209dc42487291f2e1a6c7c592232a520a0413b88490e523e5c34d8f8b0e8a20fc02f90f1108a3e64a24821f19d6400c8109028a89354a4140869b04ee21243948f971f1643c43a2883f00be53c44228f990c0a1604a248821080a4aeca9392c0a8932114a9482810d3609dc42487291f2e3e2c8788745107e017ca788f99289254a4140869b04ee21243948f971f1643c43a2883f00be53c44228f991a622a1495c93770172085ca415449a0564d4ca2482172905488e3a18741109221143028581244615843d687a528e9488e422858125722124394920b0c0a488c82c855f24764384a5785d50d1a4cdc76555279c9a520aa24c277108a0a0442487291f2e1a6c7c587451f3220fc81593530b02017c8788605209e3934a4153778502313440e881704ee2d3c88d88490e523e5c34d8f8b0e8a271c74a9115222e2a4c890900d15362a9c55e91250b0220fc02f874321e22d8c8038bb524163e643028ac526da511c5268e4d257a29546758b6f2a2e12948938a8f1f5a50945ab93771012497472f85c51c7639729bbcceb18ee20fc1408bdd109a4ab481492eb1a0233fc73392cd21b64ddc820811d173e0f9c1eb9448aa073cb462055299eae100ca94906d1f0e228ca815529a2c2))) (q (q (ReplayFast.packedGroup 6 0x4534421500b8d56402aa55c30123d145368a68405108e100c35594ab267a100c20283ff07f60f0c1d983c11dee52fc832914d076e1aac8da8fa3109a211c911884709a64c7c88e88491f2e4a52911d223107e017c42686ab272a1aac74c92eb23aa4f4c9638f9727713a6641f84d3263e44744248f9725294e5697591d510064dac25286dd1e1e4e5486b90811dea3a62a55c84b19c64ee27d1c6ab2572211c1cb8fa30d56134c7f94fa3907e3e8c1cb8e1729561aac80f8f8309b61364a7b9338a957212413b92949f474bac7d1827725293e8e4248f831f1645ac394884b048a3e8c9e991d49f474bac02f88470b1e1ffc3558fa329561f6c252953b261e3552a55d2eb203a047c423858f25ea0e5c3ff8fa31d7a38140a2884b067e4dac1b7837529554f4e046936b01f24abaa55d4ab1c15453683294bf25721014423858f1dee0f041e1933d21e21aac3a291b5107e017ca78914d0ffe0e5c9e9933d080a211c8a683970e8a20fc02f87430e821aac8789065297e4ae41e083b307f60ffc70b8fef02823f7c3b193b9267240ac7fe884b22d6024484f8d0d05c20ba467593691f8e41c27efc7ff107e017c35588470b1e4e3c702884b01223e0c6aa93392aaa4bc47ef909f1c4e343417082e925f633aa9e9d2eb1f4638143ed884b1f063554a9d84a526d6475681491d4aa7720fc423858f2906393410f8fd30b8e14e42d29339216d3e8e41f805f0d56211c3b2876327724ce48158ffd2052212c8b591ff011a4dac8c092af01ee3b6a97dc21110b54536a5f90f10e8a20fc02f94f1080a0edc1e09065108e0f0c1fd83ff229a4bec1e194bf20ca1aac8788745107e017ca78933d080a0edc1e091b51dee0fec1ff8fa3109a1d1441f86ab21e23bdc1e083b3076e0fec1ff933d20563ff4425916b2a763fbc0ab809120fe476c6af82e126d24bf2a9dc83f00be40a4975808d2a764aba7d1d2771f4621341e192229f47382c97591ff230254ec41f8847203a399c77a92fca5f7212413b9294a29b213441f805f26a653bc6cc93b924463af4814901d23fe3bd48c08e0f20fe010483a82b5229954ee08f953aa0cb101499e883d0d5646d295dc277252946d68da8733109209dc94a51b5908e13247fe93b8a97f10144238403267a52fc8da94bf257641928dac84b0e5a46d441e52bba2d60f041d9827710921ccc394883d219a344404692baa0cb52fc8b58405108e163c1e083b3267a419420186ab22d63bdc1e083b3080a211c99e91b525f643346889525011a3fbc8ea883ea0cb20f439686070e66344478d884920ca39341cf8eb11f823e8c97a884ca36b1a8c8da93d319c552fe355933d297e3ff49dc51ff812a47fa801c397213952fe9dc8405108e100c269883f099220f49a983c107660f0c99e8f97070209dc7c5943b109252fc202884708063e5ca1d82830702136426d8ef707820ecc1db83fb07fe4cf48018e0b1fde3424a56909ca97f52fc26c84db0b1e385c99c909d226e1b6caaf54bfa0524dac84b91ff10963ba43f294bf22ce2134aad92292621400e2528f8b09a620fc264883d09b24d4c26d858f012a200c8018cfb1a46134c41f84c9107a13649a984db0b1e52fca56884d067240b4aad8e2f2256386c95b80551cce4d4472694af0dd63b8a691c84b26764334180955f28be0ce46a38d5f1a46383c02092b700aa4bb4101885b1aae3af483a555f8fc645bc3ed555d811a4abaa55c83d016e00f442d92d12955556e1cb8ee6aab339348c24ef7999e333481493b8a5eb1f8c97a4d0f9a2245ac68488470b1e4cec850883d1a1e13243038f3121e23bda910d22103a6075442d52f58d564bd2aabcf8720d9555642385ff0c3e42daaa9d0871c763dbca34c6231fa53fc67f88842a7f33e5c13c93f8a2bb30ac6108c3122ba311ca345383a706214272fc84300be54ca8c5d18b216d5506aa0868b1cbd554641e8091060204b484a530190964c048505517a22a210c5268a552a2d553e5478aa9245534266848d0d21415536a9393b91081552e2028cecaa93549c421522382ae4ff26aec84d02a64bf4692907ca1f73a7c88a8a5528862a4487d8d5d108941de83b8840a5173f249454e4185fe3902a58c58d20754cae25286e2a97743fca5d52539d263ab271ace351879513e41f8099289d41c68388840a42f485c2e65529848a460294bc83f138e49f47fd528ba2264a2c88888211d4946a642586a52351533e3a294cea487297c5308843248651d2711c4a509ea410a7eccd1b1a424bf2a33c59928cd4a9e41f805f1f8e45dc73352f390a21ffc9d350e1835e3e9a7f8c1a100ae3dba8a6c83f1ba647a40298211024e399a7e7cc2d1f9e2132871c39707193b8e4018ee30dc238ec78790d6a3eb37148fa552f8ac2157c82c5527aa4e0a0413b88492a5e1a6ca92883f00be1ca47cb87191e6a338c3a1874121e2438c422914d1f3218142c088091fe25504870852d0a4e4bcc99c920528ce191c32c84a502424a9c3708ded0f4a158c7ec861f1c45438e422952f21c61a8c3f290f72a4e09dc42482812a5e3e5c87192971e6a21147cc86a319c643c4269883f00be136c26c858f109a45343029529295a1d043a18ff12a82438471792f328ce48a408c92531ba653bc1d7833aa5e71d0c2b092f2a1c72144422952704ee212414087291f2e) (ReplayFast.packedGroup 6 0x497a8cdd19b2a7d545620288470766453442090ad1bb620f4a8e930d06724ae42019295267a1aac8478849108a163c971884307f60ffc02f95150aa241a4a8f92c0aa2b13649a9884926723df4865943b24163c3c15195151d1619644265295a67a21142018405229a2104423858f076642b46ed883d2a3a4c34421908f10921aac1e083fb07fe42d4a939295048a08fc99f823f048a1aac99e8403203e43c44218405108e163c8a688411f8e4b8c1e083b3070252c473991daa963407c87888470b1e46bc4218fc725c63dec8d6904500be1294a418cf91cba547ca5892eb012e46348da87daa67f4cfc38c8f9720d94cfe355933d0806407c878914d1082210c7e3840525c60f041d991db208a017c68694831fde4baa739c843208a017c6868cf8a36b16ac2e25295a03e43c419c833b26760e041c78d5f25a24a54684805f23693b8e180885aa6274ae4989933aa52b462c80f52e3908e134c80f84f9235d3b5e78782a120524dac77a8ed69f8743c4963943b203e34fc76d8fb71f86383a986c405108e4cf4355884510064c32a55c83d1c163374999934f29560cfa999ccdd009e0e049bb508f8d56101499e908f0f723b3c4234fa39dd243d4826508f876642b472a86ab080a211c99e8845261b163c9864ddb880a211c6ed858f1089376e20288470806132499e914d10823da430690ad0d560ecc78d88431c9a376c424908f203e43c427c9045094a475c4224ddb9caa21143f188030fb542b6355914d108210144238403267a21142c78605215a376c7d1883d1e36393499992e3072a09dc83652e38e662122999c84309923cc438c90f11f2e4cca7d1cddb1fde4cf42018405076e0ecc1e0914d10821aac7d192e3215a4a547718847108a18142c792eb1d32383c73984c91e36210c7268053267e520c39990f110920e547f94e739bb63b8c99e83b707660f048a6884125c6211420288470b1e42b474c8e0f1d7a3e8c7f792eb1ce63cac105860507f64eac9858ec325894eae2028ac5229a28dc95f9117150a2a4c420933d08060f0c1db83b307821aac7d192e3215a4a544e38e95247e553ca23927d13624a74749942526ae376c7718845108e163c74c8e0f1c363af49218fef25d639cc795820b223244848918f9517422f741fd83ff10922d3c5ab93ab16e2501c8938f471086293496280531c2a4dac0468803094a02645da955f153650bc5e08c1b201a524c89a8e651752464c8aa915717ae2f4c981926525b2307c61b9247228635a46788cf316ee35aca4690bf06023d8c5b18e4322be31047e88f531c5250c46268e7e9ad3210c02992eb108a21044239163269e52341808d691ace084469494171e224b1c71d90af1ef935ae4218d691ad6359c10894171e2243c471d953ca58b210c705805919ba458c962948c9d33091499d8d391a8e420497a8341070253b26edd33d080610148a688410d563e8c97190ad252a45344208405108e211435583c10766100c99e8ddb267a10141db914d10821aac51b83c10766100c74c4ddb907a376c7748f0522c221226edc843108e13247e386050b1e3fa4798871921e23e5c02f906d05420ccc9094f6d908e13247b4847f211d3a665da8091138e3a545269109108635146ea92bf222e2a14549923f2a9e44648908ac5288e448c5478847108a18142c78ba117ba2d8c02f8e9925d643547f54e99a72a3eb44019329284a1f8c9ab8c1b16de449c9478f47280e44bc5e0919317aa4c0c74c929d1eda26c453084c929ca376c7f492d50ab615749808dd723593a66421805f176a04646ea884517422b145ee8803272a50bc91c8ba9177a2f449328e991086211c302858f1f2a1364aaf8c1b25b2307c61b924722864f4c87887050e1e407473394671a123bd42a892b91a414f4e42384d90b1e18149e98e4d209e31349a58551235a3f244248f7d1ea63e2c714916b2862433473f92b91aaa49129e9cf4d1cba12946848e3b0dba0cb4857930526713a66953934b10914e5610f9388a52b211c422858f09a646bc27c901f10920e547f950ad908a1014423914d108220fc302933d09a63dd2771d14d1082101442388450c0a4cf47ec883f09a63dd29c9c24727253d269a988030b32017c80e84a51a1a383c70d8e671e923bd472685c11b8a3dc49ef8ee31dae14e499c525f9c363dc2690c71909b24ce476b92da9bb7211c30684c91a263434176918b108e13246c286e30dce376c24f8f729a37346c6908f10a08b017c423904319d641149a9883d0c1a1ccc96e8ffd024a46d2911c7451dbd49fe774927f10895526aa48846a5c745344208405108e549c4214fa39f4608fc1e08405108e4b8c70288449f4708fc7d187bf1c3245344208405108e4cf49118ccd199e40a41e0925f109a42b48fb8fa30f7e1ee470c86ab229a21041d98405108e4cf472692950bbe17648d6906d2426127c36e5295908e43d485a88452a564ce2911d1af09b246b482786051089484e42190f10e8a484c41f829d19f234446848289231633ac424812525b93e8e11f86ab07821014423933d1f461f6c3ff934710994b8e6678ccd2052497c9714fa38b1e21128a6d14d1089424e8498f9727713c963e68f24a9db53b499d8d431a724e1a8dad0b71c9a33e2832c8432302383c0a992fca97f20f40ce91811d7a3bde04892aea29b)) (q (ReplayFast.packedGroup 6 0x46466c8cd707820edca618e2f215a345c3b1907f21ae0ca4196906d2a4e0a7c7a48d0ea987101442384d909b61aac1e191ab109a3b4ca6185ad2a2943be422858f0c0a43bc71790ad0f764132877c405108e163c35583c321de46ac852884d1c76463476994c32a2a16a42e485c51c9a129493d54f59eda211ca7a8cd919a2333c80f8fc72a4e43c498f87410e86017c72f8e5d19d64ab44018e3b094a3434422884d0b3255542e2937b2602476c84f8ed92a8221747fe83010542389c7938e75057e3a1c12d4f6d908e20f47828f6d108953d677480911e0934de8a68841080a211ca9386ab229a2104202884708064cf469b933d080610141db83b30782453435594f52876376c3e5884710824b8c814805f29da4114a76805f09b64d4c26c8ed320da53bc75e8f492666399c77a901ca6674cec193907ea08b3f1c8228cf926664bda69bc83d1e0a3db44225333847e3422a1dd14d108250ec2988844a87750ec71794f50d56453442083c10766101420183fb07fe4cf49998e550f964b8c69b8db71c5e211c77490f51e0a02444228f952a5e422470c823f2672383499d833b2792351c25295211aca33aa69bcd371992357a69bce0b00b24b8c42390291a6e547441e8f051eda2112a8ec8472a3a54bc97b50899c164bac02c8e6701c242241c08339048a4bdaa97cdb7108e39347e3936d0e0a1c3c99c8dd92a5d50ee71794f50d56453442083c107660edc202884708060fec1ff933d203e136c264935309a6136441e943b266639543dd87cb0f8636dc76993391efa213470c8ddd1bb23e2c70580591a6a531c8f58e4d29563ba487a8fab258240442af856120aa0a0c94254ab909a476c69f94ab2a1a344c686901caa1b21347078dd32a1950ee8a688410a622112a7ad14d1082101442394f52a4e212ca1d8403080a211c8a688410d5643c4a93933d203e136426d83c11da621349a38e0b0806101442386ab267a43c480f94f51b6e45344208551099220f49a990292a464b3c80b905b0c0a2112a1dd5150a524cca9a3c84b047e4d1aa7ac405108e100c355933d21e2407c264883d09b2134c9a9914d10820f041d983b707f60ffc99c8f7d29ea3864963943b1096382c8b9805921421eec3e587c30ebe1d8c6ee8dd9109a350402c92591a2a08446958eda9a2b4b1c878901f26a6132484f8d151a9235847e1925101f633848364d41a98e47ac72680fb1a82062c0a98dc91a9247a48408d390dce0bb47778e0f24a2337469683409b93212c42391db228a3ba487a80911f46413c707855f0ac2386c66e90551b921a3c83a4d41909a41fc18691e8a143100c20288470d564cf4878901f09b253d4425914d108254549998531108934b6168934ea3d7132441e84d326a63b6c7db92d7023e48a475e811923d634e48a252d7a5ae3d32a63c211023a4b5c7a652599dd249644224ce199c24232999d33324fe2124a8a86ab229a21041e083b3080a211c20183fb07fe4cf48148d5f298e163c42254c7908a4cf42018405229a2104355927f10924b8c02f88472a4e4ccca8a8e2f07820ecc1db83c307f60ffc3028527298e149c02f88472a4e084476d8fb71cba34ac0d58d2d1c7642841228e0f1a8239cc686917726a63d326a0cd4121bd531ea638e4d1f8e3c6c26c933920da20f47be838f260a3b8c76b8ebea98f149c02f88472a4e3edc8508245298e017c72e8e3b1f6e35047078cf90202499aa63d04522ee13249a994c71079350625280971a82200c2d485c4a143211c85090cd1ce645aca1d8e8322ed357e4239527205238bc7058e19047e0ce419d90a1219a4c7c1c78d5f22d6353442d8f25108a08442938e73267245da97bd2eb1c160164a415333a67a10148a688410d5649fc42488471dd23c1442295150a4e02447f7808d1c5e0f041d983b720524ccc93f8405229a210442388491dd23c1499e86ab108a163c0488fef011a40a47ca95150a4e0f041d983b722ee4d4c26c933929ea38647058843108a163c0488e2f24ce53b470794ef25ee402ca908f88a667210ca93805f29da33e472693331a81423e5e99264a4ff5454717914d10820ecc72a8531108954566ed883f2a2a45844245515880a211c99e84030d5654926edc8431bb620f4a8a8405108e453442090f5108a163c93f933d08061aac847884925c63e8c0488fef011a42b41e083b3076e017c8148e9920d2548c9998e4d252a33e49a99176a52b017c7268fb729063b6c7079177035e177c82e5333811a40a442388450b1e02448d784d9267241b47be8e191c164ccc707952129de3e246aa4ee386764cec8668d5f1dc55456a8a838108061014423929509b24d4c99e914d10821aac8478849108a163c97183b3215a376c41e951d261a210c1e083b707f60ffca93805f1d3241a499c8f7d260a0a84a418f271e1e084486592b926260cec6af8d4ea60b4b1c86692b9064e4c148655069908e1544834951f25815456202914d1082211c422858f2a3a210c02f95150aa241a4a8f92c0aa2b210c847884907820ecca8a91db252a1c243828405108e453442090ad1bb620f49868339047e091495c84d926a64cf4422858f1f2a1aac1db933921963c3c80594ef080a211c2c786ab07820edc1e1884d1dc2435c8d58e3b24be0a0c836525f9c164dac40191ff094a17143718e0f0ba2) (q (ReplayFast.packedGroup 6 0x411671e83d0a9db1aac8255489a9124b42971c1b929a3211454294d0a18307fc8604ddba05e386c8f7543b9f0e3e02743c80d10063cfa73aced325e54c064288e3d2599425e0458095212d43de8e183db21ed4676406919ca0eb0e5c8374f078342014c08d80411e0e41d29fed3fd1c15411e42886a3208d463642487292649343e1228e4921453d2642782811ead4e0e42883db270553e6a9394f9108147b65d4927f978644d48c9913d24fe47b2825c7ff2096235c82852d3860a4b4aa61ce3b1cb9420e1229082a1df4994a4fd49f17a53a262a98e88a9eb1c5c6c2872126a645ac77b52139c1e374c9094ee39c7605642e04d21a6fa38d2a33c841235a416a7b6c84f05063d5a702d52710813b3e10f805f03353e161cb8f849def20f475e8ef71c1d4e2e4208145033a41c281dc47d091e40ea927c1bb037a40a27ded0b71086393402f8e5ca9ef112c30684ea9f2345347c84e459c8a297c88b92bf147228dc44b8a60a1f7213440583ec9cef20f480b8e76a97752ec4224e8f9d1e43ea9c0cd6f270135766ae8842a2bf3a3c8af554daa9a213a6bacd7529ed34d669a8842a72b4e5441f53b9a772213a6aac75b1aa936669dc884eaa6754cc4214ce38502338aa72d4e5108d4d8e66393629c97392c41f54e7a9ce211aa7cc27729f14f0618493c0a6bf18a49af50aba156212aa06c69d28194fde9fb884a9e7f214479f90daa06340c442350eb859643aa7bccf971ef147fe05a91fea5774aec42754b5a96a1722711ce4d1c454a4e9498846a4ef0a0c93b4e2d8c5a38b29aecd7126b947be8f78bc8a097412c428551999aa3344921517999b6335c92154e9908e163c30394e8a3231adc8eb540b9836502a845c21f211646426efcddf109542b61ca906c99f33a045e88bd3200e2e848aa54fda9fa211a925c8092495387e70f902e9ed323ac82854eba9d62142a8ac7ff0dcd41367cb8f569d8b211c6f0d1ad29f954364269081112a41f2a37c2e926d136e66dc946e9caf15f47d35213848a517a8f7cbcb1baa47ba793ce492485419ea6a940ea4c721143f19262a02340444224e5580ae3b6a972c8410a4e4a7a9a7c83f061e017c68553f982ae382a6acd1e91e15438e205828121c54e4e42582ff011a43329b7c23b26dd40462429010a1c306848704fe99bca37ac82a50f5a1ea2132818d03111aa40ca7f7c851103a1aac87b88eb2555414e3f19052a1d702348754f799e1e0a827d1c821108d43d61288ee0aa93480c2c0919ea4ff311461a92d92606390ea3b8bd6a54740a47ab4d378dea1bf442e53a19ae235b46b793a09aab19246aa51d1907a1ccc8e8554590a2161c4008ed49c8f3af47239544a29b45344208405267a211c69b883f09a64a8a883d10722b6390c73fd007174134de69b8842a3bf21348ef8e0eaa070e049c3515fa1f6509269bd14d108210144238d372a4e212aa18d43122ba457ca818e7e9a6f453442083c1076610144238d37109249fc3dd87cb2a92132441e830521ea091ca9390ccaa9334dc424927f0f961eec8a6884107820ecc20288472a920c1487a8fa31ef23fbc69b88492a920c148b9914d10820f041d98405108e3fa470a8e0b047a549c8664fe99ef23fbc69b88492a920c1493f83c107660edc201933d1fd24e4c69b884924fe1f2c8a68841080a4cf47ca8844a7273b4c8b7884d2726091c1ca8d59219a4f449fc8043269d3e8ea93909ea1eb3ba487a8fa31c5e4b9472a4f799a6e2124aa4830507820ecc7bc914d10821014a9388469ef3091c6885549a29a210499e8fc71a6e212493f87cb0d560f041d98405108e100c41e860d2a923fa47bc8d37109220f48b5824720cd3de67988f7921e23e5c793805f054241b41439212a0cf34dc4248fe9080a0ecc1e0914d108249fc3e59549219a3ba46f74d5990920e546ac90671cae1d646a1950c9fd34cf4201840507660f048a688410d5649fc3e595491fd23dcc6f08247072a1c64836916b1d8a34447f74fe9908e1f2ca7285530c1a1eec70a916f1ee639546f08e2f0e323fa4774904c9a6f1aac8a68841080a100c99e8d371c2a54547b486ab267a100ca8a901f21e210148a688411f8e34dc6668ccb07820ecc1e1808d25d647fc951805f19f2520c69f8ffc9ed320f47b48ffeaa2b211420288471a6e0f0420184c9107a0234875859907864d4c72c84a5100647fc26984db1c2a1aac8a6884107660edc1fd83ff267a181476c955f2a2a4cf4202884709b60f0c69b84c9107a200c1e086ab1c2a4d4c72c84a523fe134c8a68841076e0fec1ff8e2f215a1eec7699179023e03dc07a80f92a3236628bcce2f0b3218148bc8fb0aa2b545426d8599094a3b4c7de90f10dba493c787938b0b893ef626d8ed30b32557c25284c9107a134c9a98fbd109a047c07a811b2a324aca7ded1790b8e17147268e3b1cce3ef4029950caa2b54547678e050a4e16a43ee8f7d1c1a171c2e285df0c3e38ec7b690f10e0a3b2c71394671a42047495c8ee29edb3b7c36e8f0f21ad45e626d8ed31db218142699353249e43c4382870f0e865504a3391ad26963764905524f909a1b746f38f0f23ce493c8bc4d378d56453442083c1076610144238403267a34dc7f78f6d023253d426d935309a6136487788451c2e100c20288472672134c7f7933d0766453442086ab1eda) (ReplayFast.packedGroup 6 0x2d3c8d19125183621143ee87df29a23ab4a088f471a9a0ef471e8cff28fa2b149478b57280e2dac5e0913523264cfc24c86d917962f5498192d92862210a99fd0f1107e1aac370933f10860bac7138f0c9a9b1f7c3ee91c30d8e33146658eb725724cec04690cd1a9a0c24878883f21d616643558e5923fe3e442528d5b1c621b8499f88431ee20b9c713805f1c36505c70782231a36399c6928f88a863306c269883f24fa13244d889c7189a3cd480e92290232506ca2a913f28822ea45de8bd124ca307c61b943122b645548a99151285e4a748e78a369a4b349468f500b9c2a136c76994b1236a2112969ce1509b63b4ca5892d30cb24ce48da8844a5a7385426d8ed30d564e3c8e1808d198a332c75b94b12a2a1b0442291b525a61aac70a900b25724e4c97f8f8aa36b54ac8e78840a963453442752d3a5a6212299fc7430e823b2ca94c61f2a91347e07b80f51a3e3af284ec84102824274a949070a863306c60f92471f923d4ca188e289d17084411192509e1b407478692d0a277455c89d540d9f2e09dc81488491c2e5034706525f907e02e410a93889aeb35dc7898d749a9f1d147c5531389421d1436e50cba09e232c81a530d872e406aaaecf87072a42a2a4fcba122ae527a8ddc83d237655727f3cfe710794a5641e844b1b5546862c08623234141a691988429d334d4c2648efe9d073a0c423515d909e10147ab5409a8122d8c8a8514398563f2c8aa8bd324ca3a4461a914322ba456c8838bc917961bfc9c24f2586223f52741d5271085358e1e18f971ead4bbe421805f25dd418642682531dc1474e7b88e1b23a54f269e490609aa30b9416f9368a7cb017c76d546799b6335c66990649ae321046b88d6d0f521114a334eb19d4a10347144ee7848e0e549c88ee71d624f9284dd0cd213635446b14ebf9086017c72e528f96c64a3a8dfc8510d3e46fa76bc84f04ee3d5aa08cb63224e44a4a0892bca51f4d5c5b7928ea60b211c205921c9ce705bc7674d2daa9e511a7d6c21f042e3eb29a3d3471085387e70f91ee9a6f34dc5e44d85a1e24b1c6c292aea24f449c5b18b6e99bb2a14aa74dc980be0a82667cccf1eda41ec666947ca2133a7c8844ce184f209eca3e4ccf998e333ca3e4fc3864e0cb48384d61899251126a4c84b01220b84180909aa583203496052ef908605649774d2ba90e4c6aa3ece3d28fa4624a684d1594aa510a971d4471d5a4b8c5624fad9f5a51f292cce951d3e271c25f89b09a7b33dc75e8d3d21453cee66c8cdb19aa0f6c9094fa5907a3e9479d4d418bca179c38b50a1954e2af2967c85103723c02908d3a32421548e396848909d54d1e0a8819d1fc9447640e911ca18f4694863504ba0962142960ce3b03a24b9a749ce93108147d6a498ba89eef3ddca6150c59cbe4fa2a64c83f0c461284a645501aa02213a6d2c84f05023d5a82ec4a10e8a379aa80c2811ead40ee70891e7093217328c1c6230942371281ec84300be466642181571cb94dce420844b20bd486e803921a9e0321441f48f3ea90b08eca424ecd8e6620743558ffc9e0b06942ba88409c6f2d8c9ce91289b371c6c47287189a6f34dc5e54fab9f5621246cd8277109d3eae6cd8fab0502213a776c7391dd9339642091ad0f5214c494f4fab9f56366c6728f9703da07a40f18f3503b638dc6cd81ed1e6a02e47824e37907e4c7c3a288511c6e4c7c9ec4e37907a02fc71b85eb0bde179c2ee881710363b344258f3f259a20343578eb71e024f547c093731f0e1c9c70b8851259a1abc79f880d059220fc3a28845233249cc33c903d1b8e3e9c7178d9f2306384481d84972a0146668cc8f871c5e345c82d8d9720ba19f44208e5d1fca3e749188cdf1b4a38443ca8657218946668cc8842a18b1bdc862503d8cf219dc82d4ecd8e521a6c7804e379a6638dc966884a9e0b213c13b883d1f02473c7c38f0510893eae0f68f351f5620fc05c80d3107a39b47c091cf1f0e3c144224fab9f56213c6cd8281263d3eae4268d9b1f2e07b40f481e31e6a076c7d5884f1b363e5c0f681e905024f627d5c83d018e02e43a28fab21b63b34966880d108a212c3118581207a1284725869b1b2247d27d5c74510a21abc6998f010bd6179c394884b1e7e20341f49372a7b34fb4399884b27b24fca7dccd45246a3ee492154ab8356216a8f5c47f217945fe4248305008e45fa881c3950719395642181a11ca954c6420855125c9375e769904a9b3707b47ab4f0590921ccc420844b0c0a4b747828dab08fe366c3378dd71bd238042f795309b372124399884108961814a3391ad0a5a149c7d38f7d1b353a4e225905aa1bb203440190dca47f4a745428ea71d3e48fc7498845221a440a935c53724d5531e13b8f56aa3b2ed48038bbd17aa2f447e7d30324ca38e47e74d279c1e46040208d269abf14c4a334cc9a29a41ba6b2c2771eb550f654288451d465384a1e53c991a2417a844c84300b234d2a97c405267a211c26991aea5ef49e47be871a9deb336477b4da78b92369c2e053339f2e41b2a4bc83d238a185c24488c3292d3a266b68f7d1d113a16a348e851fa54fa642790291ead426629690989a4b34949f4507b909e40a47ab522389422024911551b8b02546a8c1ce131c16460c421503d907e12843a2862309a640f2908d2352422490a68fcd1f20f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dec3ae931b0dba43c4150834d1fc5545642782772052212470a95149d8f1dfca9a877b1fa639343be88e91d8e1d64428884f1d0610144278f5721ce41ac7cb92cf10913b1e9b38ec70e8a42642ba93e5107d4b3e3948f4aaa6b213c3ac88512a6a211c20292cf0372212c7f3875910a254d49ea88469fcf2104421884f1eae4a847cb82771fcd54d6a9a862325de20faa9ac75910a2213ca9a8405267a1d6c3ae93390efe1dec97788450b0242dc2e685a3107e37bc3a29039234949a67de9269216d50367f191aeaa2b35c48d255358eb221441f4884f1eae493c79f9535109539a6a239410aa6b213c13b884905021d6c3ae93392a6a39a44225535aa6a4bbc41f4ec79d8e4f7a81cd0391b0e40c29acc4451abd34b6424844b0e66404a7bac84709a63dd28e5caa329c533f66818cfc9d2b3a54a028a4d29453ea67d4884aa0d33aa4a1b9069146d3ea632887ef1f52472a88dd11b1a594d7675194bb2242469c9ae4e479c8e213287cd30721f1501e5c39406a9232e1ca485403970e500a893cb8529214d5e9ab91269b774d5c5b852bda57a449a731d2bd16e139167228a92a163391454a51199c8a446288bd117152552ee88b8a949d47445c88c529da53a3a8a753d29d1d4d3aa694e8a909d3f3a7c75451159d3e445274ace951d513b9e13b8ee6a37733348dd4dd79bae214273ace7510a1440e13b9102aa37546c42352a3a546213a747ce8f29754c6698c8846a61b4c3442753e5a7ca210a6b0cd61108d3326664884e9ddb3bb44244d659aca213a98ec7eb26393a266b78e88a9db53b44285517958a3a7c88a91172a2e42c473194471b764d62915d31b2a4953863378d558d52355298cc4c52631357e42086051abd55163ac95449b772934421883f138e49f46dd4f7f958a29347228a9b1efe538473195172455405635990149a5b4484696535da88e398a696cd2d1cc548ae9159446a60f3a5488a5359952a2a447fc51a79536403485053818b0235cc2a8852727014e4688b90b1a2322a54890522b952a2a9c9154d75907e271c93e90f89eff2a6c88c911f224240345438a92a7934f24420540ba35a366442054dd90423db49ff50ed82ae43b287fd0ff29b947f660d9131232647f4a054f938e6613246cd50cfa19e210284bd0971c1d4ec6a2f93b11f2552c6a5884c91079541699c86592a0952c626994b1109e45347bf8f5709b63e5c8148d7521613dfe95c883f109e4534a588bb50ffe3cd440e84d90992136c3558ed31efe4e446f18843234e386432c866f26b24c1c9ae95151b52129442583db20062104a068ba1138e3a5488a9117107e49f426489b12a2e2a544218a4d1b762a447fc9119224245349858b4f224a494ca088f4716c64af45b792b910960f6c8018c1b1c5e0cec19c95211aa6163c4224d539f0e0e4c6a98e2f146e210442583db174220fc93e89c7108613244d88a4d1b763a54a8b86ab103a4ae45b1914d1e6a3d5c140902917ba339c7c58e5f189a19d454d93fb1ac62de45c29407178244d48c992050bda177c2ac8ac51ebe2984a1294db1bb6474c91c8bd526762ea498183c5108a2a145de91ab201a450a902c83f00be481479c9462a81b50342c78844a81b2114302940d061e4b1c6738f8b1a1e19ec774809120be43446e6907b1c22386c2be92fd0b7a345c0ab814d1ea950364208605094a210c41f805f2572388c7b58ceb0446087c8f9907b20de46cc67383931f0e0e3c708948920be15f419d8d1725f9469e42794b12672453470b90291ead3d567aa91a706753ce6188948899cf19cc33e8f8aa7233dfc26c84db1da61aac95c883f109e52c49c88ce70dae37ac79c940d205209fc4258e1707b6541480188410d561b5c70b95050db21c3c38290f109b2136c769881d107e213c8a687ff1e6a210c72f8599262a37ec8cc8e4d2732467c77e8db50bb638ec224906f25fa3e1c2be905f0b5221129ccc7410e86393410b936d1b6a4e6422487a50d2a404a8ccc83f1086017c72e948323323fac71d833b06f23d5279cc84f229a3d5a673c84f2962339c9c88b4f0e262f748788f7f09b2136c76992b9109e386432c930726ba212c5d08f39109e52c41ed86ab0ffe1b848a689c7107e49f426489b1200628dc94e8e95222a545c88b8a9515223fe49299029094a306c5e58bb5138e3a5488a9117223220fca8b8a9522422a447fc912528223d1c89791930d5620745b18f351086397c9d493fb158a4aa4a12928f16ae501c5b58bc126c250c279cd14d1ead339e99c8e17205245347ab5003a00647529c8c84f229a531a985c27722053dfe424884f229a531a687c6bb10960f6c95c883f1a1e3dfc85182e305da4c2c9c888431d16017c7db530b907e383c75e8e1b26164234708884919ce19ec96b8dc31e72210c726821f2969358e30288449b173af496b54639ec2518c96b4cc59c0a212a96bce6721e24b5a7eac22306223f5298bc83f00be513aa58d4b110961a7c40e87ff1c2a136c7699317108952c6a588e150ffe3cd46628d8b1da61c3c6b18e59094a4d6499c91b510893316427808d198a332c75b94b11c2a33345da87ff1e6a207426984db24b21aac41f8ed3222a43ac88b8a9b2a2e44649c78a9523864484553922b25a643c43898bdd16c6402c99c86591aea4ae4363933b1742433418483051092) (ReplayFast.packedGroup 6 0x2d5c8978b6b2326501c990528b9e5a306ca508bc1226a464c89e928b188a30d496c930317aa390c6ea8ba91dce45c2990d13d17824c84945550f87ce0f9442d4dff958a210c42092331d4250dca1e90729d773aec425538b90820e5c9c555579f2e43c417a87169d07469c543954e9fef3eac7a14e6396ae398a9b7cd3723f9468e706931b0cb2468a91ec4bf22e945a641e9169090a42ea993c15723560ca483f4cc59f0e41ba677cb591f994dae6c790549b1b39343118efea27744eca4f538782ae3adc7f75371907e1d14269862326e152fe7cb82810e35489e42380b9244d51762e3951f0b89538e93e90f92096511ca7192e3158a2a8ca2e8a371d514e169c2900f10914906a7f94029f7f210c7df81a11c9a490497e4e13a94650d29acd40729ff2d8c5b54f4f907e026402f8ebd016a3d3a88ec4d32239377e4248f7d1dda38329f9c73327e542b613b90aca9f710141c64fe38b8e547ca834de7909e20842e885d31c2221046f38de50e0e1c547f185d30ba238444208deb21ce482a7f1c6df1f6a09dc7ab4e9390821ea47494ec7a836048c7b15405909e102c8f950c3a186213274fce9f280a29348845073908a40349e74e578892395a9a7c83f061e20fc421934f26693b5e421805f042e3eda825d4431cc23a527c6ce911f193c4e789904aa34b50d47308ea6a1af094c86b520f8f52483aa9ad535234a3b5c42590731f2e213c13b8ec7109235b43288fe32a6a1d7434d943b231a360ca7d86d91bbe21128d2c49f234941ce7f18f569daf3f8c4278ed704ee3d5a76bc75b10923b5c4229535093e4694839884729fe4d62839c7591fc63cfc1a590731d7f210c10b8ebe9daf21147f18ed7109253fca9a875910a2127c8d28e13109e1d6c9ac88471c7a09fc1649260a9ff3f8c427839720dd3f8e7f192ef20e53f8e7f191a50eb61d74763875910a2213c2028847267241cca9a84a529fe52fc3ac88511fc646943ad875d1d8e213c202884726724cf434d929910921d64428884f080a211c9c38842a97f212ca5f8d8d0b0221126c6c2cb267a213c20291af216e40cc42093511b1a4aeca338d9b109245ac399883d016a02349b58cef198a3bda6d3cf7d1f2552fe165884f080a211c99c933d094a39342df8843297e3e5442254bf90824aec42493e51efa3e4c6cd883d22d602d4046936b297e33161d88d3ea9ff53fc6628e4d0eb61d743ac8851109e10144239339267a369c2c088449b4f46bc6cc8840a70f213c95d8e04a9ff33147268a9b0eb61d74763875910a2213c202884726722b1499e94ff138e4c1c751907317ba313463b877f0ef63e5c13b902910922d3c9c38ba11b4e211c2c088449b4f46bc6d393271086293475092fd108228e491994a3297606740d09437224247bc4228a851ff23a747c9900d23663eb4a1a9447107a26c49c2935716ae43f493e8f471b76524c73294a11752527c8988bc31c863a049328e391d223bcc8ad8b63221533164279073198a40f481453878d3640aa662cfe3234a384c3ad875d1d8e1d64428884f080a211c99c933d20e6210c02f92ad1c1633144248f7d270e210c662884904a6017ca338e5520da4f940ba8173247a0b249b78e0f1f26366c41e916b1fed48f691e884aa70f4d64422523da47a0a827fbc0911fed331642792bb1b5a33127f1c49f2a6953fe2509534a70721449279382a0e720fc25095349d8f213c1408ec6a6b321043d493589d8f213c3ac885108063d5aa9ad5351d8e41cc4224ec78efe54d43bd875910a2213c763884129fe3d5c20288472a0e1d6c3ae9339267a100c3be877911d2393430f86230c4a3f8c41f8843069a4e1c02f92bb1d063b6c42493df034a555c3388d9b1bfe1c9c398885d2a1e4322a7fcec7108254d4427875910a21df43bf877b29fe211ca83903f2512170442288431c9a188c7f185d7107e0d1c1a58fe127ca017c8148d071a0633fc821927b21e2352c18893df26ce212c9e190d91dde0fec9b4503f8eb61d74a7f88472672213c13b884904fe0a0c1408f971d8e21043ac8851207e4cf41ff909b1c9a188c6e88fc11caa20fc42193e52052017c0cf81a31b363e4c8b58729107a212c04692eb26d63adc957953f01f253c284dd53520e62112a78d4f1213540fea9a877b29fe211c42787590efa40fc72686231fc6374441f8843069640a402f8f3f21b6212c6828d0129024d9a81fd073108953fe3ac8ec710824f544284ec79d8e2112800d00129fd3b1ea9a884f0eb221443bf877b0eba1d6c7e98e4d1d8e40fc423933928d218147f1883f1fc24f940bb906f20da4cf4814906325253b1e3bf95350ef63f4c3ac8ec710964b3ca8a8851109e10147268f571eda09fc13b8e3d10923cfc1a58fe31d7e3bfc7eb883f26a64742a8ad2cf0efe54d43bd8fd31c9a14c43ac88510eb6211ca3486050b02210c41f805f255a54547418d6d0886357c7ca50639c2a46b281fc84f080a3d5c7c0828304fe05ec71e903f1f5607e26afcd5f267a418a967c77f2a6a1dec7e98e4d0a621d6442892cf1d8e212c3bf95350ef63f4c7268531109e1d64428877d080a3d5c873906b050609fc4248e3d1e7e4f7c1a58fe31dfe3f5c81f9353107a4d44399844b217a417c78485751fc94b3e42394690c0a1604421883f00be4ab4a8a8e831f2a4cf47ab4e838efa)) (q (ReplayFast.packedGroup 6 0x54c496a88491f0e1ccc4278e0d0aaa112c74d8d2d1bd24d24aa0839720225404a5a50d789924b3c2c08f571f2e3f7442487331e9a41bc7c394190c0e476486b92cf0b023d348ec84c91eae3e5c7ee88490e66366c96a906f1f0e17bc8e78e6ea1af40d46c38e792292155ca9888491f0e213c2aa844b1bd238441cb8f5eaa03370c7085531a39e54c27a6cf4d07d254040ac8f6d21ae46249ff8f011c0a212a9ffcfdd27fe2122709c841146e48d470955019c0a54042648f4d259e4b7441f87451d9a160440492d526e212848c894c928d2516c6f28d2b0d521e0c6dc8d891b024f7c9d28fdd1bd6429e38390a6a5bb4b3c96e8f4d1f3a087c77252dd8b0220248c891d91fba2124399884f1eae41bc7cb8f8728324ecc7084ecd90963b3473688489e9b13247a64e05909e473c7024f4d9e9a4b7442692cf0c0e3bac410884f1c663c7ca6c8405266d3c7e41086071e3e42dc6c3858b0b1a3df496f4e33880638cc9d84eeb909e3d34a9391cf108147b663b91ec9acb4d0c7064e759f3a38ec72e50979dae425a7a6cf4d10a2163c73a8d65259e181c427840b1e353d3673a8d650806213a848d40917513cc652a904aa32320248d94e75a3e6359696e884d259e181c7ce84c90e66213c6b288211f26362433792a5216e3eac20288511cea4c7c35591911e62129484854199b2a50628bdc1b91f5645ea739c1551ce64292729cf9d034a3dba8e4d0eb23a93396399884119ca54c432491c89acb4b74425884d259e35947668581101247648d9884f0e663e048e78f5b1f0e21047cb8d2d2766394a9ffc84f0e66132440e86ab1ffa3d5a766c84f09923d6c7b68f971d9a09fc9ff885123124f6472f883e9c67163c42853b19042102c85b544fa82a513c70550d9a17243f296ed34b10914bd62c7881d25e9545671c8f8ca59f160496751cd8502100c8e65423a46a508a821c83f0176501a789c8511da64e047895171a9b6526a8f5cd4728bd352e8df8ba11e8e31d48df91fd17425282670d44129213aee425869f1d7552de9ee94b719c22d3a967c623109e4b3c4288d4b23d645c441084031f263e5c9dc5171a39e47aa701d2eb2a7d47ae42792cf10a2352c7268f9d108247ac7019171109e0a047ad51719082352c30391711d2617842a892d51b4d45c64208d4b25aa45c42f08f8ea2e33e7472692cf109e2104a93884b10a23db48b8900d149a410c9838a55209642c48d38a9b07b6306c5ee84c9174228dca51883f18ee2d8c6a58bb50c0e54542f38ac526ba511ca088f4725ba30ac9568e6d1d6e2d3c86c92cd27ba0d0c9d88245047e382ca3e8a851a0633fc7198f4d21fa50d48bc92431d7a3baa96ec84f1082549c5d09043260e3e7472692cf10963db48b88a4d14aa412c3038d4b099254542f38ac526ba42c48d3944728223d1c40b88090c4a187c60d8733146e528c41f8c4d18ee2d8c5da92dd29ee037405a80d901be43343578f571f2e547c7c0871f1f0e4ecc8028fc123ce1294a8350cd90a2212c1ed92cd219a08fc81f8e0aa9ef181c8218a4d260e29548258bb51a962d8c9678c77189a28dca51884f1082549c5d0884b0992306c7ce8e4d1eda45c430f86252a2a205c2f38ac52162469ca23935d28223d1c96e8733107e53dc96a8d4b090a439c6c88e6ea9ef53dc0908f4d1cce43c4a6086af1eae3e5c38f54c19f3a3934967884f1082549c42592cd19fe3d6c81f90289c07380c1408f569c07352c70185e129823d5a701cbdd109e2104a93884b1c9a3e7442692ad259e21447b68eb7185a13245d08a4d208628dca518c4d18ee2d8c6a58bb5260e295482590b10c0e3a4ca8a8e030bce537440b83db20c64b347368ac526ba511c5a7861f28224f747a3936f2516475ca3e536fa5aa181c749873317ba28dc42089af252a3ee473794a70f4a4a349b754c19f2e3e4a8ebc27f24c147ae3038821080610147c994e726321324399866f0aa24c6c8d691eb203e475c87894c09f1f15446d34d919f0e3e02737c7331082112c3038fc12a62371c7be8e6ea5bb1ccc5ee8841089628dc4d792dd1b223ee47c794a7296e4a345e09135232647c496c930317aa34dc81787a51b8d54569648f92a2e340849ff534f85024d3a8e8cf351f5642d2967c81d109e352c7268f9d0c4620fc96785df1b0e40547669177266a342c7ab914d23a215448d68da722e23864a8a884ca3a34ee442052cf909e13249675515a07a409a967c83f0c0e42d476691771f56342c99a4d139a263cbaa77d4ef23bd389ea558e271a6d418e542954ea84f509c7c6509ba13640baa40d4b725193f865ab8fe09f7350dc7dc8ea8a1b70d2c72e54f1a42250da7e0cd931b1e3e9aa55cbc91796387c17582e3295551b6a1b946ca13715cc69b4eef9b26363c82f4d4ba2c22122821c9c709ee27127f0cdbb26b147ae22591eb1d8940fe68c8e5ca2e3214478990151da542e65429434a3db2e848f64e939d2621027eecfdd109d3a4e2988e929b23364485c53219096091c1ed90cca01f2b1c7d58ac4a80f20fc04b81191e9940968b582ff0e414df69be90250a2e38d2946d4a1251a501a719cb63174231345ac923916d62ea4a038bc31c862ef489a913926064b649248c1f24ca2f44a4f8bc91796375437f94551cda5292945cf2d18364a2c5bb8b791c66403c34c8b4f1c3e) (ReplayFast.packedGroup 6 0x531620294c4a14f0ba49104d81a346503a84fd49f17a2503c6bc8e1e9c9720fc2698e4aa6fb4aec4248397239e3e0c4108f92a1db06fc87651cb953640348e54d219a4214449be4fc5983631dc4288bab17862f5498192d91f8a307c932909f17a137967c3906e9ddf0e3c83751dfa2f250d29f7c1b527dd43061c983e10612430275ac2451d6a0d0294fc3951f0e0e5c94f8848a33b21349e8919d23bd3e9e4e38a4d294551d690383692361438670691ad088a4384a3a8fa6a87746b48655345907e49f44e39297234954be2c0952ea9e353c4a53552f8c4654ba7bcc82120dd516e4e38a4d29454c7640b931ca7830e749e051858b02188c8c2543d9472271c74a8a85151e2b14a1e93cea8d30504814519f9c9a4d3a901d0c924054e5e91a93a3272d53fea7f94909cf3277428c89daa4930abca454fc59f8a4cf49244d7f95463aa48429436aa2717fca894d7b99b633649ce4d799af235ec9c24d7d9afa35fc9c251a399a2334c9ce5413aa0a3fba86cd0d916b15416a829413037606f483d5505aa0a188ca099289107a3e7426991a3109a39e442584a10e8a521c404919f28d238ec72e945b08ae4dc46958103021203f492592231ef2383493793451dd2168c2d392af28763bbaa2dd4132346213494495051f3a202425094691c7639740f08623290e1d14269945b0cae439c424864f1eae3e5c92592171bca361c6c090a7206539e6a828e79109d468ea82862328264a247ab8fdd20de3e5c4248f870942468c8d094871012464497387810eea1e0c9af8fe91b2a364c6c790c920261cc47a44fe990121d142508f571f2e134c3118e11242e1b7c6c08fe8a34754144278fdd1092369498f8c77169e26c488a8ea31536403488f94131eda3d5c13f8e3d158a3a745429117234e511c95e91a317423d1c4258b6327ba2f748378c4d1f3a35d46bd8d791b264dc49c28a6129424ffc6678b5716d651045d48bc31c8644d49818e3924324994a4f940f21fa50d48c68a37147205dc0be817b266135d6a82884f1fba21246d2931f0e8a1284a098f6d1eae09fc71e91a310963e5c83784d30c464a2441e8f9d1aea18148d790cb1b0e154498d926f19fa3e1c94483db0656379c1dc938720fd379e87492751bce3b0267ec17702fa05ec8438cfd27f1468ea828fdd1eae21247cb8da50e52468a6bad1cf10814e5e9cb9242a3db2f7498f91ecaa0b504ca82884f249e3d5aa82d4131f3a3f7442491cf1082181429887a91dde541452688410c0a21242988d710f5220fc9448d75103a4ca43b0875f22de4ce470a8fc7255a41ea6bacd752a6a3d74a9588092636136424f93431bde38c48cb8e110c9e1dbc2d58fe29aeb20f4420884f2a4e36945ee8f6d146e20fc4e3923f136244546ba904b2976469c9718b4f16ae2e847f08ea32242448c95e8f47201a2a6c93e8c4d1eae31dc5d08b4f04fe38f45428ac51d4e43f4a4d8ba91786390c89a93031c724864932949f1cca546470f914aaa0b2134424884f1082549c30285311ae23d74404884f1cee212498d950510964a247b68f811eae3e5c13f8d551c7a383470a849f1bde382c7188fe31dd2346470892690cae193c1ed8335102e206caa08e6b2aba1be4992514b97a2427e5da8bbc9f9b2d3ca4d8fcd292134de81785711a6d4f0e42593692786460404882e9213d3d263939548a63b1cc498e5079977a2f0472191351f9e2f4483c91eea8bb2de4a19954128b95066a5d8cdd25c550769818c772839556641f883d2906556477b53319db6040c998545d8ff651727a5d06123113feea1b8a4d1ff546364d88a4d221142168bc9452a2ff21240238305048e45fc4539084a42f4c6c2508809244641746b291e7242d504ea098fdd1091504ea09884ea9f34edc6755515a4ca390c98195149cf31a6c3a28ce31ead504ea098e790e52549c32894f9209a50ec8c691a31b023d2a73cce792832213497a884b1e7e3e747a44e79909650644268f9d25ea20248e788410c0a1ea42988eef1ae239e48a587b3259a22b473b884d1eba4c6ca8288090b02430c708864f0cae52cc6f78da11dd249749ef8f711eae41bc7cb955d066a4c9273bc5810932174c7f15325a2d6428a861c84d232e20242c091911c6214dc84c85730c4a127c3d890c2a6d72a6ca1a8a4d1ff5534e54294d29acb4c6c6b24f49839a074472e541385023d5aa0cc84f2832504c7a4904d0e521944a9394f926d64c946c08e7708aa452473d91a38d36353aa95d52b23455066a0c88410a6218143d48eef109616047a48f9d21ae0564780937f103a4ca43b094cb2819435e42085310c0a35c43d4884b21ae3a1c42086050b02188c25084d30e8a3f8c6f385fd203e154498d50d7907e435c420942b103a1d7c3b0916f267238547e392ad2545435e994942b90963db483792cd066e46ac75b5165a88250248b2942b2422536aa0cd419109d4ffe88a9443149a2952a0cc39720dd504e7c3906ea65316043f1881d265148fe4d8883d24fa2a6c91f4e7da86e29347fd536b9b2a4daaa0fcb5722523d1c9ee928d225e2f04a0f4e4185023902aacd55927793d2e7a590591cfa504c73b4f4d9c0a212c26492cf109e16047ab827f1e9a3db47ee88490e663e5c8378f872832181c9ff8d9b102e206c86b8e870ff638f481a8d871cf2117c8a491470aae))) (q (q (ReplayFast.packedGroup 6 0x469ca63914d080a31dc5628f7f288e389c6b090b71362136499c8ea91efa1924a5393571e8e2d8ca408d8116c626c44e3884f24fa2a6c52688412a4e2e8462687a9146e156c6fc8d9f22c241526fcd161169e41545ab8df916d645945d48bc31c8644d47e79379108240bc69b88071ebd4de65e88bb51779360653093c92202112491c8ba91786390c89a8fcf293e2ed45de934b17a22d3c6c08e1e9c4f28dc95f941f2066210430285311ae23a4c2a8922b138e3a54a5d91a7109e531c2028ac5288e3dfc8a68c7707f60ffc98d950500be16048068a9b149a549c5d0884b189a1ea498e8bdd1c9a177c30f86252a3e3b6c80f91e31c4e43c43a08ceb16c650442528f4726f250cc66f932f26e626c491f9101290248e48988ba91786390c7e7949f269652929bcc7fb26f1531e81988410c0a14c46b88e930aa24c6ca0f922b109e541402f884d149a549c4258f57298e3e5c5a78f9313622d8c82d8b63283e40cc420884d1eae3e5c7c989b1109e531c5a786050a6235c42a8931b24561604a938bdd0bc6374456292a320ce3854aaf505ba0b617b410b95571fd1416e2c08841109e549ca0f90330c0a14c46b88bdd158a42dc83384d92abf200caaf4e939082213ca82805f24fa403451b92bf1d462a6c88f8581109a2934a938ba11096507c62690330f5214c4302931d17ba3a4c867905b1b2e51ec8e889b1202e271c74f8ea9247e52ec7fc91cb22464d5c7a3937716c652049af83ff07f64534202951b18ee2b1494995131c9a189484d950b255a44c46d68bb5169e2f045ab8bd516d63f3c8b28fbaa6bf507c42086050b02474481987a90a62365c427950500be2134a93884b26be2d8c42788412a0a181481987a90a62416c80b9377283e16048e88d97219e017c4268a4d2a4e212c98e8e4d0c3e1894a8592ad21363adc5da8f4b27d23b6ca2881c1035e3c84743909729ae3f8a7a5c841109e549c5d09505146e18148198e930a62507ca3d89c7247e4afc4d88e9f297649f47548ff9239652045e08bd5201a3a8c54d911f22464d5c7a391310b0231346b88bdd158a4a4c26c8f4b169e2d5c5b5916517522ef45e88fcf1f3631da9afd04f1d7e085c76b903d28a24a8c71d8f2103824d7a7cdc8030d56557a9bbc05f05064dda6d6c84d060a09dc6d68e0b011a3e6c846953f023e047472382ad04823e8414b4f4b909e09dc7ab4f0190a221347808f6d1e95507ea0f8841109e207442888cb206618142988d710f521604a8286230942017c81a88091eba554c8f19216a06b507c2508623109e210440e88512a0a160480687452a4e2e844258a4d1042206c4658a37257e3a8c81986050a6235c43d4931d109a42247ab8fdd15363db47cb827f169e447c9608ac5206a3a742a8931b1a9e1c9c39989b128263a7c8848503297646dc8d39447257a3d1c74585812a4e212c2ad8ec102ae4bf42bf94a919bd3b067cb88510b021ea4298860520523adc70a91ad0c924154aa08ec128ae3ec2745ca61286e529c5ab8fe11d16526c87e8a8528694b064288ebf1c7a4b0479f5089909a42248d0541f907e208440d88cb2066210430285311ae24c742c0941f1eba53846b28e0d1c2a37bc24f93c70bc2465c72f907aa78f210441f884f2a4e212c9e38e5f103a53729e3d41f16c628dc95f89c71d2a52ec41f927d108218148198e9313623aa47fc87a90a62365c6b88f5d29c2232c2c0884f2a4e2e8440e8821247e472c9e388410c0a40cc3d485311b2e35c47ae931b1012160441088cb2a6a3f74a95849f268638c470886570c9e1b7492e870d21514f1ea4093c71042439a9e3cb4f16ae2dac5d092bf138e3a54a5d883f24fa3aa47fc8ea32242472c89194111e8e202463b8c4d17ba3594706849f1c624e14817944122622ea45e18e432606496c9e3926517a22ed45de51979012160402f884f10821ea429886051c623f8c7e995410baa16ac71d92fd23c6465c70886570c9e3d5c735876f1f2e09dc6f68df30eee337c90151e3908211248f14ce5a20248e2854c7032151507e41f8841109e549c4258a4d103a214441090330f522f747b691a116c6507c2f794c7158a2d3c8338ce51361507e427881d10a22104a93884b107e20847b691a116c628dc95f89c71d2a52ec8d38a9b0b024034751912100be2e8463b881b1196313481987a90a62181498e8bdd1d26433c6cb89b1247e3f74a719481169e448ca088b571e8e2daca0f883f24fa271c420884f2a4e2e845268821189a28dc30f85e721362b14898916517522f0c721930324b648649328bd1176a2ef2a0fd0351dae085ca288bb529aa40bca0f4ce5a5aa3392833cba1146e4afc4e38e9526ba52ec8d39447257a3d1c54d900d107e49f463b8c4d10823aa4a53948116ae2dac8b28ba91786390c89a930324b64864932949f150a39948bc883f24fa271c51b8841268a399487e923520cd365651b88411af24e8c880940ea343397c87591a09fd34ab472e8ceb20f638ec2528cff26bf3a1c7e951dd8ff64772745c821109e207483786230b022e844258c77189a2f745d48bc31c8644d49818bb524b648645de926517a22f245e5902f1c3e0b8c17585d100a652d471d8e8b1cb946de4208449236d440641f927d138e2a1488051a1a0c2382a819d1611091541641f87451c9654bc7a6cf4d2a09) (ReplayFast.packedGroup 6 0x397c9f2902923aa3adc0d1819f290a383c75e8091012e4e246978671209a3e0c95283ff07f64254303918b1d663524a379220a12b05cc0ba8091212a554485392809a5f3e4c6cd872922d642541c683ff07f635249e14f3590961a6c394952d00be4d1c72f8f351f2e4ee279acd9b0e423cd48789317205238fa9c4c4d31e6a4e226a4c30d1a9234bc6e4509582ea05cc84a4de19f2a3782a0fd1b925de21328dcd12d1ae240cc7f791b9283e213a8dcc83f0e8a4c7ca92952d1c9631dc5d08f4d109e271498386a90b0220fc26986ad0c4646e475094bb234e403452691191536447c9198a39294650dc8e59123094240043a28e4b230a2f742028ac52072529c62692bb1a564d5c4268f4725862ed45a78a3915362b14a328ff5294e26c46dc8b571fc252d483c85d11752514c8b84e4397422d8c91c8ba91786390c89a8fcf293e503c8d1909f176a2ef2a0fcd7100be507c4048e770b0251749c292f518ee2d8c93e8fef153644b4526923320662f7462692bb169e53145628f7f1f5235c489690332a0a3e4c7cb93b8aa0b2d8c6b8805f283e202473b858128ba4e148968f7f22522b14a828c2b25762d3c62692f518ee40cc93e8a9b149a48cc5ee89b1222a4ffca5d91a7288e4f74a6f913b200e54b4a9389c71472536c8af8b5924723f34a07913117562f0c721930324b63e349328bd1176a2ef289dcd7100be507c4048e770b0251749c28b63225a3dfc89492bb169e2b144d8911524664ffca5d91a7288e4f74a6f95051856313497a8c77201a2a6c5268bdd1742528489d84a129f2421c51c81a1033a44248f78a851bfe44c4a1a90fd2472503c5d4949f1786545289dcd7100be507c4048e770b0251749c28b6325762d3c56289b1222a48cc9ff94bb234e511c9ee8ba1294244b47bf912929be54146158c4d25ea31dc93e900d153629345ee89c7252e3feca5390d916d651045d48bc31c8644d4981925b1f1a4994a4f940f21fa2a14a1a4fa9a252212c5cf8fa9200e54b4a938f471362271c51c8ea1222a3feca6d915f29763fe48e59239281e3f845d49157227644c45e18bd724ca3a04748925b1de6456c5da9154a98b49dca6255059ae249dc7f795051ae24df48198d71225a017ca0f9467101253842c0931d0e8a134ca9284a10c463fd4695948725ce1ab47f19087216e361c97b87810eea17540d285031c5a37d4aa090c8a8cf271ca3394e10b023d747ca8e9326724c6c70a940d203e055c1a690f120523722a33ca3928ce3dfc56292bb169e4bd463b94e116c649f42c0900d153629349198bdd136244549ff94bb234e511ca0893dd221250dca5390d92482440491c8fcd21721a6c8039131230e4ce494185df23225354a078bab1786390c981925b150a401c626915917a249947488ef3176a441a85ccba1136235c4a3392bb169e3134a0f92f518ee40cca708b6324fa16048068a9b225a29349198bdd138e440491c8ba91786390c89a930324b642e499c92830bbe4644a6a8ddb281e527c54292652216526285ccd71283e4bd463b92bb169e2d8c8969033150a271c4d89467189a017c93e900d153629349198bdd1cca527c9328e911de64ee47cb827f1b3645ac85c858116ee35eca6a82992ab246446e892eaa8bb50e48c881a51c9a4f928c3d02b277543263d190c8a1732ed4883541f9fde35c493b95051fde35c4a0f8c77229a41d2a0fcd71283e4df44d8541f96c635c495d8b4f158a507c51c92bf1d4252ec8d3944727ba44b47bf92bd189a2134a33805f0b0229349199033263a2f748849437294e2d5c9208b6b2172134ca9684a1230e46145d08fe1176a41e45d4944129aa51744039182a17335c495d8b4f16ae313493e900d153644b4526923317ba271c88092391f9a42e48039131176a2f04a8e8bab150a399285cd2bb1f9a2d3c626927d24662e845d48bc31c8644d47e7949f150a3992a0fcd710b023fbc896903329f23e3ca0f8c77229a41d2a0fd527174244b47bf8d7125762d3c56289b1222a48cc9ff94bb234e511c95e8f47189a2134a338b6324fa403454d8a4d17ba271c94b8ffb294e3f845ab934317522f0c72191351f9e527ca0f91a3281e42e487e541fa3de507a7c7c58125aa3e3ca7254f989a6188c8d75343a57648cca4d90fd150a50d2a62c405298a09fc7ab5505880a531413f8f569e4b0f9c1118f24a83f44c45ee8bc31c863f3c5e88bb517793a4e2c08f5d1f2a46b499c94fca25b213c6b8882120e9534e5d094d31fc149fe5a78c7717ba2a14a1a90fd29363f3493f912d175538fe8788e3e9ae33fbc81988410c0a14c46b88e9329c2213ca0f95051eba017c915931b2672407c8789343043e53e29a1ca37257e507c81988410c0a14c46b88e931eba48ac4e38e952976213ca82927d29c2383496a89b11d523fe4751912126364ce480f8b630e861d049529343093e37bc02f8809201a4bd463b8a4d2a4e2e8462687a9263a2f7454d8e311fc6472c2e785d50b56448ca088f3d265e2a147a391011d1e48e4a408ba91786390c89a930324b6421c8f18e11205e193c3b79535176a30aca135087a10e3b6c71d8e4d1fa53a4e420884f2a4e212c74990892a093a4e4278a4d1082549c5d0941f189a40cc30285311ae228dc95f87a9263a2f7454d900d0b02541493e8e930aa248ac4e38e952976)) (q (ReplayFast.packedGroup 6 0x2a6c75192e3101220fc02f884f10a235c4961884b1836208462692cd21d23db48738b4f16c652dca8c91a31cee473c7ad919519b952de5b1883f00be35c4425884f104243a442890e7169e3db49668c4d201a271c9838a9b1d464b8c40492c31836506c73b91cf1eb651549cb8cdd946e09fc74a8f4d28fa52eca0c8cdd296e2b145ab9123257a537c52690db294630ac93f541f90423134a0f4cc7a60e52ec7fd8ff8a8e7398468a4da990122ed4a1091950932174c6d4947326354b8e41f884d25de29346268d71109a3cb461689c7260e20fc93e8851109e4b0c5ee8ba11096306c8b08849169e4b8c1658bb5198e37546988821080a3e3c7bf8ac5136243e494b906929763fe48e594a7257a3f847a38f9c9a6321448b08b4f138e20fc79292a302ae2a1475f92fd158a34c2663c84b10a24b8c5da82c9059635c44279161169e212454d89c7260e40347518a4d189a21347968c2d107e49f49618bdd1742306ca008cc702ae40f45428ebf25fa088c88b8ac5234e3a74a2392bd1e8e34c441083b5077e3e3ca7793fd1362546451b923f29b63f845ab949b27e32ea4a104d3197422a6c983900d1d463a7488b91a7288e4af47a38c4d1e5a212c83a906f1dde28dc1c98e95151e529c7f09133232644f48438ea52a523f2462293e726064804a55d4ab1c3634c2971cd71109e45845a788491536271c983900d1d462934626884d1e5a30b441f927d25862f745d0884b183649847a692e3158a375474e93f110423e3c4d890f9252e41a4a5d90632396529c95e8fe11e8e44c48c9913d210e38a4a948fc9188a4f9c9818bb524014fc6425885122c22d3c6268f2d260e2e8460d92cd20ea2ed451b8a851d2a445caa78ccf27e14b8e6b8884f22c22d3c424883f00be2a6c4e39307201a3a8c5268c4d109a3cb4616927d25862f745d0884b18363d345628e9d25c620847c789b121f24a5c83494bb20c6472ca5392bd1fc22d5c7a38b6316d62ed4a108ba9268628dc8b252e395364c1c8068ea310a245845a7884b1e9a2b1474e8c4d1e5a0f6c5d092cd20ea49d45da8a371cee2a1474a94a3272e445ca1a954f199e4b8c87e8fe116ae4af4a4d8f47175244cc5de91931fde50729f8d2e327e1498613f9260a8030b241658eb725d64a8c81483b5280253ba6dcca9b1546403441f927d138e51e454291a49e9b21442028f6d260150868998bbd23263fbca104e4b9f6e383a990c84b060a4c8287cce951cc243e27ced12f23264804a10d13d2606508267bc84d1ba60a8c83e81531c1e33dc8a2552da0fa054ca9652c390a2213c20191f29ca7307c77250659e7641929dac84b01220bb4797552d9c1e3c061739144a83f507c7525271a35a49c28c4d141231144b68968fc8a83f3f24a944dbf9b7e54a29ebd3d7222150a6a148ee4a06344447524ee5983643d49238fc92a523a947a9cf5322824b647968c2aa3732ef479acfc9261244b66229033983e43d2a78d4a1251a35f4a784e579cae3842698cbc9179647bc17582e31a61447e8998bbd2326447c89e9303221e4f9c7148c45227d39ce8c99303227a4f9c8c4d10f188a3a9489fcfc922213d165e88f449d233a4489f50619d2230da96cd2d9227d43d696c8c369fdf2f0c5eb5133978244ca88fcbc117ad3a8e751911ea233446488f51219d46448283fd1192241443e63a910ea22731d4889511198ea4442843cc77221d54a663b91109be31c5c6f88718a9bb2074a6e4e079c0e54a27b7cf6f210d349e69388409f733a547dc4e579cae2102860c3fd21814f061fd93c0a197432c42350ada15a213a94ecea925393a2626d8e889d533a7c75454f3a9e641fa8ddd39722bd3efe6ed91ef0ba23efa9a6c2ff269a46ea8fecc77201a2a6c751911f2976469c89291291e8e47f4a5093dd23962a145475443907e046c02992d6aa8f21346bc8d7d273a479caa351eba3d645126b8cd71109d43e687c9442a37746ec7054ee19af25102a86d49b175153ce40694f32a193c1e10f8f069ae335c477084031fdd46fe4288803237d3b866d28d709d9f21340ac883f1d9e067410f805f24ee3b8487a90612a6e3d3c8c4809723aa33ac739829f20d935c64278d7120663e5c9dc5033a06644b479a883f1ae246e498f885122f6549435486ad09a63b947269031283e3c0479a883f20664c7c42891b92a5a09441ae93b4aa5b35c48dc90331e6a20fc98f8851225a54942698ee50d5e54b44258d9b22d608847f88e531ae23cd441f874525863e747254e539c1e02447298f9d1e9a3dbc1fd93c305c23cba729c83f0e8a392a780cf011ca636e49b84ee59e6a20fc89690331dca35c48dc941f263e21448bd95250d5a3c047298e7526e320fc26987450b0220249b884a10c4650e481c90c720753c0641f87451c953b9679a883f0e8a46e47728f9d1c95507e6b891b920663cd441f931f10a245ec56289c524662934896952d1096549435686a918ee134c426815907d241fc87a8a85283e39341109031235a313495d8f0114722d3c1fd94a31bfe51d487f8f97281543fe9838a55288652ecaa7944717423f8488d94111e8e2f747c989b121fe390aa3ad47506ca481aa0fc83f0e8a39747ce8e4aa2f710148bd4f35909e46e410f912d1ae240cc79a8d712372087c8969033283e4bd4a70885127c643ac7f8934724ee) (q (ReplayFast.packedGroup 6 0x2d5c7a3913123263b7c7b384a505da437c85185d72572172454292db0ee23a9c61f90fd2a1a419270ec851109e52dc790883f0232387466c8cd719a2017c97192c3109640fc35782c924de3b6a81fd4b71e4221444278581107e046470e8cd919ae334402f92e32586212c1ed903f080a474470c827f047e47dc99d8d0905da49ec9a98de10d5a3d9aaa1d3b51ecd474641f93e50b023e54302926f0d5a1aa498d91ad1c2e4744a9f8e0b2052550a937c8090b0220fc302901f09b24d4ca9f927b25ae129432b86591c6238448d693390afa385c29391d5219d40fe41f805f1eb640fc13f8e029e4352dc66c900d138e4c1c54d8ea325c620242c0883f24fa21446b892c317ba18145d0884b1042458483791cf1eb62d3c7c38a371f2e3a54a5d91a7224a3c84726821721962b142a88553149a511c98d92bd1f163d1c39989b11d523eb47f08b5724de0b2c5da8ee518563cb49918a612422156c9398de320a949be42588211eb63e5c46585510aa64c6c9378cd9276a333c7b3865724213c864288d71109e45845a7900d138e4c1c54d8ea31042473c51b8e952976469c8928f5b04fe3e5c8378f87296e20fc02f92e324fa4b0c5ee8ba11096380c81f86af1f161c9c3998f2113622b1475494e3149a40f4a5392bd18563f845ab8f47176a3b9662688211baa387460d91332402464c9818ee527ce307c8a09309210e2ef4a0f8ba9188a524c7a893a3220140fe81f92cc9c07336466b8cd1107e380c83d54b7a01a4b8c4048581153620fc02f884f138e4c1c93e88511ae24b0c5ee86051742212c60d94b70d5e0b2c1648bb51cee51549cb91952646407c26d84d9099226c487c94bb234e51f472682172322432c5628ffb1efe46b45269447294e31348b08659252e4d5c5a78f471fc22d5c89991932006386c817912ca007306c5da913323262d3c5268a9b24fa2e8442590031fb254847858397146e536ca4d8b63175236a2a3ec9c7260e20fc93e94b70d5e4b0c5d0884f25c6214442582cb176a0b24404805f1cee4e5c6b891952646407c26489b121f252ec8d393530b022f7460d947d080a2b147fd8f7f288e529c5268fb727ca4d5c7a38c4d22c22d3c7f08b572266464c8018e1b2886439432b8d1ca8fb52dc35792c31742213c971885110960b2c5da82c9101220fc02f8e77272e4654991901f26a651542c0947d259243047bb8d410b8212947b08ceb023e04741888f6d20de3bbc7ad907b1c7a4944a44829f05324d8c79f8d5b21063af2a3eca9b138e20fc983927d176a4c8c80f84c9136243e4a5d91a710a24034a718d7122064d4c404805f158a3feca538c4d239e41ec51b8e1728fa4ce432c9442a8fb2d3c5ab900d138e4c1c54d8ea31d2a52ec8d39125257a3d1c7f0883f24fa2f745628a4d1f6e536c8f7949b24022ea49818b6328f934762528d1ca0072a6c93e885110960f6c5d08c1b23de383c90082452606400c96c8a37210e536c714949b2a522ea48dc5323a01a271c9838a9b1d4620fc93e88511ae22f7446588211fe631348b091cf1eb641ec7c38b4f146e3e5c74a871f29761c9c39991a713624f8489294e31d5236e495e8fe116ae3d1c9918217158a2934a6d949b17522ef47f793031ca62a1473253239ae2306c4289161169e40349838a9b1d4620848e78a371d2a52ec8d3912529c64af47a391332326313493e8f21158a293481e94db1856526c89e8ba9210e2ef4a0f8fef26453c8641091cf1036205c404858100be18147d585ef0bce3ddc9b194510b8252d479085d51b4551f65de940f1ca552de80692e31012160454d883f138e4c1c93e8d7125862f743028ba1183652dc7268217232247648658ac5272e46542a88553149a4c6c62691611a2a2d3ca5d935d234e511c95e8f47199e46bc6b09339136219647fd9297294e3f845ab947d1c3640bc8989193225951f65a78ac5101247649cb927d260e293468a8d6113623feca538b57174252ec8d394471fc24654a2a8b6316d651045d48da8a96f4b8c4048a9b107e017c42789c7260e49f44288d7125862f745d0884b183652dca3e840507fe0fec5628f8f1efe26c452690f9252e52ec8348db9234e472c9ab8f471a8e54648d18e7727ca39548ca81ad295628dca6d8b591b764d64898919316c648e45d4949526064b646269161210e2d3c714940f1e6a54a26a3c84f10a251f441f805f1ae2212c1ed8fb71c1e09148a28d471a72350ca818340a25b41945d4949321fa2a14a1a5065a92a4c0c96c90871c5254a47e48c4521ea307c9848bb5177936fe7148c2b1b7d36a65d09307149a34549ae94bb234e511c95e8f47153621444258c1b176a36a48998bbd1856464c7f79065260628dc96c94db210e503c71491552a52423c8964ccf90a245845a793071a2a31345ee8ba11096232c41092cd1eae473c6678f97146e3f845ab871f150a528c3999435136243f4732949b1752455c7f79303176a394e60d913322aa464c8478e529e6b455c79a5419a1ea491c7e495291ea638a29e8ce4b19b64f42a3ed4b725c6202454d883f00be213c4e3930724fa21446b892c317ba212c5d08c1b259a43a45da8e77220646545a78b63189a3db48e78f5b146e3e5c13f8e951f263d34a3e941913622b14a8b93571fc22d5c52690db1e8e2dac615916527e152de80689c7260e) (ReplayFast.packedGroup 6 0x2a6c7968c2d18365464a2a94db29262ea45b1940f22ae3fbc98193e7188a3f247808cd32452405c6ed913126124912780c84b21ee20fca778f01109a212c7878ddd1aba4e9c7b38e0e9e033c044268f2d185a20fc60d8d5d176a1b7414f911f094a543c08f901ca0330b8442d5245a326307c89e92452031405e7af9017211a3ba46e04f67aa1e0b7c8a24f019c1e3c047b34f8b907e46f440e884f1096213493086ab21ee017c95692eb1f1643c47338d0b023633dc12894829f173e2c7cb8f569f1720fc8de881d109e212c7208f8f109a1aac87b926100be4ab497590251f163b6c7db907b011a34fc8cd54b1a962375a921cbb5223d44fe89f8e28aa3321348de86ab1096207487b880314be54649cb92431ba639dc8a28d39031a41f28ded1bd22c221228ded1bd109e2144a979301109e46f442892c310964f6c35795251eae537492781551e7e134c31184a1039a400472e5301909e46f43a284d310a235c4961884b0c0a306c2c08623094254bc7b68f5b04fe4c048068a9b1ae221448de884f2a5e473c51b92bf1d463d6c13f8f9726962d3c7b68c4d0942188c2c08745258618145d0884b183629349608ac529f2432c74e8817103615442a9931b1f161c9c39989b11d3e4424a5d91a7288e4af47a391dd2a922024704926d28fe4b9c9979437294e2d5c7f0924b185647b4a208b6316d54c0698094bd10124cb2a5ec84b10a254bc52691cf146e2714a518e951eb609fc7cb8f6d0942188c2c0874509a654947c5932d0e4e3a1ca5e91dca6031abc35686a9260250ea925c783249547765d0885126962d3c8068a9b2a5e473c51b92bf1d463a74a5d91a7288e4af47a3881b102e31345ee884d185a3cb45da91dd1baa44bc8c9913d210e507c62293e72606534c90051dd909a3cb46168b4f10a254bc2508623201a160454d91dd2a8e50dca538b571b7649fa8eed39723ba4cba8ded1bd107e017c42892c310960f6c97190eb043e52dc69a8091012e4e5492f938919d602dc878901f0d5e1ab435491ad29fa19c46cd9021242a4bfa8ded34b109134d669a884b10a20f6c41f805f25c6087c8de8e5d03a23bc269ac85110960b243578d71109e20fc97190eb296e2ed410f805f138e4c1c93e92c317ba2e8460d8d3520423edc6158eb720524bac8e4939d1c7e45cc9338a37203e2d3c8f7941b1d2a1324a5d89b122423aa47fc9125189a45745629447257a3d1c8979193227a421c71495291f9231149f39303240252845b193dca96f397ca6e52e3907e017c42792e3138e4c1c93e8d7125862f743028ba110962a6c2c08809201a52dc87887410e862d8c66f8e77232a04647fb8f8f1efe29344d890f9252e41a4a5d8ff9239636e4a0894811e8e415c7268211044643548c891af203a4e143878705176a12946868c4d22c23f8c5a785cf16ae2daca208ba9211e30f461f8faf1ea238d41bb84491c561eb4a0b92811c4a404a82bcba119be52dc878883f232a04647fb8f7f138e4c1c93e92c31f1e26c487c94bb149a4a5c8348ff9239650447a38b63109e36e4a4092e31012017c73b87430e8223948068581153635c45ee860519d6342c9f284a526a638c47f18bb52aaa31348b09385169e2d5c5b594411752423c7a88e35089215f43d6873120ae3ff42d493b92791389615b8e24a32b4b8c404883f00be213c66f8e7716c640342c08a9b138e4c1c93e8d7125862f745d09455272e46545da902f1c9a085c8c88d611efe29344d89129189a458468a929720d23d1c5a78cc723963eb4a408b571d5e423a817cbb525c635c4404883f00be213ca5b8cdf1cee46549cb945516c643c480689c7260e2a6c751858124fa4b0c5ee8ba119d612947188a4d266a34547cb827729763e4c5a791a71362449494b90692252472c6dc8f4729022d5c5b5944117523134847cba11096306c8998bbd2842464c7f78c2b26064b648438e292a523f2462290f5183e4c24847902f1bb645547c28d9499bf52dc5b187430e8243c480689c7260e2a6c75192e31012160441f805f109e35c49618bdd0c0a2e8460d88210e1a1c0c6268e7722c241bc8e78b4f1f0e28dc74a94bb234e449466f8cd91baa04647fb8ac5288e293495e93dd29463d1ca78913123263c84726919126da4e1470e94371f5a2d5c5b59441175252549818bb528513c8641f8dd5104235c47ad827f189a205c404858100be306c6758e03094a2ed481e8fe3240230ac2e7930327ce38d496c8f2099bf35c497194b721e21c343819161169e40344e3930715363a8c41091cf146e3a54a5d91a7224a41bc7c38809107e017c73b8c4d16c61d0c3a092c317ba2e84a2a939722523d1c66f8217158a2934a2394a327ba50dca508fad16ae2daca208ba91ca5337e4048e77102e232c2c0860519d612947188fe31ede39742ea95411c76337c90590131fa611242f08e11219e388432285270b4e37bc8704e1d94c248442ad8de89e433114843941e9ca7085c5628b4f17422a14a1a90fd281e455c7f79303176a394aa5bd00d25c620242c08a9b138e4c1c41f927d10a235c49618bdd10960f6c3028ba1183652dc6688cd719b2375404881191e4238747268217219646bc6b08ac51f2a3dfc2a88a4d09b226c47be931b267231348b090f9252e4094a7a8659169e52ec8348a37234e472c7d692bd1fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x40a499a4e21907e388432b8d8a9dfb20fc2f685e322ee3bf425293a8a46348c472b546ba2622ea48c9949522ae44f4981946aa9631aac40e84d929613e2e7c5884d25de20fa7c5c84d107e017c8de858f103a200c7c58fab21ee04647b092a7094a17947718ebea1ef20fc02f91bd1006213c7c58e770d56212c40e90f7109a3b9c0ee883f042e35c47d5805f0d5620743028ed71db64f4440e8ce919e24a9c2649162a7a34f447c3840b107e085c6b88fab24264f4472592b3070238847178e3f23c6407c70885ed28a13b9e427884d237a1aac4258d71103a43dc7738b4f107e017c4018f8b1cee4e5ca2a90c1042e3eac80689c7260e2a6c75192c91c822ed48e794051dde28dc5ee8f931d2a4f844d894bb286e469c8e59125257a3134426883f00be4ab4a0094789c83213c7c58d71109a46f496486ab1096207487b8ee7169e20fc02f88031cee4e5ca2a90c1042e3eac80689c7260e2a6c751927d24c239045ee8f93136243e4a5d91a7224a31347b691cf1dde28dc7548bb523964af47929479907e49f44e38ea91546017c6b88a4d1db64414a3c8b571b76352c5e48bcb29560b9c18894829e4b20fc10b8f251c7a41140fc83e5241a4b441868ff69f1746f46b8884d1e5a30b442789c7260e20fc93e881d1742306c5628a4d1efe3e2c7ac8dd522060be48a68bdd1f1e26c487c929720d23134a5d8ff92396529c9ab8f4726962d3c7f09131232644f48878e2922223f2462293e726062ed490051039eb237547c591bd103a3dfc5268ac51ae221347968c2d109e163c4e39307107e49f43028ba11096306c8818b4f1c06393478d8c4d1eda47cc7c08bb513622f7487c929720d252ec7fc91cb294e4af47f08f47226248048c9930327ce4c9c8c44e03907e017c9568e03199a41ea7accf8b237a20747bf8a4d158a1aac4258d7121ee403454d884d1e5a30b441f884f138e4c1c93e8ba118363b9c5a78f5905f245345ee8f8f136243e494b9069189a52ec7fc91cb294e4af47f08b571e8e2ed488f8ba9292643f454291a49eb3213c42691bd0d56212c6b8881d21ee3b9c5a78f8b1efe2934562880315363cb4616883f00be163c4e3930724fa18145d08c1b1cee4e5c68a94bb234e511c95e8f471eb2393478d8c4d1eda41d48f98f81176a26c451b8bdd22be536c7f08b5729262ea4993911e9eb32e848de881d1efe213c42686ab109635c487b8ee7169e2b144e39307149a20fc02f880324fa3e2c73b93971a2a52ec8d39447257a3d1c6628a9b1e5a30b460d92ad1db63d6472a8cf1146e4ddca2d8eb71d7250dc5da8bdd1f1e529c4d88fe116ae31348fa4f59909a017c72e8e3b1f6e200c73b86ab103a43dc2c786051c1e4acc9098e211c5e478c70891e71eb241eca2885c91fc634142ef95571c454c9e1e28eb707764c9a8fad4db23ea447a7c5d1bd10062134427858f1db220fc355881d0c0a212c9308f8b229a4e9ca8c8cd119ae336408c934b25ae39347e390d5209e13642a891ad1efa37746ec954321e21d0c382901d241612946a152d7907e017c355881d0c0a4ab497592a72a7e4b5c26c90291c1637747819270aa3346f42c78803109e3e2c8a68c4d103a3dfc5268ac50d56212c6b890f7201a21347968c2d107e017c4e3930724fa18145d08c1b1dce2d3c73b951928aa3454a5d91a7288e4af47a394ef1c9a3f1c78d89b11cfa529c7f08b57204a1c4c5b18bdd16d651045d48bb5223d4096401914d274e207441f8fc709b2393482791ad1bb215447be8f1b13624354a2a884d0d56212c87b8ee7189a29345628a9b1e5a30b45d08c1b204a510c08d901717ba2d8c5b5944117522ed488f5443a52e21344258ee7169e3cb4616883f00be49f44e38ba11836510c140830f0e160a84905825128964a12a21cbdd176a447c5d4949321fa2a148d254efa37a163c401884f229a4e9c6b8884b109a498440e8f950d5643dc41f805f0c0a4ab476d92eb29de33a472a9443035e4a9c6ee84d9235a433c7064d43aa82171aaa1c84b204a550a80bc05f05020c3c986870b1e06482c80b9284a19f149c86754ef80be3edc4268e5d109653bc70793d1069245146a195029f1746f4355884b103a43dc4018ed9107e163c3028f8b1c9a3f1c86a8e6d1eb23e5c78090f10e861c148b28119203a129468485c7257240628b2cd71109e20fc02f884d237a1aac425881d21ee3c04878949d174218147c59075146e271c7208f8f13622b145268a9b24fa39b45a790f9252e41a4a538b5716c62dac8b28ba91f8e1c143a193072976469c8e58fe10b1e39347ac8f971f020e4c26c904f235a3bbc626880323b2088c86a8f7f26ae3d1c5ee8c2d1db2306ca8c945529b6503c8ab8fef26064f9c914884d1e5a30b45d0884b02a62ed497e913322aa52ac8c98f4522b548a675e8e0f203a386c2528dc50b8e3844aa086452ab94066aa0920aa93b45141288d430545456e8ad913d29393c0641f91bd1f16213c7ac8f971f020e4c777822304221aac40e884b204a3c040488f2f05d24062780c605107e46f47c58d71109a213c2c78e4d1eb23e5c42586ab103a4094562927d138e39047c789b121f2293494b9069294e39b45a78b5717424c1ca5d91a723963f847c0839320ea28dc7e384d9209e46b46628eef189a200c8ec90d504223dfc9ab8f4717ba) (ReplayFast.packedGroup 6 0x17c04893952712410c05b92eb1b363adc11f92fe9b733e2c420884b22fe3cec2c088091b72134c3a286230942521c97390011c76213c1cb8e5d1fe640e47c588411b72188c26984a12002213c79d88091ede06846b88ff30b024b9c71d8e5d27160e5c3a2884b22fe49dc75f810328ca4ee480d94bf263e45ac4288f2f1ded40e68e7901b03ca40e49154d33858a34ca6dcca9b1f1628e495f900d1d463cec40485811082212c6b8917f24662e8460d883f138e49f402f8e952976469c6dc881d0d56463c427839727163e0c7df8c4d26964ee48e7901b26fa2d3c8a68bdd13624f8489292f329d63aa43b287630fbe1f748e5933928222d8c8bb92f11e8e4f746f8926d28fe52848989193255e42746688ef5201e529c86c8a4d16d6536ca20940f1752455ca4a94b926124b6460f910f21ea491c89f52af84fe212c81492eb011a4abc75e8d3d048a0a8c69d945e9be3160438b8df11d96381caaa84a51f564ea26dccf8b14724afc4e38e952976469c41f927d1082212c6b8917f17422144427839724ee47347c18ff31f2626c49f08ea9239636e47978c4d26964ee49ea91cf169e09fc1ff8fe12302344426d935310963e2c420883f19a221446b891cd22fe3e4c9c58ef706022f7460d8f3b101216047df8ba114724afc4e38e952976469c93e89b11d52472c54d900d1d46448c9f08db926ae3d1c5a78fe12262464c5ab93c100be48cc526910129362ea4a4a93032a52212c0488cd110a235c47c58841239a45fc7c989b114724f8441f927d138e3aa46dc8ba1257e3a54a5d91a723963f849c58ebd15364034751912326ae3d1c5ee8f3b101216047968d0b1b0a2ed498d8b631c2e423c81491b31c9a54faa94cc2b27ce45048438e292a523f246228f630422067c76d4d1199a22e847c58a39257e271c74a94bb234e20fc93e88511ae221048e6884b22fe3e4c4d88ea923962a6c8068ea322464f846dc93571e8e2f749e083db0b023cec9198c1b1b3655548b587270e623bd405a92eb1a2205041df8d33176a46ac3a18c2b1c6a50845268ce5175146064278d711f1621044288397107e49dc79793b904fe4e2c75e884b07b6017c79d88091c1e460484e948b25d60a647b584a51edd3cbe42583db108233648f5909d1d6d3446425809110820e5c41f805f1a223cbc11f8d0d05d20b848ea814120e24da4188822319d53fce41091cea3d7212c12291ea9e773cec3a284d31ae221347968c2d1f1628e495f884124662e844258c1b22fe213c1cb8c4d2696406c83690751fe62d3c5ee931f26fa09fc41086af13623d349c18e9f158a2a6ca5d935d201a42845269447176a442495e94371e8e529c7f08a85284250d45d490fd2471344e42580911a264aba6a8cd5122893cee7c58a39257e271c74a94bb224220fc6b8884d1e5a30b442092331742212c60d8f3b103a163c02f919d19a2334c66a92490082068408d8b4f109e0e5c93b8f071a4e41c49748a9b234e2a14562945b1f3e05048069125151e50d4a2394a7269a43f495e8fe116ae2f74a4d8f47175231346648bb5223d467641f8f8b1082212c6b8917f109a3cec2c786ab103a28e495f89c71d2a52ec93e8ba1109e0e5c7c28f83233a33648868119189a4d2c80d906d26fa33245a78bdd29ea09fc4d890f11d522d8c7fb8ff9158a545ca23941127ba3d1c685935325d6366c0ab87311f7a200ca1e4d0b907e046466c839700be3bdc685901d06120c041088223012a51a46ac543d8bfe1d0c7c58841109635c48bf884d1e76163c355881d1e5a30b45d08c1b20921f74a19943d29422d5c5b5944117522ed488f4ef599ae3bd279dc83f109a3e2c420884b1ae221441ed884f072e4f0493b8f3b19a2522c02081a1213a0ad415c90771d6e543c93090e91de24bac8ea83ff19fe47a48a790809e7721344258d711f16210441f8851109e3e141cb8f3b1ef23eac10b90ed29f654fc8144f79909635c47c58841107e21444278397176a28e495f89c71d2a52ec93e917f1ef23e0c8e68f9313623aa47fc8bdd24662e8460d8ac52a2e511ca088f47189a3b3c8de5509a302542470751bd96c64afc74a94bb13623aa47fc9447109a3cb461694a7290250845d48ea9294e2a6c91c8a4d29b53e2e7c58605237a20749a58849263e47ec7ba4f8b9f16213c4248277072a41b27c5c83f237a163c40e86051096213c02f8f8b2702422c7ca8fab24be54cc41f86ab103a385487593171bae136c8bb5533aa66101497987650ec64ce48bb8d8aaa6720fc02f953327d13e562c7881d0c0a422c41f805f1f2a52c48bb953319d6025c04c9334a70346f4355884b103a35c42c78f8b231e1ffc41f805f109e4e047bf8fab042e4304a618e771dae3bf471092310816101420092f30ec64ce48bb92a7203e520c71f83811d6948c641f805f042e3b6c30291cf1f023e1c9184f7fa37a3e2c5268a9b0d56212c40e8d710b1e463c3ff883f00be213c76c927d138e2e8460d8ac51f2a3dfca588fc7235e45dcaaa8e771f6e31349a5951f0c4a33ac5a784a51c623f8c9bd93851bb637bc8a691cf1eae47cc7c7883f00be4ab4675907b016a3404a4e94829f1f28dc7cb8bdd1f1e37c46158e951f4e26c45b1932f1c6a50dc6dc94db198e44a4a0791cb1fc22d5ca4d8f4728d537be6eb94eb0b5637ba6c5d533266b)) (q (ReplayFast.packedGroup 6 0x3e047c393b31b564d548fc88429b5736ac7008e109b674f5442350bba46a42ec7cb933d1ead42ee41e8849246a3fbc3e2883f27e647ec4235169907a12148b490bb108636cc8784fa3907a212491a933d1f453fbe4218845246a213c7f7933d108e525c41f883d10921ccc420844b0c2e4b248fc821726aa4a547c08f87276638047088dcf1b863c1484c5497908a20f44248841246a4cf4a4b884b27d64b249ec4fefa7aa211a92ac39720dd51662c3880128b2495291ad2351086213c4238405107a21247f7873328363e5c7708fef28363e5c41e88490e6612fc6cd4ee1907e47e49aa8d9aa837213c91a8847080a3d5a91ac845107a3fbc42788491f263e5c33790b51ead3b16a3b9302a16b20f496a85810992181c202940b21693a2641e8733108e181c2258e891e323b127f7c84f0502100c7ab4f19907a11fc78c50efa2ae43baa3bd4771fdd45e65da91329e0b017c7828eda9f9728dc4208b4f10923f2ca079179246a5352a84d075109d336e97091ce99af335c66d9508a61b213c986937ca99f1aac40194cea63f12fc98f9175108e4b84a0d54ffa9fe3b8476853cb8e8a1aac9e54fa3909e4fac9ec8f971ead4b869708fa2a83750147ad88e71f2e4fca90dd21b109d3ebe61e8c3f1f5e506c1bb81272271418617d91f29e47445c8905131975244c26b6cd6f1ada131c7ff4d739ae6166c791521ba0523d6a898cbbd226153fea7f93bfa26639cc9df921b24014ebe41e84c3275d44e6094885aa2634c0c60d9131261244e48305189a61251347ed91889ce339c473c8e1e9fb73cb47ed50619836307c83092471f9244447a98eb09da344cc5d093bf1ce62ea490094412346387a9dfcbb522662ef47f78e72a1a721442c38ceca79b214435593cc99db2144355880319d936be2e98daf21a5477e428880323bd4eb642888032759477e34f9048a37f4444758529d907e271c93e929ca07b085c81e5239946e528c91c91bf23be43f29e2c847036a4f129ebd193175244f4a20910f234635e47148e1f27ad4d96aa09364a8e751cc74f52a39f16211c9518405109d4a8e95190e710914a8e7c58847254606e49df884ea5474a8c4048ed109423d347c58847109e50142028f5b1eda1d1434d8729250e488c13f8e3d273614e47424f4d9e9a4a8c7c5884f26b63b44423840510961abc16482cb24d63d5c4238405050640a471e8e171b1a47e47e94f4da5463e2c427935b10123b442508847080a212c7ad828304fe3d3471e86ab1fae3a1472682170a723f4a911c6a9244549ae76884a11f16211c44280b926a61d1495186af059249ac7268edc9fa712843a2922324f249ae404926b1fa54a8e7c588472546101442752a39f16211c9518fd7042e2714768874522fa1a6c6d28f571f2e3f7442487290e3e4d4c7288a371d2a3d940ff8b4f17ba41bc6269307041e08641099007176a4fb44018e8721ba2e7c1e983311c9e2d8c8fe53ed909e2134777917d200e2ed48068f8b108e4a8c7eb82131536085c4e293071d462b1c7ee8b4f1d3a3b443a2869b1b4a3d5c7cb88490e521c7c9a98a85222e469ca2392bd1ca228dc74a8a8f294e2d5c6dd9241225e21047b281ff27da26c45ee906f1f0e3134107821909423a149b394cf1b8a38ec78790230b0e41f41ad832b16c646c47278c1b16d6464ca208a4d224e39947e2517d9f16211c951884b22fa0b2c7eb82130d5e3b442508e871d0a4c4c71d8f0f20fa41bc67a8329214945f67c5884725463f5c107821904263b44250884b0e8a21341ed917d1d0e41041f28e850d56161c9268e3b25f23c3c70d907d24ea0d6494052a39f16211c0df81c12545371672684a126ce48bc97c8dc5206e3ed293ac84b109a0f6c93a9313299e3c3c9da8dd32a593b2635f86c31d9237b29adc84703724efa97cd2f926b543c641f82171e8649ec878932a9da320fc7c588470172211c10b884f1da210148fc81c1254546fe91c944121fa384ca6a520d97922f2c17182eb24193e2e7c5869b109e46fc3a28ce32a9946fe7c591bf138e4c1c4278f8b2a4e28e474a94bb224220fc42092771ae248cc702882100be2d8c626927d200e1a6c9ea93b90806453495d937d158a09fc8158ce317ba2d3c4d8935321e23a747548cc7289e472ca53941127ba2d5c9208a85201a2d3c5628ea9294e2d5c74a8cc723964f7460d936b21fa526c7e6946122622eac8c994952606506460f9309176a2ef2a0ccc1b283146fe428881d237d51868068a9b28c13e2e7c58a39257e21045d0884b1ae2306c8bf8db91e76134c3a2884f072e3fcc7c1901b07b650548bd91cd278234cc9c58ac517ba4c7c7c98d9b27b647ac6ea8d45012244344d8916b07fe4c8497f91db150a3a7c6898bb5169e08fc17091172236553c97593c3288e27147e192bd253a30f47a393cf225e3f848c9920126064b6462693b9210e4e0c6df538b909e3e2c420884b1ae20e5c7c18ff327163cec3a284d31b720f6c69991eb1fe2383a80dc8512036447279dcdb91f1621044258d711e7620fc02f884f072e4e2c93b8ff31f063d3c41f821f00be45fc04b938919d645dc428941527293d3e7a78f2f10a253b4355858f0ec61d949dc901b26fa463c99c9557213a4bc49574f4f9f162104427938b1b723d3c41f821f00be54dc0aa902927714e561ed883f043e) (ReplayFast.packedGroup 6 0x42ce42181591d7d40260db9290a0a342b4828504990a2200c2c39048a1f343e44214f29890a174c24c8f29201214448594ed590a21f8c8b78ed4a0a32114424883d20a212247bd884108963e649708f17109d4b867cc885125c2414442287e51e6e4a248ef4f999ef62124828884510823e648e28f37108e07040df921aa38b214441e884920a221147bd8841238a185c2258f811bfa4ebc2638f871bbd3dee7bd930d10793dee42788471ef610348e74f7b9e6e211c944884520a23dec0e081bf205210147ab4f7b90a21f948ef5051909e211479b9289109220f48288f7b108e42d4420844b23e6100c99e8f1729ce11fc2a88da6a3e741447bd90b523e620f442384c910921ccc79b8f5b1f2e493c7c9906f109220f4420844b108a181c79b92891f0e4ecc6f48e0123ce370c6e385e1296942d6424883d1ef6211c82891cf08064cf47c9866f1f2e42d44224f7ba0a23cdc44d81c1037e40a47ab5051908a3cdc9448849107a214482887330d563dec7c1905110a21aac41e88490e66211495588410896185c78c90b725c248f46b6883f25de213285bcf831e6e06dc0da921a9ef7211c264881d0c0e210c7bd90b721264b3c7448840a5573cdc7c181b5036e40a49dd4f83a0a221443558845109220f496a8f83108e132440e86072556369c6de92929f072d3c54d89af222a21148068ea31f0628dc74f94bb1d06449442090512176271c41e92d510a21aac4248ba11e6e29348848fb923964af47a38edb25c2434c0f58d6d18362b1ca538e729db72e845a78a9b135e4454422900d1d463e0c51b8e9f29763a0c89290512176271c420883d149a44247dc91cb257a3d1c421883f042e017c76d8ed71e6e3afc68c92d510a21aac5ee8849256235b4aa2881d189a486c5638a851a0633fca5390e5176a2d5c7f08b6323de2dac900923922614ac65d08b4f153626bc88a8845201a3a8c7c18a371d3e52ec741912520a242ec4e38841107a29348848fb923964af47a3883f1dae3cdc75f8d190c2e2124225885110061aac3998bdd251221346168f2d25924ac45638c4d2436529c6818b571fc245a45da9179277e2d8c60d8b6b24c6376a7c1d051108a20f4424839725aa214435587331f064ac4871906f098e4b8477d93cca427470c9095051850221444228f372512212441e9051099220743039405216e39346e59061269d4146a028846a093214482490509ed32144355880325c23da46764f37909e20f479b84c9246a214440e8849108a1aac7ff8f37246a20f4428884909921ccc3559075107a48d44288f37109221142648733103a1aac7fe8dcb107e21048fd93189fff424c7ff4dcb90a220746e5923d279647ec6bb940b29d1387e70f9200a63321442c79319202a51147b98f131c3221346e89027233d3cde79b8844a09323ac8244f379e6e48d442886ab107a212439988471086526c9aa88470e66438aa4dc8410c2e112c78c949b280a20fc9778e5f109a35b497091f90196486a9aac84310a21aac4239355097e131c261883f00be4dfc8fc884d25c2375a871c84f072e438c99991cf25c2366a739c84d1e5a30b46268b4f280a2f745b18e729e6f48d442390bb138e3cdc5638b4f153626bc88a900d1d463a7441e92d510a21aac4248843149a51cca5d91a7288e4af466d8841146e3b648848fb9294e2d5c6dd92411fda2b1c91a88472176271c41e88491e6e336c4208a37135e29348848fb9294e445442194732976469ca238b4f16ae36ec54d900d1d463a7495e924110a2200c2c392d50d564d54263884f189a50148fc954b17ba4b848698dd7183621346168b631e5a2ed49eb4feda38a3fb4626940517ba2d8c6908843109e211ca028217207a3ffc9708eff019641ea690c84d1856551460d8d6d25c220646908bb529fd35b64288d6d1bad3ffe42092d510a21aac39993cd1ffa3ffc7818dbd25c9336e423885125aa1aac66d93cd1df650146b650bb90a220f4a4d88489e6f48d442888030b0e1aac41e88490e66211c41f8745109e3cdc85d883d107e495c42350bb9082185c22590bb20ba3e92a4dd405263d495e3a28851109e3cdc8e7554b907a1a8c3f291c52a96495a83ad07527764b847fe4e73976a4f5a921cea915454f5e5d08b571fc22dac8bc93d7248553fe9ee8ba116ae3f84a7f53bfa26626bc41e93bf1ce6526c90090fd17922f2c6ea8e711e4e44126edd3851bb651045d49201177a4c0c71c9188a4af12fc92b8e98a1a721443f190d2aa8b21443f195449cff4c2473f90eea9ff2daca7f52359092211491a933d20be3fbc40e884f27d620f4303937d10964b3479f82cb1eae3fcc81488411f02112c296880d1f464a7c41f85e91cbe3d7a9bec84f107a3e649be8840a7d7213c40e933d27d6212c7cc925510813fbe422905f246a3fbc42788cb107a21243998607267a4df4420844b1eae3e5c7c08f871e0937a66f48daa9fdf213c91a8281267a3d5a82fd05f1fde48d46d9933d108e4f5441f8f1501964312782d3b31b554f5641e931f1091417e8fd88469b6748d47f78845109220f46d987c10f8e4cf482f93d5108d417e4208617089614b485d883f1ebf3e047c38f5f20be39347828842a177174425085c5198a370a6d9cdb31f2e48d499e8f569b6748d4422883d10921ccc6d988410896185c42790bb267a))) (q (q (ReplayFast.packedGroup 6 0x2d3c95e8b63198a10349fa8ba1150a37f2662ca3716c63e2c5639119138a4c1c74a94bb1d06511c9ae934b109a42b45a792bd10823cb460d883f0e8a4a8c42888030d56533c5da8587185a4b246628a851bfa2e847a087e5245e3b22a51c9c5146e528ca1193cf108220fc5428daf1c26512487e9091177a51dc9818e391d4a4c2473f8bc91cca3924a1f5423938a28dc74a8841284635fa7abc8510b0e3da47ab504990a21aac8244e13938a28dca518e1328694d2e9a58849109e0e5413b906ca697213c88c8f8b269620fc95194051eb61034428917509a221443559175099e375a7adc84f25423d6ca76c1b5036e40a29a5d34b150a4a8c88c883f10925014a76884f081a473c9519545280a2f745a78f8b158e44644e2883f149a43e48d39447201a2a6c79891e5279e398c428945910924c7c4d88a37294650d487e8cef281253345d0909128ee4c0c60d930726ba4af4a019193109e103481890ef201a2a6c41f9459138a293451b94a3286a43f45a78b631f96503c6be9374a9db214435594ed1ade1d8c9cf54cd90a21aac4008587299a1ca48e393a11da535fe4e28e951afe20faa1ac9c5107e50d484291a4a233446442780b91f16085c9e2929b036e06d46b653c5a2c244649e290b310994f1651b93c5169e21249518f7b1742403442894ed0eb2306c3b28763149a213c7c59119150a41fc5638e9d218202e410b927d00be3b5c859940520f64edc5da8c2b17ba4e7c96a840124f62d8c4e3940713624f8488a8e371f5e4a74a2393cf1d894f1688c80b91f16213c20693c5042e3f5c0db921aa2334d2c88c92a310a2161c7c5921d25763e2c424884f22324a8c4288587243a10347bd8ced23864f3435580b9042e4a6c98283fd080207f46b7876325aa4e7c9de80b9042e213c76b8ebf27ca4ee468c90291a0e3544a9f52bba576213288cd34b176a29348068a9b22323e2c5638b4f1d3a212451b8841254621442c38803042e213c76b8ebf280a2f747d98ba10fca401c7bd94cd19da2064a478fd7244e3d6c9648f871a324824542902916c653547228e152252469ca2393dd29be478476a8ed31836213461691931e5a45b49f389b126063a7c75592009f672ed451b92a310a21aac5268f8b158e3ecc8248c1b1cd24a8c42886ab1f66412460d93cd16c650145da8849146e403454d8a4d24fa3e2c5638d6f25aa1d8c4d8939f1d3e51cc4e38e832486511c9e79481150a28dc4e39243279e50145ee8b4f108244848c9934521fa3f2c84891571cfe51dc67c944c9cd321346168f2d150a2d8ca02900d153644645a78e9d1c8a37f48d38e689d5747947558ce0a3c321243948ed9088a3a348f086c926c93ece5b19405109e3afc5da8a4d201a2a6c88c8f8b158e2d3c74e8841254621444248ed9146e161c3558217081a20647eb92271eb634645428f97205239140468d07234e511c95e8fb3169e29348068a9b22323e2c5638e9d109e02e410b840d150a39148d39447257a3f5c75f8d191eb640a467f922703f64a8c428881916c6501476b805f176a21248608a372a8a306c72d92a32a8a306c7c58fd7109e34647ad902919fe489c9a88e3b27ca017c5da884110a23b642c38803149a2b1c86d83471dde3f54a55939d19a2336408c953f022e1284a67830d0b8a0bb477c885aa73b2f748068a9b22323a745428e45234e511c95e9539232628dc95f884110a2161c9ce921324024c0c8189309177a50b491b93cf23ca345474f8a6121e64e5c79489b09cb730ac72d8dfd1e6630f461f83ef06ee0de487d8ebd1faa3d8c08b4fb3909a30b4796906f1bfa306c8298fb3066a0cc43b5954125fe482a7b1c30d1ec55136427944d206630ac7968e909adb40a49dc52d590a21aac96a8d6c99a7213c7c5840d20f54aee95d884903fa334a829c8511006414a83dc0b9042e3f5c9e281b720f5334e427840d23f62144355805f0172085c6698d991f2e522c7c28cd901220464a7a8d850e8a3d0aa45c0b90236522c9de8299247a3d0a6fed00d15362f745a7884910a24afc88b91a7288e3b149e791e51d2a37f474f4ec5909e4f74a4092371e8e3b148c991a31af2387c9f34dfd93624c7c4e35213a9422d8c9ee4f859ed233b47c29212a27b480489e50e790a2161c7b490e6a2db185c3968489254621443f2884f22da37f4873906f259221247c393b308963bb48f094711b3a548a762d403232650b476293e7a7ce4b64899513da27a443a818d0332061443e887930321623ac2748ce91226744cc88991bea0633a948188f2d18554506984903320615136a269141221e444471450319d2240c2752d44d2282443c7529111a22244cca888fdb245942c68589110a063443c8999030a1634f9c8994fdb9fb6306a83fce4520fd51cea3990b0a1f33cc4858546da8da41ca88ad11521f252eca1b8e611d5142466779090a8072ed4a015121a22a43e4a5d91211d524494a2392bd2a723d1c5e48bcb1baa3f8437f91ba9adf21446b78d72a8e74454a3988429e63210c9838f30aa23311ca885113988a444a899cc452a21443e626910ea807500c8994f479e8e44caa6fd4df225d3aa67548ff8a86f50dc7fc5409a8125242669ccd319ad36be6d788449ddf3bbc42751a5a34a210a70fce1f26053ca62bf8f28a0a721442c390529ef721443f2858723bd) (ReplayFast.packedGroup 4 0x50cca50527d907e271c93e916d244e3a544d8920923ca3a9c839938521fa4a34a0790912402455c9819140aa9f213461594cd107e271c10b92271d2a07fc0fd92092a9e3aec9c294471c364af45b1953919a63e0402f8f7727ba464c90f94a12a8248042e285c92606129471193e724f60c44763535381724d4c6d8883ea69750149a58ea3254621442c3884f1f163da47ab94ed25414d2e751884f1f164d2c0fe93ef27764024814534ba2c24d2c426884f223220fc3a292a310a21aac7518159094253cc1ae835f240e0d6440189c5260e28dc74a93911f162b1c5a78e9d109252ec4208f2d18362f74616931f1eb62ed4989905d136210342008f0f24223a5c7548f7b22ea4e34a238ba126a6071c95e9291241a2a14a9c946d23263f8489e5009817e4022751cea322c22122751d00d223227149838a9b1d464a8c428858717ba213c9a58c2d107e3e2c5638bb5299e1aac401874520ba3a0c3f18f6921ce41247ab9053169e3e5c3af8761291e3a749f9927913621c7c5268f4121f23cc48d39447257a2a148f293cf1fc23d1c1cb94a29d074a8c4289119107e1d144278f8b1d060e5ca849333081a4f349a092b51df53a0e7c58ac7223227149838a371d2a52ec741944726ba4d2c4268f2d18364a8c4288803176a161c616884f215a)) (q (ReplayFast.packedGroup 3 0x41bc96495091bca37b4aae88411d1a174429792251bee3b648b78ed5241e1e7478e5161a2c2501495188510b0e4d2c42587e519da21249a5884b0e524a8c42886a317ba2d3c60d8a850b0e1f945cf884f1f162b1c40191df200e42ac40a881925924d4c8e78a37257e2ed488b8f231d3a553c96491cf146e210460d8f8b1e5a3d6c95188512696212c3f288490d4642ac5a78f8b158e2a1495f8f231d3a445c5da900717ba161c8068b9f1536469ca238b63257a4f74a9c919324fa2ed442887e50b0e477c40c8815275a401c40187290d462f744278745299a533c989871f185a1bb46ee927927ce36dc981923b2402) (q (ReplayFast.packedGroup 1 0x21248d4884b0d461f948e093f710921ca432888510d46161c3f2884f20de103496590470ed219c494c8d8320b141be42788510fca212439486510b0e) (ReplayFast.packedGroup 0 0x211482891fb108e3e2c42151fb908647ec8b092a321ce4a8c428934b22c2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008804000008040000000000000004024004080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008804000008040000000000000004024004080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008804000008040000000000000004024004080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 86, 98, 101, 110, 174, 183, 206, 215, 219, 234] 0x40008804000008040000000000000004024004080000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
