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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3cc738e3)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe7dc8250)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14685c)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x122894)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13766727e)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1035ff260)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1736df2a0)) (leaf 0x15222414809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xc157b2f4)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12964b276)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf75e725a)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x14b866)) (leaf 0x2023f46e8bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xdd5b3364)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x141e7c4f6)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x10e615428)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x18c7112ae)) (leaf 0x2023f44087d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 20 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(prev h 12 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xb8569236)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x121e3c272)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xeedd63aa)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1576a7290)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x124898)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13be704de)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10960b414)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x154878)) (leaf 0x13e26c0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc8589310)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13165b27a)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x12f8ae)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x10f18d) (leaf 0x1686c929a)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1448d8)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x113e2043e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x17627c4d81b) (leaf 0x17a2ec568ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 39 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 52 5 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 28 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11de34270)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xeb5cf252)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x152e9e28e)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x123896)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x139e6c280)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x105e04406)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x152874)) (leaf 0xba1540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xc4d82302)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12d653278)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xfb5ef25c)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x14c868)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe05b924c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x10a16d) (leaf 0x144e82502)) (leaf 0x3dc3f8780ef1d43385706e))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11161b268)) (leaf 0x1e636c698c3)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x2bf)) (leaf 0x14227c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 4 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 39 3 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 42 4 (by decide))⟩,(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(start h 7 (by decide))⟩,(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbd5732e4)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x102151) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12c828)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14a8e4)) (leaf 0x1fa3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdb5af24a)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13f677282)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x10c611266)) (leaf 0x10e1d1)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x185703604)) (leaf 0x1722dc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x121812)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13466127c)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1005f93f0)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x11518f) (leaf 0x16ced229c)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1288a0)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x149e8c516)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1368bc)) (leaf 0x1be3646b897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1ba36c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(bitC h 39 0 0 (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(inc h 53 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11be3026e)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x15069928c)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd1d9c336)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x131832)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x176ee62a2)) (leaf 0x13a2340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xc357f23c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13c8c8)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf95eb25a)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x161ebc296)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xdf5b724c)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x142e7e4fa)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x110619268)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x2b7)) (leaf 0x17a2d44e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 5 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(start h 3 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xba56d236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x13a844)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xf0dda256)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd95ab248)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13de74282)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x10a60d418)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x15587a)) (leaf 0x7e0dc17827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xca58d240)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13365f27c)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xff5f725e)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14e86c)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xe3dc037e)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x148e8a512)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xb6565234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11fe38270)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xed5d3254)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x148860)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xd5da4246)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13ae6e4da)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x132834)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x153876)) (leaf 0x4207c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xc6d8623e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xfc5f13e0)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x1656c3584)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x12781e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x145e84506)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x13583a)) (leaf 0x1ba3646a895)) (.fork (leaf 0x1b627c4d893) (leaf 0x1f636c5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 39 5 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 42 6 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xbf57723a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13b846)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf4de2258)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x13623445883) (leaf 0x15e6b5294)) (leaf 0x1f63cc6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xdc5b1360)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x140e7a284)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x10d613424)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x188f0a2ac)) (leaf 0xea1cc2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xce595242)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13f8ce)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1025fd260)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1706d929e)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe6dc6250)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x117e2826c)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1ee3cc6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 19 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(prev h 12 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 41 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 29 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xb155b2b4)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x129822)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x14f69728c)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd159b244)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x137e6827e)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x103e00260)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x151872)) (leaf 0x7a0b40e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x11e88c)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12a64d276)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xf85e925a)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb296)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12689c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14267d4f8)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1348b8)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x2b3)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 20 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 5 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(start h 1 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xb956b236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x122e3e272)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12b8a6)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x149862)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xd85a9248)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1418d2)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x109e0c416)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x1816fb2a8)) (leaf 0x14227c1081f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x120890)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13e8cc)) (leaf 0x2023846e8d9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xfedf625e)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1696cb29a)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xe35bf37c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x148689510)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x114621440)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1b62ec4d893) (leaf 0x17a2ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 32 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xb5563234)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11ee36270)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x12a8a4)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x153ea028e)) (leaf 0x10e1f5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd4da2246)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13a66d4d8)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x106e06262)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x17a6ed2a4)) (leaf 0x7e0dc0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x11f88e)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xfbdf025c)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x164ec2298)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe0dba24c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x145683504)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x111e1c268)) (leaf 0x1aa34c62895)) (.fork (leaf 0x1b62744d81b) (leaf 0x17e2ec4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 46 6 (by decide))⟩,(bitC h 57 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 42 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x11d80a)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xe615429843) (leaf 0x126645274)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xf3de0258)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x15deb4294)) (leaf 0x1fe3ec798db)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xdbdb035e)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x142854)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x10ce12422)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x1568fc)) (leaf 0xba15426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xcd593242)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x134e6227c)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1308b0)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x14224447889) (leaf 0x16f6d729e)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe65c5250)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14be9028a)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11762726c)) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1ba36c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 8 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x138840)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xea5cd252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x14785e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xd2d9e33a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee1a433827) (leaf 0x140850)) (leaf 0x1d239c53867))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x105603262)) (leaf 0x19a32c6288d)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x1776e72a2)) (leaf 0x7e0bc0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xc3d802fe)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12c651278)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12e8ac)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x1626bd296)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xdfdb824c)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x144681286)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x110e1a268)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x2bb)) (leaf 0x1ea3545a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(inc h 24 3 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xbc5712e0)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x124e42274)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf1ddc256)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x13224444809) (leaf 0x15b6af292)) (leaf 0x2023e46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12581a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13e675282)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x10ae0e41a)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x184f022aa)) (leaf 0xee1cc1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xcb58f240)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x133e6027c)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xffdf825e)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x10d18f) (leaf 0x16bed029c)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xe45c1380)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x14968b514)) (leaf 0x1e638c69873))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x115623444)) (leaf 0x1b235c69897)) (.fork (leaf 0x1422744a81d) (leaf 0x1ba354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 124 [128, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 7 6 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 53 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11b806)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1398c2)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xee5d5254)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x104a07) (leaf 0x1566a5290)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xd65a5348)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x13b66f4dc)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x17def42a6)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xc758730c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x104159) (leaf 0x13065927a)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xfcdf23e2)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x165ec4586)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x146685508)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11361f26a)) (leaf 0x1b23544a855)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1ea3945a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 47 4 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 39 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(prev h 42 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xc05792f0)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x128649276)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf5de4258)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x19623445883) (leaf 0x15eeb6294)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0xdcdb2362)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14167b4f4)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10de14426)) (leaf 0x1e636c6a8d3)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x1578fe)) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xcf597242)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x136e6627e)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x102dfe260)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1508f0)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe75c7250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14d69328a)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 19 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 7 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(prev h 12 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 41 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 8 7 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xe7dc838e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x1468dc)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd0d9a244)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1376674cc)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1035ff3fc)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x173ee02a0)) (leaf 0x19222424809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11e80c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x129e4c276)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf7de825a)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x14b8e6)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x12681c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x14267d284)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x134838)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x18ff1862e)) (leaf 0x2023fc4087f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 20 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xb8d6a236)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12263d272)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12b826)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x157ea8290)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xd7da8248)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x141852)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x109e0c264)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1548f8)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x120810)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13e84c)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xfe5f525e)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x168eca29a)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xe35bf24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x148689288)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x11462126a)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xb4d62234)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11e635270)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x12a824)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x15369f28e)) (leaf 0x3e83f07c0f51e43505a074)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd45a1246)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13a66d280)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x106605262)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x1528f4)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11f80e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12de54278)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xfb5ef3dc)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14c8e8)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x10c16d) (leaf 0x145683286)) (leaf 0x1161ef))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11161b434)) (leaf 0x1e636c69893)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x63e)) (leaf 0x1ba36c4e89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 5 (by decide))⟩,(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(finish h)⟩,(cycle h [77, 78, 109, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xbdd742e6)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x125e44274)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12c8a8)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x19226444809) (leaf 0x15d6b3294)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xdbdb024a)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x13f6774ec)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x10ce12266)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x15687c)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x121892)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1346614c0)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x130830)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x14f86e)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xe5dc4250)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14585a)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x116e2626c)) (leaf 0x1be35c63897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1b235c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 12 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 40 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xb2d5e2ba)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xe9dcc252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x150e9a28c)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd259d338)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1386694d0)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1318b2)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x176ee65ca)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xc357f2fc)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12be50278)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12e82c)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x161ebc576)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xdf5b736c)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x143856)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x110619430)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x2b9)) (leaf 0x1ba3544e895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(start h 4 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbbd702de)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13a8c4)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xf15db256)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x15aeae292)) (leaf 0x2023e4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd9dac248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13de744e6)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10ae0e264)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x1558fa)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xcad8e240)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f4bc)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xff5f73ec)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14e8ec)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xe45c124e)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x14968b288)) (leaf 0x1f63cc59873))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x11562326a)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1422744d895) (leaf 0x1f63cc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xb6d66234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x139842)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xeddd4254)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x102a03) (leaf 0x1488e0)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13b66f280)) (leaf 0x1ce31c53867))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1328b4)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x1538f6)) (leaf 0x7a0ec0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc758723e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x12fe5827a)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xfcdf225c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x165ec4298)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x146685286)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1358ba)) (leaf 0x1ba3646a855)) (.fork (leaf 0x17627c4d88b) (leaf 0x1da394568a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 39 6 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 42 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xbfd782ee)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb215422815) (leaf 0x13b8c6)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf55e3258)) (leaf 0x2023045e8b9)) (.fork (.fork (leaf 0x15623445883) (leaf 0x15e6b5568)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xdcdb224a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14167b284)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x10de14266)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x15787e)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xced96242)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13666527e)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1025fd3f8)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x14224446889) (leaf 0x150870)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe6dc638a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0x11862926c)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1f63cc6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 4 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 19 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 41 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xb1d5c2b6)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14fe9828c)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xd1d9c244)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x103e003fe)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x1518f2)) (leaf 0xba1340e80d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13c848)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf8dea25a)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x1616bb574)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xdedb624c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x142e7e284)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x109145) (leaf 0x10fe18268)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x2b5)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 20 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(prev h 50 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 13 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 4 (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(start h 2 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xb9d6c236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12363f272)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xf05d9256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x159eac292)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd8daa248)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13d673282)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10a60d264)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8)) (leaf 0x15a29416825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xc9d8c240)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x132e5e27c)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xfedf63ea)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb594)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xe3dc024e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x148e8a288)) (leaf 0x1f63cc71873))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x114e2226a)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1ea3cc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 32 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 40 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 7 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xb5d64234)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x11f637270)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xecdd2254)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x1546a128e)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xd55a3246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13ae6e280)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x107607262)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x17aeee2a4)) (leaf 0x13e25c0f817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xc658523e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13d8ca)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xfbdf03de)) (leaf 0x1ca31461845)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3298)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xe0dba372)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x145e84286)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x111e1c436)) (leaf 0x1aa34c4a855)) (.fork (leaf 0x17627c4d893) (leaf 0x1be36c4f89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 39 5 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 42 6 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11d88a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe615429813) (leaf 0x126e46274)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xf45e1258)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x15deb4566)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xdc5b124a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1428d4)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10d613266)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x1887092ac)) (leaf 0xda1ac2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xcdd94242)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x134e624c2)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x101dfc260)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x16224447889) (leaf 0x16fed829e)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xe65c5388)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14c69128a)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11762744c)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1be36c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 5 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 8 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 29 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11a804)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1388c0)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xeadce252)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1478de)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x123816)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1408d0)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x10a13d) (leaf 0x105e04262)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1776e75cc)) (leaf 0xbe13c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xc4581300)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12ce52278)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xfadee25c)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd578)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xdfdb836e)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x144e82286)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x110e1a432)) (leaf 0x1e635c69893)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x2bd)) (leaf 0x1ee35c5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 4 (by decide)),(inc h 24 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(start h 6 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xbcd722e2)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x125643274)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xf25dd256)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14a864)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12589a)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13ee76282)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x133836)) (leaf 0x3a03c0700d119c32048050)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x1857032aa)) (leaf 0xf61cc1d833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xcbd9031e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x133e604be)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xffdf83ee)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x11018f) (leaf 0x16c6d129c)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x128820)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x149e8c288)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x13683c)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1da394668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 7 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 53 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xb7d68236)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12163b272)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xee5d53a8)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x156ea6290)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x124818)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13be70280)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10960b264)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x17e6f52a6)) (leaf 0x7e0ec0f81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xc7d8830e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x130e5a27a)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12f82e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14d8ea)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x144858)) (leaf 0x1ea3cc71873))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x113e2026a)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1ee39c5b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 39 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 28 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x128e4a276)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x12d82a)) (leaf 0x2023045c8b1)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x15eeb656a)) (leaf 0x110a1f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0xdd5b324a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x141e7c284)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x10e615266)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x18bf102ae)) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x122814)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x102dfe3fa)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x172ede2a0)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xe75c738c)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14d693524)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0x13783e)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x14227c4d897) (leaf 0x1ea3cc728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 49 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(inc h 12 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 41 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 44 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8741118cee9b1b2f0c5e94d3d9a7a289a6c5cd3d1449362669e8a229b0f34f45104d859a7a287a689cd131279360e689893a9b03344c49c4d7f9a2624da6becd131269347e68f892e9af7347c4964d799a3e24aa6bbcd1f125135d668f89269a2334444884d739a22243a6b8cd11121935be688890a9adb34444844d6b9a6a24026b4cd1d1151359e68e88a69acb34744524d639a3a228a6b0cd29110d348e69188769abf348c43a4d259a4a21a268ccd2510cd34be42c8d2f1a32212a6aecd2f108d356e3a7836a9ab31d3c1b44d578e9e0d9a6aac74b06bd354e3a681d49aa31d240e14d4f8e9207026a6c74901e1352e3a680749a93158c3b04d478ec2156c35486849a8b156c35485829a8733d41c785bf070d350606387529a7f28e42b68a3a9a7b286c67c8a1c9a77137c27084e309ca33c42d285a90ee534e609387569a6f01a40314bf58eba080c5fa820a9a2b21fc4408d0f87321d62688c90519ee241a68fc923124a346e3ab810308a61d8a68bc9130f4e2452689c93119fe24ca690c3d3013a1d6a699c8f111de230c3d188c49a5b236405a88da9a6b34d447588d911b6349c69a8d2b1a3a23ac6968899115222ec69a8d1d1a5223ac69688ed11a2234c46188c5116e229c69988969a4f22b43d088ae9a5b236c46c888f0f2e224269acd351a5a34744558d2b113a349c4468d2310fa34846898d171a36347c6888d0f17a22f3c4064d0f9a1e206a688cd111051347e68f88329a37346c4204d179a2e2142689cd1310c13486690886e9a5b34746958d291a46349445f88c1115a22bc45488991136223c448888910ee21a46968d191a2a21244258845107231a441b4d2d90b2214c42a80bb1a5934d668e8d2b1a52235446b88c3118a34c445d88a9113634ce443887f0f262202698c8c5118622b43ce88ae9a5f34bc41a8cf3106d34be68a88389a5b10043a94d1d913e33f44504d2b9a52349c4454d299a5234ac68e8d191a2a216c42e88551092212c422883918ce20da695cd2510d534a669188789a4f349c6928d2110d9349e691887a9a4b218c67d88649a4721c467a88729a43344c68e885e9a27345c689884e9a2f346c68b883e9a37347c68d88309a3f347c6908bcf179a202a690cd0f1031347e68888269a3b344c68c884c9a27345c689883c9a2f346c68b882e9a37346c68e8bcd1796202268ecd0f102d346e68888249a33344c68a883a9a27345c689882c9a2f345c68c8bcb1792201a68ccd0f1029345e68888229a2b344c4158d151a2e2f1c5e288029a2f343c4084d159a22207a689cd131a2a2f245e388049a2b343c4094d13904234463a6881c9a1f1d244074d0d80121f0c0054d0b80121f040054d0980121efc0054d0780121ef40054d0580121eec0054d0380121ecc0054d01800a1e0c0034cff800a1e040034cfd800a1dfc0034cfb800a1df40034cf980021dec0014cf780021de40014cf580021ddc0014cf380021dd40014cf18e9e1d2c3b74cef8e9a1d243b64ced8e961d3c3b54ceb8e921d343b44ce98e8a002a673c74100153396396800a99c71cac0054ce18db2002a66fc6d70015337636a800a99b7199c0054cd98cca002a66bc581000d33562bf800699a715f40034cd18af6001a667c579000d33362bb8006999715d40034cc98ae6001a663c571000d33162b780069987152c0014cc18a92000a65fc547000532f62a280029977150c0014cb98a7e002a65bc53d001532d629d800a996714e40054cb188ca001a657c463000d32b623080069957117c0034ca988ba001a653c45b000d329622c80069947115c0034ca188aa001a64fc4390005327621b8002993710d40014c998866000a64bc431000532561df800699270ef40034c918776001a647c3b9000d32361db800699170ed40034c898766001a643c385000532161c1800699070e040034c8186fe001a63fc37d000d31f61bd800698f70de40034c7986ee001a63bc375000d31d61b9800698e70d0c0014c718682000a637c33f000531b619e800298d70cec0014c698672000a633c3370005319600383350009318e00383330009318600383310009317e003832f00093176003832d0009316e001832b0001316600183290001315e00183270001315600183250001314e00183230001314618f8008989f0c240044c4d860e0022625c3050011312616d8008988f0b640044c4585ae0022621c2d5001131061448008987f0a1c0044c3d850a002261dc283001130e60f48004986f079c0024c3583ca0012619c1e3000930c60f08004985f077c0024c2d83ba0012615c1db000930a60ec8004984f06d40004c2583660002611c1b1000130860d78008983f06b40044c1d8356002260dc10d000930660858004982f04240024c15820e0012609c105000930460748000981f02040024c0d80fe0012605c07d0009302603d8004980f01e40024c0580c20002601c05f0001300602e800097ff016c0004bfd80b200025fdc05700012fe602a800097ef01440024bf5809e00125f9c04d00092fc6025800497df01240024bed808e00125f5c02300012fa60028021000d2f9e002801f000d2f96002801d000d2f8e002801b000d2f860028019000d2f7e0028017000d2f76000801500052f6e000801300052f66000801100052f5e000800f00052f56000800d0005) (q (ReplayFast.packedGroup 6 0x358c7408d151abe346474c8d5d10861e244224ee19a4623647678751118a232476f8e9c9a4f230c4648d271d393b7e456808d115d3b7656f8e2f15c138f63ad851b1c793b6e08f87549db307cc0fb8cea9daf1d5c07e8d389dab18943f8862a9baf375c3b04ed381921d4a74cce9910ad348e69188e29d1b3a345cb4ed19d1a2e52767cd2311c9345668a88829d033a044494ecd8ebe157c32685e09d97165c3ae4ec98eb2138c2604ec7951a08945474ec59386139c4e24ec395be182c5704ec1938613a44e24ebf9ad6196c20280c49d7b19643a94ebb8c8238dc313858719d93ae672c81f50c4d3ade6808cee9d6b28046b589fe9d6727444e187b113893ac63a880a90f32029a757c3df0a013ab6080829c9d57082c3c382069d53304469c4ea7825a1d5a752cd6b0a5a1d5c3a980431a713a8e07f87569d430aec3db82b49d3f181c30187729b4f369c3b34d2f869e16526b5cd6b1a5e069c3ab4d2f8a661d4a6b5c75b033e14dc3a94d2d8eb606147114d3182a605446754d1d875e101a695c2530c161d7a694c2990ec534d667983449acf1d6426287dd098135a622084bc9a23113c27084d49a3f16fc2dd8cec9a272a341168a8e9a2f18a43fa86249d373a6c68b8d131a3e35cc4908d111ad2359c69a8d291a56347448088ef120622b46988d2d115e22b447888ef10fe220404f83eb0ea134b6443889b1a5a22bc45688f111de223c44880b307fe1d4a696c8a9112e229c45e88d11a5a239a6b3cd67116e35ac69988cc9ad335ac6998d6911a223a469a89029a2f24fc4a44e9b92ba256c74d894b1a2e253274dcd73123a35ec6c18d25927e251a6b9cd731a4a348c4748e9b1ad2234a692c8ff1a46238c46c88db11fa23c43d288ee9a473a6c46788cd1a623a766b288b29d3735946b388b89acb359474d8e9d1a46349474c8d2e9d3b34544424e9b9d02225274cc75710aa01144294e97941a340c5074e95948e34045244e9394aa396452b4e91961e196c5864e8f9d1e1d845b586cb16d13a3e3ae8e8f0ec22da43668b6a9d1f1d545b482cd16d53a363b08b931cce2e426b0cbb31a162ed2745cbbb1a1a2ef26b4cd67117a35a47408d2b1131359e6b38e8b1a2a3582745ce81112d345643f8759110234546e087509a7f28ec51c8d3f03a61d8a744c7590e0a3a1e22484bc9d0b03ec099812c9d071d5c09b80391b653a0644783b1112139fe47788f1085e10a46784e7d8eba161c320834d0b29304e3ab8127182604a273dc75d0c821d741ab85850b2933163b08ccb198a19fa73cc75d0b2e16741aa8cc519e139de3ac84490eb21c1429184c29ceb0e442634e7389861d62738cb51054e2d4a737c5df0ebd39b625d87589cd71d741668bf49cd3363c677803b042d399e38887589ccb10546784e638e0619a437e4e6185820b143b84ce78a2a144c28c87510eaa00c40554cb787f21d4266dccdb196e339c3b94e5f811e02446754e5d85860b1c3b84e5b8b4616b46784e5983f21d92644c753081632242034e579b1e081272ac5e10ebd394e34087609ca310ac21687729c9f1aac35386a50d5233c421284270ee539365a886ad16a5392e31687d90c5d39260fc82b89c8f0aec3b24e45819a33c46808d989c872ad42ed8ab69c83123c24987729c7f1d5c10b8db30426049c6158c1319dd37362e98dcc9c7b1d6c23484b10a0538ee25584a91c7316146764e378ba216143134e358796174c3134e338eb614b425685069c63146c2814e2f8c26183c6784e2d8f5204aa715c979131d38a606587529c4f17a43af4e258c021f3c2ff4e2382ee1d6a6fdcdfb0ea9388621f843a9c3f0ad43b24e1d856a1d9270dcb7b1a0e2df270ccb5116a61abc3588cf09c2f06840664e15819a1d4a709c7530f2a031a708cab1158d383e58c8d05163538165ce8e049c1b157c3b04e0b8ea6066c0634e098f720bca703c75b07a21ce42834df59bea2e9a702cdf51749380e35386a50ee538061e283f49bff1d746688cd50b2537f62b087609bbb32446ee4dfb995a32a423f4ddd9bba33c2650cca10ea937e61e083869aa31d743b085611aa137763ae8ddd19a6164a6fbc3d10e7218aa6eecc911bb937d65d08d09174537be6f7875299433284651847e9be712cc2588cec9bcb173c6f24df18a0a1fac2854def880e1f442044ded9a3605646de4deb87960fca6f4c3131bb21d6a6f3c75b029637426f2c5cd19d9378e09787569aa7354c6f0c56d0ec5377e64a8cf09bbb333c6784ddb99ae33c26ecc7510a36370a6ebc55f0e061a026eac1790eb536566ca875e9ba7154c2ca4dd182ea1d6a6e7c5d3095e0f2c1c34dcd8ba233b26e5cd09061536f62568dbc9b930bc43b34dc79a12095c1854dc58aa216526e1c7510c820f441f94d4b8762352a6e0c06d07361d7a6dfc757020234e26cec1f11b3933262fb8cc90bf936f639084d09b77040414b4db98e0e1bd26dbc5690bed36d60be87af02f136ce09487569b631cc438086cf0e8536be3b386fb0ff61bda6d6c6730cea33b26d5c75b062605440ba4da987ee1d426d3c30105d9369632a86570ee536863028da09b4718e431987729b2b36542f28da18c1233c26cfc3fb0ea136760f78cea9b370c0418184d69b33033c0688cee9b2f16d42dc8cec9b2b1d7c2f08ccf0bc9364e11b823519d536462d9862a9b1f) (ReplayFast.packedGroup 6 0x3eac4b54d3f92a225aa75acfab12c93eee4a889649f7f3ef47df8ae49f7b3ee47de8ad09f733ee47dd8abc9f733a4c7dc8aaa9d273a4c75a8a949d273a4c69f8a7e9d273a4c6c38d811b0a28c2749ce9314d5361e7d98d871f6e27da7d9cfb31f6a27827d9cfb11f66272a7d8cfad1f6226d27d6cfad1f5e26827d6cd6d1f5a26426b6cd751ada25ea6bacfab1aea259a69bccf517b2364c69b4fab9afa3eac4a94df98b9e0e2c67a84a7075637e26f6c3b11ad637b27ffc5211a161924367870d0e853ff633183709ff71cfc1b74ff98e7a1c527fbc73d0b613fd60d480f29d1b0a040e34d61850201da747c31d04b9359618d82309ae735cc6b24e819ae6237c7408e8f11ed35f66b98d7d1ac2238270dce1b1d193f0e70d8fc29d233a447e14ff3969e2d727f8cb4d16b93fbe5a78b5a9fdb2d345ad4feb965a2cfa7f4cb2d16793f9e57e8d189fcb2b745784fe395b62bc27f0cadd15dd3f7e56d8aee9fbb2ac45644fdb95662b1a7ecca89153d3f5e5458aa09fab35bc53a4d3d93d634f27e9c9ed1a793f464e089d49f9f26fc4ea4fcd9382275a7e5c99713553a6e74d89869f933a6c4c24d6591be35f26b9cd731aca22d26b9c8b1119536365d58d8c9ae32ea46c64d7b97562eba6c1cba9175d3f1e7e3896e9a4b3f1c4b64e9b9f8e3a6c4b84d7f9afe25527e3cfc71a4a360c6bd8d711ae6247a7e3cd7f12b13f166bf89569b1b2eb46c64df5973e37d2746cb8f1d193f0e5c68e8c9da32e2c7684fc197123b4270dcb671c353a465b28e1a9d332d8c74c4d5d96c2357268ccb0b1a31357e5848d5e9c1f2c1c7078e911625383e7078b1e9f7f2b347decab91f772a9c7dcca911d6b29ec69fce9314cd35be51b8d6e9aef28d46bb4d79946635e274aca2f1b013a4e6c28e931d2a28b469f8a3c9d2b3a545254e939d26296269ec9fd1a79362e4fd8d8a9b1327e46c44e9793ea361a6c2cfb71b0a3a5c4f98eb514053a5e74b8a109f6f27747dac9c71f6726c47d8c99d1f5f26347d6c9771adb258c6bacfab129d35f647a8e809f573a3c7d58d7d1aea245c4798d6c9f5724fc4a04e8f91ba358645888c69ac721146b14e8b9086358a6c6cd8d1d1635845dc4e8b9d162f026c6cd8d1d1e35845db4e8f9d162efa70dce1b16f23a3c5b84e1b9c362e0a74cce9916ee3a3c5b74e999c362e026aecd5d16ea3a3c5b64d5d9c362dfa68ccd191d222c5a68cce0f1645357e6af8e911629357e7078b209a2b34547488b109a2b383c58e4d6f9ade345469f8a449a2b3a545294d6f9d2629826bbcd771ade34fc5214d6f9d2a29426bbce9314bd35e66bc8d771a7e29026bbce95149d35e67498a5c9b0336046bc8d3f147d35e674a8a4c9b033a4c52d4d3d9a7a360475a8a0a9b033a5c50c4d8b9b16360475a8a089b033a5c50b4d899b12360475a8a069b033a5c50a4d879b0e360475a8a049b033a5c5094d7f9afe36046b8891b1af135fe49f89449d033a046bf8d771ade2462740c93f1285358e6b18e811a2a357c68c8d5d1d313ea622687589f4f0d6476787509f4b2c0c5808fa5160209cc5814fa58c7a1d7a7d1c66104fe1d4a722c3af0ea60ec41d38e449f4333dc07e80ea9c9f33d4042807300c5388667b8e209cc7398c3b34e518d4a1a9c7288e4e9b9f33d46e74d459a0235126ffc7670e0a19bc37a4d2799a21d7466a8d271bfd3e7e75087649a870f942508d429f3b189c3eb862e9f371d6426287cd0985384e7098e289be337c43ad4f9999fa020a7cbc2f30ecd3e5617687669f270bd43b34f91852e1d8a7c7c4c10eb13e3625f87589f1713143ac4d039a0615027c4c4870ea93e1e11f875e9f0b33e42a64f839a0e1b6a7c0c6830ec13dfe34f87629efb1a843b14f7b9a121cba7bccd010b053dde34e87629eeb1a8c3b14f73815a1d427b8c3f30ea13dbe1f887509edb0fd43a84f6b8a0e1d6a7b4c5030eb53d9e2f3875e9ecb178c3af4f6399f206da7b0c59d0eb93d7e2cd875c9ebb33dc0754f5b847a1d7a7acc2410ebd3d5e121875e9eab091c3af4f539a0a0a2a7a8c2450ebd3d3e67f84669e9b33d40314f4b814e1d427a4c0b10ea13d1e05487509e8b02ac3a84f43815e1d427a0c2030eb93cfe67980249e7b04ac3ab4f3b853e1d8a79cc29d0ec53cde14d87629e6b04943aa4f3382421d52798ccfb00a53cbe09187549e5b0aec3b24f2b85721d92794c2b70ec93c9e67b843a9e4b082c3ae4f2384121d72790c2050eb93c7e15e87649e3b1a143b04f1b8d0e1d8278cc4830ea93c5e23f87549e2b12143aa4f138b261d72788c4810ea93c3e34487609e1b16543ae4f0b9a161d0a784c5990eb93c1e37b87669e0b1bec3b34d0d9a1a1d1a781c6f30ecd3c06284875a9dff12f43ac4efd8cfe1d8277dc6fd0ecd3be637c87669def1bd43b34ef5818a1d4a779c0c30ea53bc617787669ddf05ec3ad4db59b6a1d6a776c40d0ea53bae67a83869dd3101c3a94ee7881e1d4a772c50b0eb53b8e282875a9dbf14043ad4ee19a1a0c8274ec2a305521dc2693c7f10b313b3e01a80330eba0d743aa4d719ae23b3c47c88fb11e223bc6998d271d9e23e469988ef11e223ec20d875311b6237c4648e9d115a34844574d278ea2035c3a988d911be232474e8d23915a0f8c4574ecf9d9e348c46d88d91a4e348c46c8ee11d9e3b7c74e88cb1162))) (q (ReplayFast.packedGroup 6 0x1d5c3aa894d215e35fc4b4897c9fcf2dcc83f50cba1963f9a68acb25219634526aecb731ab9383e8658e0e9f8b358c7e24e97a1123a5a6bcd0891af135de8448d769fab42247ea4d259ac6349289ccd631afd3eae84f8d631f553f1e6b18fc69f73427c8448d631f722b3a6c2cd63213e36127d8cd63213e3ec27ded09f2112358c7de4e93a13e358c8448e9315513ad684f8d631d693ece6b1909f1f6535b66b1909f1ad935d66b1909f1ae935f66b1909f1af935ce6b1909f1ae53eb66b1909f1f5a26e27e5cfc91f95401e6b19089213e401a748cb731d21386e5b98e1a9f872dcc7e14e9996e63a627f5cb251fd53fa65928fe89abf432c6af4d19a1962bfc68c5137964a2ca289acb25165544ce1e483cd19d944c627784ed19e144be3ac849509c6359a7b9cf430f0a3dca896c5c10b8633b2895c0ff1a7144a63ae8223005a3c8a6e0cdc10eb1449e3b384ad0e423c0a892c3a70bf5448e478841b11dd44863ad84ad0eb638cc29687e10a013a2e8098e8b19d9447e3ad81971ddd44765ab8b591c9a2d0c5a2511b8eaa0d2c88cc51f1e21445e5a890f316a544565a88b5322271adc35e8da4a223427c6b189611ad9443e10f82210ee144362c3910b8c6e189a884c76505923caa883ca7915362a74882cec71502440e5318a6ca2032a5c54c8ec714c63eba87fcdf5202b3f0470290fc9f4b134c3f184d0a17312743ac4e9b8d5a0ac43b150fb8a261d62745c7610e0615547294fc99ac63f24745895f1f4e43ec74d4e8b9a4a3a6a7d3d0af1295358e48987611f52245284fd09f1ac63e9c745509f8eaa427c6b190b90ea20d6c745509f8eba3a2c01b8d62a113422484f875ca1972c0c58090cb1f4a40543ae50cba1961d4287ecbb11b1943ee6bf8fc6a1f30f641d48eeaa1431d6c044819b214143de72d8216a1eb062484b8efe998f331c66985fea1e71b0435f8cf0a1e309b413a8770a09b41343b050ef91e2035c47750ed8ec21d742ad8f6119aa3bf2875c5531ca543a61ec83dd19d9439e6698cc70bf1439602080271e7d438e808826b0c5943866348c671dd1437e7768c771dd143763b0875d19e240ec2ad8cd51ec1419e3a8841506a6419c86dc7c91ed9436620b84190ee5419e8338750a1af1f2c71350d5a1a21f2481c50d38ec21d6462f8c61088e40ec6588e72a0731d642709038a1a31d6427084471ce53e3e3658760999b3b2c6668f0c99533bfc6548f8ea19f073c7b150cd99a6331c2fd50cba196194c139875ca197193c3af4def8ea60ebc6f750c9883e10743b9509ba1363d82863c3af09b943161138ceea1871d6c0cb8dd0a1830ebc2fb50bf92e6050c4ba50bd92c23eea740c0fb1e7134ce55f8ad315cd35ce6b98d331d0142ee3828758a12f061484b8758a1733a2c7678d62a16f2a5c85aca6d150142ce4b9848d12e942c65a886c116a52fc67b98bf11e8d42be4b9813b12e942b63aa8443091a3c52855cb35168942a64cd89a2a14f03443a950a583363752652c4d7194a134272ace2719223952851c147029233aa7ccc0711f3142863ad81851ba9427e5148dfd145540565809015160542760c381830ee1424626f9090a1371f1c7af5099888e1aac77e504b89c2412a84bc4490ea9425647888ef01c2038c6774cab995639ca849c75303363bca848c4e50ee5423e56b8aeaa11b01947a6508b8eca07d470e50899452414c51550878eb6066c6e8508583a23d8a6f3c1991bcd31fe7888c7f1e29420e59c908196922d5a695cd2b19dd41fe7488e991bea3f046c18e051ae141f62718cf0a0f7268c4db507989223c5a83bcecb0fda3c226efc753075e17f46648ddf1dd941d61ca85eaa0e7138c1d384d6990b1d443ae83531d96416c64287c9196d41c61c58eeaa0df394c6558f0e9a6b0d2469a506d9962329c26c506b8eaa110c2708f9aa0d3157c640cf0d19023d82833c353082a32da832c75308260e9477650638ebe157c3878e54a0c31d741ab86c91e19417e1d58eeaa0bb1d4432583570ea20e5c28f8f70a0b732146408f6c991f3bfc6478e72a0b31d84817903aa0af05540ab8d389d9b1d7c3878ecca0ab144c821850ca0a735240df875ea0a3320c78b504f8eba0b240188f40a09b111c3608efca097113c26c504981ce03943b850479dbe1f847b55045869a34d2821c46b08d233b2820c34f1a6940fe07f8f5ca01f1d7c1c7870f201d39ae5fa8e6b207b1b343aa4e2188d23882807c75f0abe403a81dc7611e1e3c6c2ad844719e1334678d8cd11ca540e62238f8ca06f19ac3368ceca06b154c7c250338746138c818c4db0fbe135a817c6a90d5633c2816c06d1a1f343c3a8502b9ad6065c7b54e2d8eae38b46d950298e3e1d8a813c14f029a33aa812c5290a1e3daa811c18503163daa810c0fd1eb9407e099813719dd40760cb818502fd399e7338760a0371d540179019826e3cba80bc0291e7d405613b864d0ebd404e337867119d94046808863d04e61d7a808c6430eb9403e3af86371ca936c62d182250eb9342e31f8d0b0a4236c2806c7511e921e447a2500b96662d1a68acb27160a3452804cae315e9401e7dc8ad4a00b2aec56a500395762b3a800ca9315513ebe5348a7c9d2b29a45414e979d2e3a527dac9c913bd3ede4e489e49b0b3eb44d94d81933e26ca6c3c99f137135b66b6898e9f57) (q (ReplayFast.packedGroup 6 0x30fc3b086691822411c623915ea2c71d54164916318661d7c31b875d0c761d448088c110cd2311c677802d1cad458e79a875f0c6e1d8481e86690eba0bac61f8c1103da458a747c677189130fe8ac87630ffa1d82687c515072e3dc281ed16106223cd43af85bd06261d6c39d903d1cb2189c31b81ed0eb940f679a875f0b7a0c4c3ad873b207a39ac3ac4dc19b82343a76dc75505923b6a735c75b1cd6353e8148756a07b40f479a83130e3a1d7c2de875b0e7639ac3ac4f218a26410c7b44e6b89461c1c37f503d8ec23cd43af82e105d640f46a4855f22c63d7281ec75f0e0616f47ae8c49207a306479c503d8ebe182c3af86370c761d44808870317ba3ce43ae8fa91872313c6778e53005a40f47358f211a9e30fc74781c4a2c71d748b083111e6a1d7c2de83130eb61cec1708c471f2230b46779163202218ec8948750a2c718ac7d18e691d79311e60c8f3898931d7c3058e269d1f3a3c12d4bf39f021f6c7874ce7895a1c7c37f51599d463d7276dc0311db5395e3ae81ed1cad4586189875b1e6a1cec3ad83e707ca1d7c2de876120261c0c25687210dfd3aae6198c371d55455e2b48f84a2cb1c1437f502d8eb6144c8ae4f359e6a40b418883130eb61cec186830f05c20bac8b250a787a20fa48538f78a2cb4594795875922ae30443ad84a30b8e1d5472c875722c21d6c3aa85130946171c8ac8e5919ee0f441f483df07ce0f943a8875319da339c6778d9917e63de4624875d188e44ec3b05161a08e18946b586591bca34e28abd1571eb930ee3379034998b15a46624de580861d4a673cc2d19ce1d847c887051bc92fb63ab8f3d0f1a3a9a8acc75b22b23d742e38beca2cb3cac72c91650eb230ec3ad84a3182204448b09163208d30ee7ae8c3b0ec1459672c875b22ca1d648b091571eb945962e38e590eb6189c31281ed202219643ae87530c821d443ac84a322ca34a40158f2f0a323ac28b2c75922ae3d728b1cd6b1d4d458625183e719ee0f9467683e907a2171c6088d290ec2429c38290131ef237943ae87631f22074c89d4d4b87a219043134d61808638fa8adc75d04e2413a81ac58520693de63a8802d04e23d0a662c56b1f213cd681683130eb61cec16f82e105d60ba479a8cc50eaa3de467b8f5d0eb21d6c1f283e719da0f443a8844b0ec21b3480987051d16394c875855722b53de62e387551ef21d828adc75d04e23e1a7bcc75b1ef2411c7ae8bed0eb2144c3828f6922be11ac334915a9ef3128c3ac4bed98321d643b08f3909461c146104bf397e62fb479e50398eb635ac25690469e6b455c3ac515d8eb61bc46e6846b1ed1311e2b4856b1e7543ae3b08ced202643aa798c3e707ca38e28abcc3b0ec1456607a8756998b1d84662875922b230ec3b051599eba043c3ab803d1e7933163ac875b1a5230ec7ae4d298eb2128c694502981fe40a261dc7050eb6128c2e387210dfe19a43b180ff0ead40b618883130eb61cec18782e105d640b411c8c3b05663314164875d0ec23e3c8ac915721f61d5c7988c470eb61d6428a850f0a2e14648ae875100563cd407787610eb21c1467d85c71daa3e8c01e8217045a40e2623c75b22b21d646948705188e1c842e386fe998b40b4189875b0eaa43ec8aa8760a2bb14541f490a722b940e67c687590ec240e427184e519e238bc6d2855b198a1acc7bc5157a05a455c7ae87570ec21d6438280ff0ec61c7c33485c70dfd3cc609a901f04a2092c72e515b99ee37928afc7571ad61d8c751912b1d4e3e445f78c2d19dd45568aa87589b87068469c4f4187be1d4a61dd02d06261d6c39d82e105d6456461d8f2b06220c4c3ad873b19ee3d048ac8e591b8645341f383e522bd370e67b902d0eb645646e1875122b61d643ad875500563cbc79981370ead30ee61d875b22b23cc43ac4c3b8eaa43ec74487609bb31d441ab8dd89e6334a43b08705188e1c842e386fe988f3d74334876301fe1d5a694c0ed182233bc3b08c2d18721c142e38d29184319a438e86fe983b3dac6b58de2a14f0f441ef90a70ea1312662787510ea603445ec900d189230746108c471e6130863b88c3f1e61307660e8ea69e6300ec7984c49989e2fbc6248c210ee2063461d818f1c2638a46b08d4aa2bf1d643b0870520261c8437f51578eb203bc8ab515d8ea2144c28c875500563d128add02d0eb643ec7448760a0332fbc7534f2f8eaa3dac3ab8d6b026e3cbc6088ea69b871d643ad83d10c82145471b8e350c4e3da467686e10eae31ac2358eff1b861d548a880a5203145662518758a2af3bfc38287609e830c4c1758f4103da1d72799c5130a323cca673cc2d18721d843348f3a9e831d7411c823b205a1d6c3b08f2517ea3d0461b8cef22a61d4401880a301421d543ac8ce722ab128c74451538eb6454c2518758a2a71d6c8a987550a363a228a9c0ed1eba03d43ab4c099a82302477951519f521d828a7c5d71b823d5a8a6c3e71b99452e04683e30ea5379638e8de50dfd334e7b08c8119a633c282fc3d920bd39962098e64a07b0b2481e514981a603543b851478d9a1b2479481ed0eb945166b98d7d21de23628a1d0111f46097c3175141984230746d9513f8eae03ec0998f3ca27b3c043ec8ee4a277404c81a4f658c8e19443b950d78ebe435c7b2507f8ec22dcc5a58ff3223a41fa6bfcd6312c2) (ReplayFast.packedGroup 6 0x405280ccd4b1c73161c71c4e8f80861d5a816c75b0a4e14447b5515d862a1cec3ad4e0389320eb48385145a28a0f544578d7311b623648918089118635f28a2c751118a452c457914499d30f2c1c5849919693dce7b987509cdb1f8c7365029935e3b144db89cca2331d541ab9118a0371d444629144a10744d48414e859d0a1d5a6a7c6370eb93d4e31787d30c493e666cc8f98a21f443c7a94c2f9f2230bc79c51538ec21114729514da1be32946ef51138b8a17246764cb58b920eb47754f8d9d463a92760c9c3138a3b0427587729f5308d40dd81eb219d324605c900c9d3b034c06a8e9d1b3145a61ef8cc49d67274c75989af136d3046777879b1ba133162e386591da937f63a8851f1e5d398e38e8e6298933e8c2e38ed4a21716f48854edb855a1dc2797c7510c820d5c7b650bb8c76189a898c9c3226227126f0c1d31bc13cd68068e37810a021c67551678ec2171c17083130eb61cec8b38e371e6a42ec3778f2ea1770c4c3ad873b217612b439086fea29f2bac5ab8af91692357c755d13516713cd617482df1e6a459c71b8eab06261d6c39d82eb0eae42ec81f8f5d0ec603d425687fd19ce16f43af8bf504e206f48a78cef19f61d648178ec90a26146476d4e378ec21d742e38e36a2b3145c3638f0a9c6f38dc189875b0e7645643ac8705189138de71b8dfd05c20c4c3ad91591d5633dc17586ed0dc633142c38ced182245a43b04c1198221d8433487631e7230645f78f9119de074c67d90f3074217ec6488eea998b37f418883130eb61cec3768ed50dbe0ba417082df1e6a456475586270c7e311c6e08cc518221d847d486691f1a3bfc65a91131e713316175876122d319a48b487629c6f37f417482e105be0c44189875b0e763cd48b385d10b0a38dc31b8bf520a6331433787609bfb0c4c3ad83e519ee0f9c676858505d20b8416f8f351bfa4534662866f0ec133167c28cc50ad23a8c3b1515989461d626f9ce370c4e161c6f94d49a0a62fd27a9c2c11cc2452413782791ea5459e7558f3506220c4c3ad873b05be0b8417582e922ce128c3ac4e338f6a3d5a8b6c39319e1459e3b0875b0ea20f448b38cf722da3d747198d492022190431d91591eae1d746e0915319de353c3aa82c920361d5a6a4c75b0ea20f448b68f5d19ee35243a8916d1c661d6c7ae91670a22147481485c719d140a63ad83d11eba346c67b8edf0eae3e8481484d90dfe338c6e68e0318e618a26a4cf691a923a8c6e685bd0ec631cc635875f1ee23db46e08c8d1eae3d6481790530f6a416c7af4d4f8a36353c8ae86fe9c671c143ac4e03a07e1d8c3528da499d31d6c6fb8ea319d21d8c32a8e029a931d6c1e886271cb237dc7d18f6b0eae35ac6a48e3f008638cc3a9516da2da1c143ac516d8eb61d441e8916719ee45b4816875b0ea20f447478f6b1ad63ea46088cfb20321d8c647902ea05b33bc07687590eaa40b48b14d4987a237dc3138fa31a9145663af90110c823d540de875ca0331d5c80c912aa2db30445f78f390b8e1c7437f4bef855e1ab43b151678eb61d441e886ef22ce30447478f6b0ec21d5c6b586690ec644ac79c8ea7055e30645f74eab86261d6c39d82e105d63aac377916d1d563cd418883130eb61cec16f82e105d60ba48ac8e0d0ec219a48b48762a2db1d441e8916718223a3c7b587571ad61d84334876322563ce47c88ea7183230bc5f7cbef19dd459e3b0866922ce1d8a8b5c3e707ca33b28b4d03f0ead459e7518f5c9a533bcc3cc8ef49e670ec42fb4c47a02218dc7ab4ea98eb60f9c7904e0d8dde1bb436f875b1c1a0f9c1f290130ec13836608875d0eb61d5c70690110c6e3d547ab90531b821d643b08ea90cd23ea43648f8f188e3bfc3aa8f39186a33bc80f8f329c1b189c7248f8f1c1a3aa2799c02b1e653aa63b08fa91df938368298e0d17e9456675586ef06261d6c39d82e122b23cbe3ad8f2f07ce0f9480987609e5f3cbc33487609e5f1d5c608875b1e723e4460c8c2f19de00b479790471ad640647544f2f8eb61d5480f82c90eb23ccc79751599d560bac8ac87630cd21d82734c4ad22bf1c8437f4dfd87ce33dc1f28ced07a21d448298bf50aaa1d82829d0531bfa1d726a4ce5917ed2fd63af8f550f223d62623c76301ee311c07b8f5c9d573aac3ac87050ec142ee85d87609c631d6c8218e309a0b34143b94eab86261d6c39d87590946171c6244f2198ae314c790875a987f14b42684e5781fe1d5a624c7210dfd39ae0218216a07b40443134bf397e61d8279ac3130eb63cd425187589e6b0c4c3ad873b05d63cd481e875f0b7a1d847ae91590ec619a473587589ac31d5c6b08bf78eae00f410b8bf71b65458601d8e12a07b40f48b08f350ebe0c44189875b0e760b8462490110c7618dc72b87510ebe1d8438185bd0eb61cec8238c3f1d56458c6778bf51a922fcc334915e9caf1d543a880ed0eba0b240188e5698931d843af8703182216f462486690e3a1bfa624c62b1f46189c72c875f18923ce42af8c39183239a43ae516398221d6c623866919cd3aae3ae81ed1d552fd63ae81ed17e930fe3ad90470ec23ea460886cd1e3619a4623915e9d1f14543ac4e698cb239a43a9503d9e6a1d7c2de903d0dbe1d847478f350ebe40f417582e1187e1d8431b875d22c640f4189875b0e76458437782eb05c2)))) (q (q (ReplayFast.packedGroup 6 0x48d49198d2323be3ef275acd231d693ece69192331f6535b669192331ad935ce6918d729c5748cc7154fada466348c7d64fcba4663f2a7e4d2331f92265c4d65007a46a48cc69191df200d37d691b8df49c0b48dc7025249a46a2ab2923d233132949169198992a48748d455750638c96418a64fc7671f261eb4778507d89c241f2749d233246a348c53c8e92a1ff48dc7e190fea1e7481467e90f29933326464f8e52a483273c4cd8d80a47f11047f5523d9b023ede7db8d88a4771d9c38291a2a473157c912523797321ca45cd52359546172c5524eb3937a3aca6cfcda90f8a367a655ccb1195548ce4c490b9131536c65468db1151d48c67558b489f6b3ed474b522f83da3964822875ca45b06640c28089062605fa6bacd230ea6236c8778d74a29717ec3fb85f89e533dfc7944f8599da444c7c2501b9cb238726becd231afa406a691c8ad115e348c8a58752a45746d45424e6f8ebe192c1cb8e6ea453127c2508cec9afb35f46b9912311b5489e3ae834d0b0e19047af52258ebe18dc71352238c3245ea910c2c91e5147266c489cd13c5362e31d8d8a981b3e1c6068f549b170e5c2f54d89a3be362269ed1df1fa226f469e89d11faa279c7ec8d8b1c2246d47ef8a85230e2a6c7f68aaf23923f9a74bd1df1d2d487e8ef8d8a9fa7477c7e9521da3be34f2749d1df1d25486e1e286410c6148665a087631ade2d2483f8ff3166a3f9c5988e4d16ad466e3ac83972335485e17b82f9239948563ad8313223d38ee2c38e3aa2bf171c8af521382be056c69c521182020a82907d1831a71483666683570ea9482e3a8864b06ae3dc2841c7670e0e16dc7834fdb83ea387a883ca6d150e441c7eb8aaf1fb62b0c7ef8ad7230e2bac7f6919321063f9a883ca87220d36e63b385bd1b7148263b387390b8e3c0a903c3c30a2a1432854c9d11d663b14854520597de3a6c677511f8eb6447c3cd90c2a40725cc2488974a4032cbc59a51ff9efe3bf2657cc7f195e3c527bfc2cb1f1e1d727bbc7631eee1ff47bf51fd8cb247e2689ca8d151e344c86251fb8e0630826f9cdf3096245aa8fcd0e919da161c3164f899f121f1c78a51f78eb20e3c2538efea09f404431b904ea2db45b43af51f59a0233c28f9cf91182a3cea6cad16b1da945b68b68d94a1af1d7c30290d699cf1ce467351698e7245a28f8c071230147be10d878f043147b625284a719d947ae5468e5b151d47a60218212a3cf02243a851e58eae065c6df51e38e32478627284d4a3bf27c489d89ee9f8f3f1c4b08968a3bb3bf48edc7fd1ca54766210842319e140f6135903ca3af0ebc86f51d5985230b47a851d3987230d47a84c338c6e40446238c331f0d47460e58f629b771d8c1808dba97ab38dc5ea4f818ec23e043f78f1aa39f0f5c1ed8ceca39b04e409a8770a39717dc3f985f8a3371d64383851f094a466a8e4cac316ae2b5c5a48aeb23263aaa8e3c94d1a7e1d544be897f215e257c7dd50bb9a3e42ea8e2c7231a19379e6f3875aa3873b0c57350d78aba435a8e0c75d0aa641828dfc5d51ca546f61a78f08a377171c32c8624a3731d6c711879f1ddd422e3b2831721153f363848f7a9fa33f447e689c3138a26ec3d889ae9fd71d843828e52991b3db46468f709be337c4771915d0ecd35e671f8f68a26b2a345478ec70b561d72835d06b0eb1432e86591349a33346489a4fe99a323fa26c4cd891af1349669289809f8f3f1c4c15135a26a3faa6b7d135167535de6bb90891ade29da8dbcd7714e546d66bb8a709abf2bec6af51b3a2960f1c3a94d37a2960f8c3a9513ba2761d64292818b0ea144ee3aa85230eb138fe8a583e10ea52fde5fb8e3e9be71fac6f94f9997ce3e6262dcc5b22753a2e7458760a343192c8d0513da27a1d6a81cc19b207137fe3b384a31bfd439604390e4a1ab43543ac5025a04a1d6a80bc1f1202d3ab63b183011d592f565ea8d36a363399c3894edb83e6433a82fc5c920bd30ee2e88c3a9ce32d445a98e711db53046608875aa35f12641c4839f1dd541de83b875ca08f411c3ad4f27893e10f42348f269a7f3f1469f51ad9ad614b46da4dcf875a373a8d5c63b078a18aa8d4cef9234f0c643b2518b8932462a77dc71d1df53fd67fa82d2a34b1c8477c51a389463bda8d0c3972339467e1a98f5ea33b157c38785eaa33710f477f51998abe1d72744c759072e147c74451978e3a36ba8cac62d1c9637541ea80950ea1464e57c8d5ea3231104793518f8ec61aa42b38f7c9e171c34785518d8936457a736c7591cda3bfa87ac7590a46112473690f4a3170e3c65a518984f609a26c8c63b1b21348604b809919d5452e8a58d210ea13b4e3a98ed30f1a38a28c3d0cb1fd145be80a916f0ee146166ba8d6d1c5642bc4af5175a2ea3b0c3af5183808a1d5a8c0c7531da61e3c70a4e0f95ce44de89b8af71c1d45fe28d9170a2fb1adc5a9517b83da353c75c517992e639044ba4e0b8ea6010c7054ebf9d1e3afa8bbc4ab095233b2657ccaf19e145d656f825915c144765f38be511e223bc84a80d90ea2448c3a950fd8ec22cbc59a8b4b1fe63a446fa90fd1c0a3f0488e8e98a2e714b43a951719dc61fa47b4516f951a08ac5475015951e08a45465009a0123452805cb3716963fcc5978e91201637d45ac90149c1b172c31251638ee204e46d950159d32) (q (ReplayFast.packedGroup 6 0x4b4a98bcc29186247ba98ac76118c231942228caf1df94c46251851326214b564cc89a325aa1d62989cef910023bda988cf690faa3c026bcc1731af14c3e28a930d87a23da2985c9cd243d4c266b98d7d11b64c1e95088c4a5831c9c960530598be111c6b84d0f8ea20f346874d1f8ea2192c68f530386a63db26bac751118a35d2737c7f31cdd4c0654d92429be72b0456b8ad31be5498693092ff9f6a3b143ac4d858eb236147628fb4a5fb0c4c2de8766a5f73dfc1649199a3323c32702ce051f754ba689d818525d2348a68fcd231a3d4be6680907c9e8f344c67e91ea97f32fe47a352f79b124bd64d19028a5e70ebc2fe528b94f23b1c94552f18cde45aa6c6c3a309b537d66fa8d8ca5df34c494d52ed876234a2975c9b72506268a974c3970ea132a665487589d2f3a5c4784e279d8a3eda72ace5519a6389a94dc08925354b9e36186a51e1d46260459188a5cb46dc5425295a52a47aa69ec9a31a7947ee31b873923f5393e0a78e4e99530e5c28a8ca8a0eb182483a51c58e6e19748e252e38f9e136a970d03725bf40d46764f75a05e40dc7ba52dd9efe0b2473e52db88823e0296ccced206e110472952d7892a41f47cd52d59b0e31326b8c49520fa131a6c1cd831ae14b4e39c870322bd37ce5758ae7232637ca968d0910e36135a967d0291b11476647891d911dd343e3a8864b069a343a6b4c759093e14546b4529b830a4a6a966cd731f754b2e54d924698b72b2c801504991e241244774df3a26e48028fdd1fb1be616142b48c5a9d9b298c9644f459e923d148068dc11d99339e3348ce69a1b1c9468652c99d2a49247b3ca791f5d3b465aa8ed0a44b18dc91287cd1ecd3f7674e8d409aef35bc87e4bd597b22f6c5ea4fd39fa635da90ed21d1aed3f567e98fd49af748747ea4df59bea35ea6c1cdf51b05490e9218fdca58f490c5625247a4862b0a692cd25248d3f1e7e39246a43f27a490f524592fe4912887c2c5221d48be1e7922ea50f4a1c3ad4eaf9d5e1d6a691cd230ea1379e69b8de6a45b052c9164de59f4619646f282169fb73f6c3b252c586323cb2624c27b18913e665f28f9898b7315c62d52a1a5421d6a87cc5bf21f1495e3369256a0c7418c3af4d9f9b3e1d42895d12b0ead3886254866d08a238826a6d1511a9935668c18d589aaf460c6ab52c3a3061d3c1b252538ea645249298770a2c31d4c0689160a583114461f529391e223bc9499094a57f35ac6a04c3f875e30fa863c72708a2431a95ec1c91ec54aee6cc8d40a5733e8c77952b793b2362295ac4950a194ace4e68fb6a5632b2c569514f9596453a687cd0f0ea14abe228849709a949c65759270a55b3e947748451255731bc67652a996821d8c3b08b2f1c9a496a840cfed21014a9e6d091a09c5738ac6c34d8b8e1e362a92fcb410ec639347f68b2f24bd4a9634b86931f4935fe6bf9244a38f471c92252a39d2a4a02924ca9924914a861e1852d250d4a7e6b58f00989b3b144e64c5198a231343b8529d8eae25848578e929c0b236c6b94eb795d62a048c98a971a323adc900527f91e223bc93f90949da3386c6ae8df51da235ec7028d8ca537066c0bf4e9791de036c74b5299a066412c67852979cce3e4a94accff1a254a4e68091d89b6b1d6c6088db5012234c2948cfa321253ade9248d33226d44c64e189c5226205a40b28eb697f72fec7a34eaf8a5a3aba947cd6f1691356e8c18d5aa4af125c92b4c7d98fa3dc293ec94d0eaa1d5c4b090af24f94a363ad8e5f1a594a2e5409280a513279c90f520596a248145a95287892a14547b552859ade43f2941c97d248943e61c790f8a5032a5c924527f99fe476293ecfbb1c5549ee7d182631c9549e655f8ad2a1f3126487c5277889e1aac2238f4f89c23d3a93acfe515d649ce8c39271a326496a8a7cfed15ae453a937ce2b134949b67158d80a26b2a3454791350b4e1dca935ced11c0949a654b9249157d499e5468227151d44068809248a4832694920514fa29e3f9a932cd011cfd49767558b8724b949064d79029136e4902931cad31c1d36264f18d88a4c3230c3a8875311b2448c6c2525f9d5649765a48b571d3243fa74bc0dd0ee13c96792875ca16f42dc9244f259e4a1e2c7914fb39f663a5a92dcfed1d5642068408fe6a4b30d4c76550f396a243cc5a9525788a2464280bc03f010e405a92ad1491c29494e0ca8d40a4a33fec1b0524f8e1e394a926cec714c53efe7d790009a5334a43a951a38ece1c1c8d14e878eb21c3c7434d639386139c4e251258c12449284fcd6b182142263ac870f089239b26f3c3d1078a379c3a94c7d98fa36a26b4c3970e1e35a285bca790eba299476390b6a0c70e5c83151fb8b6e47ea880ca7914de2a048804d0d8cbe34328b6d06519e1435e86b916c9a2b113c678518599fa33c283fd07f0eb5348e1e7834d1ee141fe0c081911ddd3f067e08e04a20f18ec2d99237878a196431651ab8b6619648d55235a46a48dc8835219a46e4862900d2371ade480483f5233a466348c8c2500ba46e402a8efd2351a4648cc8ef8d152112427c6b18fbf15e934f691a92371a7943f691b90fca49748dc83f5111a466348c8884fe7a46e3f9a800d23520013f7691a8fdc9c2348d47084fab9a463eaa7dcd2351a4648cc8ef8fb89b0b348c9198d849f63348c9198fb09f7b) (ReplayFast.packedGroup 6 0x44243ae91fb0ec134ee1748edb0ec532ae6478cab19e137266e48766a67f1d5c021933e9d7f3afc7b55077a0ee167c69d4dd78ea201ac13680df1e9538ce3af8e331eb14cc67e2875712c225a49985125934626f48544c07980e302c7ac4e0b8ea20e5c31d8da8a12733b48749040a3ff3a1c3ab4c4d9afa3f144b49283134a3eb46268758a1ff3a6487f52d786ae1b24244518984d646227ffce591ebd389e7d88e269a2b345426e4f9d8ea6236c8778eb4a1ff3f0c87f8fc10e76360a99cc75f0b7e403a979c65925e542fe4b989750eae42fc99c4c17982e2fb2904c7670e3a4822656c137007a38b2851c75b0332428c6e84e879d0e07d40f6875d195a16cc6658753008618dc72c86271c7e353c32b86551f463e743ac8fff19c6144c24a872725ae41dc7cd8443087a47fc8b590931c1615442b483b101ae44942fd8cd30d8a11f474f85271a053e7674381ed0eba07d46568e591f3a442c2de8dd71a9d47fe32b847923fd3e767ce8766a0ef42442d08d3aa5af1254289875d0c6e426c2a8855922d610f496b8f9b06aa424436290769f3b1d6474381ed0eba07d431b8e59195a16cc3138e3f19c6353c7d18f9d1c2612543a980430ec6144c3b084490e1e157c36490691dfa43b484d8d71072a33c467f8ca722c24afc65852b587be4ad26ebc7631f460f7c3a9804307ce0f943ae86370ec2375c381855f0d92404c834916b17e6454c84d8c3b19aa33c46f08cfd042a431407d8e9b1e6d45860678d99218a073410a4e138ec61d4c02181011c2645840d08ead060230bc0678c1b19dd37261808dc8a53f073479d4f6f8ea2192c1ab8f6ea43738e490d520b871a482a995c5a72655431611690c4982b1d4c6cc8cef00de4602615cc2b1cd5306e60d8c1502614cd61288248a127424c99a50ada15a36ca705c7530086382c94f8d40985730ac109530d8a364c328fbcde104254cce6b593329e7f021c79f4e878ec21d6428984490e1e3a1c3b391f71b7219bc8218e891efe3caa744c7610eb23a1c3b384a31d121d442899155072a1c3c22491f7269a1d4c0218cad237e404c70e8d79262235ac8d18c7f1e223c546788c6d18d2340468b92baa6230f9c28651bfa37e3bda743c759092a4d343ac85130ec23a1c1cb875126223874235838f0e1e410c2aa84491e563dfc72990370ea611a4647831119861d8c618935319f237040218cad197e37947d1821d267a43dc8a090471c7e4c442358759071e1d8438790430aaa11247958f7f1ca640dc3b18e1d06220c3418783970ea237049a68753008632fc6f28fa3043e08740ff8201264e494c7a14c318ea6010c6188760a4a7494c6cc5311a6221d6424a87610eb21c3c2248513191e32e48848c7f1e2a33c42ae8caf1df932e63ac85130ec24d343a98043195a1d742af93531e02468c65c4caf8eb21c3c6478caf19ae337a8d1cd6b1e56045c6d953119efe3caa9a6c7610eb21c3c2248513195a4d348fb9311234611ac2349043225a37fa8d1c759195a4c449a687610a2616dc6ff91a30ce2473c95a53118eb2144c3b0870f08924d348fb931108d611a49a88e8aa6231d649a68cad26220c4c70e53519efe3caa95ac52d25694d36656934d26921d743ac93510ecd4d4e1898e1ca6a30f7c2968495208e0c4c7cf534f8cb2377a9a6c7670622387286cc6b521b13a067088fde9a2f3e8c13d8d16a1ef1d4c6b58f8d21ed494e3b192531d014d1e29693469bbf437c6ef534ba03e04c2836d0e519d532c665892e320d94d262d98ccaa68f12ac8235345a166480c6784ebd80863af28ffc75d0c6e1d6432a918b23fd4d0e2d98659263547fe3ac84950a261d74821855119023c348ff8f60a68338dc6a0533f83423b5a99ec1ff04023ac2656c761195a16cc99e8e5903da353c3ae86170d92157c64087590a26112438790ed25ad4cf639d8e1c9a9f39640f68d4f1c9541a6834875c995b07d439d8e1ca24b1c9c8924f1f9efe3c7a8bbd177187d3c563ac84431e2a32b47cd4f2788a23c9a88dd11b19d9307e07f912b183e3cf26dcc76709461ce46dc53138ece128c3839312a67744d49404dd78ec21b2421f86711bad46963b384ad23494ce609f8ceea66f04f43b84e638ece16dc7314d2f8eba161c6975335a53e3bca785d1671db147fe23b8f9b25ae168484851dba3b647fa6d1c1a11b7d32fe2d987590a2642248c59043198232fc72585d91c4943de71b92baa3170f948c54c318eb21c3c3ae86370a26125484490d1071e38e461890f72135332e32c83df1da932e63ac875d0ec21c3c36484491dfa16cc31b90750a264c5463f8f11195e36841a790ed19be16149144ce38ea20e5c6ec4cdf8b663c5466f87590e1e323c7398caf19c632e46658e250cae36946d187331e15426e84d875ca667346c69c513d8a2644f2929c2a50556494a998d0bd1f4e4a0a997c5271e014cb65af8e98a65716ac3b94de381f604fc6f1532989a61fa426a517da2fa2d42993c2fd05f63982970c3e707ca4b82992c75d1c724182991c761088a4c8c77e4f679ece4002991cca71962134a990d18300863ba298fc70f25b148461809210a63b144c9148f68a63718dc71c862ca6330b2415f50bd9a7e42f49224d1d8a5a347295dc75318264aea618c6371c7249ea8f8c753019e47c2614cc2918620852969c4ad2026))) (q (q (ReplayFast.packedGroup 6 0x37041f784d51c6637ec7178f529c6b37dc71a8fa31cb239ac02182131e5607ec6034bd99c7a0c4c16f82e922b61d548b286ef23fe3e1c6e08cb49c7b4574189915b0eaa4594377875b261a11ac8098760a0331d6c377930d08d633d480987609c2b171c8ad875506260c448ae8e1519ea406471e85c722ba0c4480c8ed51f460c4c8ad8755207238545ed8bd905d20b7c17580691c6e4234890804317ee4aec6198eb89c7b1d4471e8ebaa0331d64189875b1c2a1c8467a85c722ba0f9c25690cf0ec138562e3915b0eaa0ba416f83130622457470a916720320c4c3ad83e507ce3c2c8098760a03340643ad8c2517ce2f7c5ee8ed520723a1c7d191690caa195c021933f1a7234a489587211a360ec460587590ec612b487684d523c638cc6238f571a1641dc3b98eb904da084c6838e6b1aa608bc6b281d6a0331d6c3a88dd920321d62612cdc100d6376270ad15b0eaa0c4c3ad8e8722ba0c4418982df05d2456c2e38e15184a459436f86ef0dc61d843ad87551dfe30b436486710cde19a48b587632072321c76c92bf262e073c9114c878eaa40e4616875b0ea2376428d8ebb0c82352c1ab8c871e5e396478b8c831dea39ac7ac804323ee37b40fe85fb091a3772612c76122b61d5422487589c2b459470a86710ec13856189875b0622171c8ae8fa31daa45ac8b2866f0ec13cce7998e149eb31d6c7ac8f87184a404493d8f311891488e71b8ceb007e4aea8b2d1650ec130963ab8ef50086302c5fb4ded97da37b46d94c2d8eb60f7c76a8405208d4596189875b22ba171c3ac872122c93bfe6e090fb1dfd3de63a881bb037a38dc6778d991ef1459625191649e170c4c3ac85c722ba1d6c25187210dfe1c143b050198eb60f4471e838b20313e2e3ac9071071613247c54c0f8eb6146c1e88c0f1816096475f8f538eb60f447a985fd0c0232f41d68e309deb010c3ad8ef31a523bd469b87510a3619047978eb901b23c2a61bc6591b6d47fe8ff875a980f1d5c7d186591bca1d4c1088bf7181a301c0ff8ebf1a521d7406c8f2ea2b7456c3ac5317a62e2fd461b8c2d23dd3c2e7b58d6b17ed32c63ab901f19de03ec5f64d3b8ea204cc80f8d991da701ac7b9515b8eae456c189875b09460c448ae85c71da645741888313061e0c341758d3b19623c2c8ad82e10b8e3094911875b094647cc3ad83df22d246ec3ae8e59221147ce8f98cf70ec21c143908d950dfd47ce3a980430ec6171c8f985c709463f7471b906d19ea1c8479287b522861d742c390cf0ec13f763a983df22d246ec3ae8e59221147ce71b906d0e422f541d885f71bc247cc7c88f3b1bda3f72769c75f0e0e1c843b086ff0ce23656827866f1b2a1d72911c75b094630843b04f2580d22f5405b8f72a2b70c4c3ad84a322ba456c6108760a0db3b64836515b862645748ad915d06261d6c3718f2524460c441758cb11e16171c7d186590ea6010c614915d06260b841748c251a760c341878ed30ec619643a985c71f4634ec17482df05c20c34187915d22f63ae43af901124a6459c07f806b1e72311c627824d239a2fb2929c75300863b6471b806924a63dca769d0e51da632c436f876320a60c4c3ad84a305c20bac8ae80ff207e1d8479c9151194e3bf479586b70d7a043c60e85170a1e3692769cceb1c6e423480f92530ea61d6c7698d411bda2fb2911c75d03da44228adc75b0946457c38287609e4b171c25183e707ca433c3b0525381aa494a785c313062245743a885c71849413e0f69108984b3094320875d03da4422612c75b07a23ae4612876099630c4c3ad831122ba32c48278cb11e163c92827c75f0c76413c3a84f0ba0220ba416f81ed0eba190431b87511f0e30340348f0a9e4b32c480883130eb6128c17482df22ba3c9418885c7202234ec17482df06261d6c8ae904f22b63e1c6068ccb00d2459c83687529e4b1d4431d85150c823034703875d1e4a35ac6c78e850ec230843b1504f8b7a413c9118d4e9963171c188915d196218ac61586590ea530ae658831122ba18ac75c8761062630943a8865906224574658862b1f463ae4189875b094630ac8ae8cb11d721d8469d8e37187633dc382831122ba18ac31383130eb6128c2c38e39201e308439090230abe0e3c8fd85eaa047459c17482df05c22fd412c83ad17e530ee3ae82c91e5530ae61585150eae381c0218c3a98570c448ae8cb11d721d843158fa306261c143ad84a30eae010c61592bb1ad6408c67391091e561d8c3ae913f1b3238a47a28ded1cd130963ad84a3184a1c8467490ce987735ac61592ba97e71d8c8a58de11d463e42734c11517d94236037908c99630c4c3ad83e507ce128c8ae87610e42433e38290130dfd34ee174831322ba1d6469d8bdd17b63b64867875b09461d8c3b08c218e0a3082612cc5318aa3aec884875c9a770c4c3ad87591a761d7c67c831122ba308c61281bb0eba1d843828cb122d619c42e38e68996333143a98c4923d21d5a7cccf9902c6059c3b852bf989247a2610c5c71841329e7c78f2aa1db1d6c28785271ed54b4e79e8d1b1c5a384e2968fa4995b32b43ab4d3b9a76384c61291089c270c4c3ad83111a76457470983e707ca4b4c3b04e1398461d743ad8c250b7a332c3a98c4923d21d5a8fdc7030bde17c42ee86ff1dd6404a69dc1f31a760c442de83130eb6) (ReplayFast.packedGroup 6 0x48dc2e58ef11cce434a618d33f1a414d4e84593530ec238fc0b9933d0ece05c46188e0906021d8c81b8e471efe19042c38e7d1d1219ec27d84f121a21d8299ece1d197f190439c85c71d714d4e6748758a46b2adc91a4c3182e61d843ac8cc38ebe1c3c661875d20c6157c7374cc39aca1d5a636c13b091a1d527accced1c723d6278acadf049e2b828d1d1831a3634e2988c94b022e25328dfc55b19e14d3627d8ca49e47087479151778e4e45da78ed1831a713c3e78787dd1e393a2631487f70c4d36e62248488a28719048a14c1b875641c2890d12115c137163258dc49b3f0e446cf51198eaa410c36484492231499688e90b324ca42fa617c1410ee13ab61c58f709f171d5c09b8f8a97b31d542348bd8a18b0e2c82f4fb786ae3c426b1d111133236046be90bd25aa1d646b18fb69cd3113c6ef4e2983da387277ec6c91df947ee5658ec315a62bac5739023a32644dc68c8d76a01f11246234c3b833602240c3817e9857456c7964d8793321d646c38da5a61249f2791c1bd1e4530763f08f169b471d5c01f8da2989f2afc94a92809e730c4c8ae875b07be411a929d0e9228738e43144d8f97ce2fa40f68d8f039a47ba645c4d919161342603c4db180e134a7b7c75120ba147c1cb87d11edd476e8b391daa083314c71c9040a13f384c84f8fa49e4b1d9476c8e1c9e9f110c7a74fdd8eca3b6470e4c37875e1c9c61b513d892a44f2776c753075e196429683df1dd946168599185217d3bee2e38efa9b2b052c97ac75913324bd27bdc70f09ca185435c8f7aa3e73b7467d8d2a9e633dfc7964c8399061d9a91dd013247549ee7bf8e469bdb1ca43908e08a3ef1d644cc923c9eb3444c8ab4ef5a0fa1d626d6cdad241148f64d78ec52479365e6cb92a69907404c3828f049b97139c6e54f4d80ce01bc7a64f2f9cce1b847c952238fde3d7a897c759072244ba95fce671f01321e3ae8637233130b63b281f51c39359674393190ea93f9e55f91ff95b23f948c38fed23fe3f9a6a9c7531ad60ebc7744efb8e3a3bec3f38f029a0f346c69c4d0ba5022afc8aa4c5b98b62ba28c4c1f5231141062359040988f1d548218f109ca71d940fb8e1c993332647298c9d1ed1478e3b2922118173a1c3aa518984664622612c1a1008604c2769c7511b323b4c6774e3d8eba38f47b04eeb87120e747754f0b829a053c76c52bb9ed61d5c6b580431a713bde71b8d21261e1d42692cd2512e63f1c89c894d12961eac4ba4c4d8eba3e3c1674d558ea23b3c6aa50939c72424a713ce270eb14b6696c87609adb35b462650fb9ada43ea60fcc1f0ead4ba631b92e8a62b4c543aa530598ca4c12885c7392215368e6d18756a2af19ac8ab5347a68e1d6a6a7c1f51a9d4c36986875a9a3b34743a9530fa61e1d6a910d2210ec94c660f69318a38b14c48e252e7a5ce1d8284cd0990ec148e691c875e9c131d9c7048f949e0b1d9c78287f91ded3b8e771875a9c9f08dc7274bf39cb22fca827d04f0ec94b8e97184d8a2e345c43ad4d798e7635e2872c1f721c9343629a8d0c9a5734ac56f4efb9df61d9a5f1cbe317be42fa5fbcbe917ca42fa846c5d320e1309e6138f909e8306847a0902aa44b48943af4c07a1721ca43728f94a63b4c743ad50c18e4e43027a9ccff1db938be3ff8f02a1bf437c6784dfb9cb23872607c75b20864c726e7c25523994aae64d92aa9b3b414c7c34d2b95c245d46954ee78ea6399467883a51dcd40667a38fbea1ab1d6438290d49d933b243ac4f8b807a36ca5ecc755087a4462822c75304f6010c604513399ee44ac67691332306411271ac0ff19d547568e991d51e6d47460dc91d09c7b1f147844ec987223b226d4d0e7199e3c22771cee30fca3b7a7b6c5151eda36a41a98391205d449e61f80bd017e346c69c51a58ece1ce42e391a50ffe449a783c7051e0d393e0348e4e97e737841094ddb8e761d6a8a9d1531bb63c3a719d091092a40c28aacad91fca461c7f68e911bea3f0474c91ff96ae2d2475591931c2b4ac457651678d9a1d828efced91c39448630686110ee547f662b8c5318aa47f28abc55322ad45963a8864120cd4a7e3b3849b0e3e36ba74ecd991d3a4a7a8add15b0eaa0c4c8ae875b22ca1d4c1ef91209f733ee480491df1d862ada8b2d1650ead303615991eea1f731346c45165a2b61d54189875b22ca3a1c3af516586261d6c8b290fb07ce0f948098760a1f7456c3aa83130eb643ec60691671c2a1d748ff8271202e456c3aa82e905be0c4c3ad915519ea33ac0dd8e871f0d45568b2915522ca1bbc8ad8755062645747548758a2ab404c3b050fb9b8243ec8aa8760981b4594377915b0eaa0c4c8ae8c0d0ec2404c7548758981b47fc0358e150eba09c480b915b0eaa0c4c3ad8e8719ea459437182e905be0b846068e33037609643b08ceb075a19a45f951ffa2b61d548ae90391c2a1d748b286ef0b8e0ba416f83130eb60c443a8851b23fe38f471a87511c7a4574189915b0eaa4594377875b0a36411c2e382eb0ec219a43b18bd9207e45447c54bd99c2a1d748b28751062240445ec87610cd21d8c0dd81bd1c7a457418982df05d2456c3aa85c70dde47fc80c875b0a36411c81c86e31b3a33ac795803f1efe07ec6d18c132666373c6078f571b8245526e7c75523fe1d6c6ce851b19de33ec6e783ad1bca)) (q (ReplayFast.packedGroup 6 0x2b5c7f28aed230e464c9008eab226e420457390b11db9307660e8f18988f1c14778524b965e2cd487e873b249537663a883911bb132de0218db299632fa45f28be1196145fe3ad83d122fd436e86d8cb698af1d5462b8c530d920d3c6234c519b060c646fa4c419f0e3d446208c50a3ef1d5c0218d389f371d940f68e1ca49b29e47eb8fd9249a46d2612c10f18494906892928897b70c448ae862aa05306840cd90289b4f409c6d34eeb8ba63baa919d0991ca945168a287569e533ca43b2523fa47e1d827a9cf531a5544868908ade9faf3f5c53c8a84a4fb010c10952d58eb235fc96a927d246632066408e531fba2f6c95b4fbb9afa3eea919d15d0f5e4c22760c76505923cb2982c515072e1c3c98251c7a17245743d78f6a99032f5c5ee92b6a67b0f449434beb97d6409a91ec75f00d609341368f509b131d941648f2aa3771ca48dd4dc38eae04046e152f5a582444a7b6c7610ab61aa47874e519ca23db295bcd31256e409c97a4d9592d24a0a90fd289243e36544ec4f0f9e1e1d82814d029256d4b563ac899925aa362491e814b13b1482633492089c031d447328e00a3bb47743b052a3a5462afa683c5650a9e3e1278ec9bb13a1449e35a86bb0ee54b7e85891f2a5b31d9c0a58c30a6731d8499c92d8a30b480c8c251339cfa40da8cac39707f948869108764a41f39946cf522183da48828a2c0f902663a9a86bcc6d1d4d4d4e224894c98cb40dc8c74e3d807a04dc0984d9f8a2a367a66accd51c793bb6776875f18ca02243a8863b0b664d4c3b081730eca391c7bf90d71dda1d7c3b0870f0eb1435e86b9145203641a28a2cd650ead31960b98eed0ebe1d4c32c85b30eca353c70e51bb9a36058461f4eed9dda46ec0b881731bda31943b0816f1c7e05ac8a2920f0112026c04b87510eca391c70e91df1efe39643db8f8d0eba190474484ff0e661cdc8ca8c53226546563ae864119ee444c8ca92df09ae1d64674907719da154c71e52dfa2260eb42f992dea41f46ec0b881731bda31940b78e3f0ea630fc3a98d1b241d45168dd817102e637b4632816f1c7e451461f8d1b224e483a8a2c7650ea6025c7768173228a3e347ee51459dda1d4c04488c30ea2025c04d88db228a3bb48dd817102e637b463293530ec238fc33486971c121d948d18e1d1c8e30fc1498e590f6e3dfc3a98ea50eba02242688c8b0ea20eb432090371d123c7473e5145968645148dd817102e637b46329353165e1d840b78e3f02d6391c7cf8e1d1a0e0eb41d38af31f8a3f1c7e489af16be391c7cf8e1d1fba3dfc3ae8a631cb233dc99e86410ece2e1c7048e8905f60bf427f84f10e661cdc565913319da444c2a991c1232a32047b08755129a471c32a8edd19e2445c2d082c7058626a47608e971fa226ec4e8923320ee1d62919d2331faa4b8c9208d1b243e3d748da91511f3647dc91a4d079efe1d7472c84d70c823a2439987370eb23214683907ca41f19649078d1c9a0f41dc2ad8e3c9f6f3edc3aa51339cb21d7462b91329ddb46ec0b881731bda31940b78e3f1dda1d4c29683af187e1d5c683865926413bb63b08eed02e605c48dd8ded18ca4d4c0b78e3f0112026c3a88e8f0eca391c8a18e5f0c8238743db875ca2871d8c33684d119160eb481b8f9f0eba19048a187651c8e3dfc3fb8f9f1c3a1d7473e8e591e3a3ae28a1c7651c8e3dfc7cf8e1d0eba39f472c91431e3b0d342ad84ff1d9633c463d922e9ddb46ec0b881731bda31940b78e3f1dda3c743a9808901361d4479887651c8e38743db875d0c82397c7478f7d0be61342747ce8f1a0d3cc678e87530112026c3b1817102e605bc71f816b0ea21d843b28f9f1c3a3cc43ae8e590c823a248ca84f10e72172c7788759225e399c64290589e3b05c40b98ded02de31948dd8659187e346c71f8f1d224e3472776c763237605c40b98ded18ca4d4c3b08e3f0d523bb43b0876302e638fc044809b0ea2437c0b98f9ea1bf1d74320901b1d121d4432087330e6e39447b687589ddb1d4c29683af09ae1d4c1d7852d1dd94d3e3a9852d075e4d3a8ddc1732376468e8d187649b7b1d940fa8e1ca37746ec6de51e7875e196466451bb8b8e1ce40b98e3f0eca387475c8e5903da46ec3ae87530c82479a6dec1731b7a025c86f4dbd82e205cc704816102de38fc3a986591a3a460c69c51a383ea3872661c515225d4d36678907d074e137286fd33f1e493bb677686591926437a632c4950eb1329629683af19494d4e9a9876102e605c40b78e3f18ca4d343a9809b012e330a71dc757008643da661c7510eca3e7c3ae8641198638ec72f87651c3a3b648d187630eae010c87b4cc399861d628d1cded20961d6272fc4f91d12396470e4e3b89f638ec744534d82e205cc9a98c650ea238fc1d7852d0eca3e7c3ae8e1d1cb207d4883875f0c8237b49a68e8898cb38fc0b7817326a6024c04780890ea6196468e9183075e14b46328c5f1cbe2f747924e5f9cbe43dc70e91a30ec639646de87270ece329427d8e0d1dea301a87bc75701fe34e29a9c17302de38fc9a987510112023c7ee87530cb21d5c07e920f1a39434e3aa83571e2d4d4e9a9876498631d9c1808e08a57b06e495e535382e63e7c3ae81731c7e4d4c65f8e1ca6a74d4c0b98e471efe05c471f908b0c82387472c81f31d1213ec2788c310ea6) (ReplayFast.packedGroup 6 0x414c8ee5355a6aa3a2c95287589d171a5c9aa86930cd21d9c3b28e8b0eaa4c8470e83130eb64ca4335866d22d6457418886950d221ff46b585270a5a14bc75287530eae0a548f78043209e4b646d9875d229604ec65385871d12339431a863f0ee64cac7c153219d161d549aa87650cd21d9c34a86970d264c843ad9329267242e426887590eae35ac2968ea509ce1d4c14782931d4632dc0218ed9180a30045fe8ef323023e8c61e827d2296472c3af92171f26371c18691cca67319ac33693210eb645ac3b281ed0eba07cc0fb81f51cb23a2c3aa86690ece4ce48ae830f1f2a35ac2968f8d1d0a3e2c3a98757196e3b64021813502723a2460390110c6e1d443af80691c6e2f546c98f73182a02dc6144f95a6aa4a943ac4c299852310299cd3550d264c843ad87650cd21a5499c8d6b0a5a3a947c687530eae0a4c76c80431c123e543af8c0317fe4ae48e55339a54a1d62990c7651d161d549aa86690ece1a5c349866d0cd60c4c723932126721d9c0fb81f31a620c4c70482930eb23e946b58eef02263a9a99cc6690cd619b49aa8e8b0eaa4c843b281ed0eba1d9c189927b03ee07cc69886970d261d643af855f1f4a1c3c99c8d6b25d23bba990c7670eca07dc0f98d3106261a5c349916b2642451c3b281ed0eba18dc0fa8e591d11451e3af8e0905263a949528758a64313e427d84d09d173a2c3ac4ebd9d7a4c82745d3550eca19a43b386970d2619b43358fa51ad63a2c78f875b22d6384c2898ea50ea63a8c65b81171e5a3cac8ae8ed9228e45c2745c69726aa1a4c7d286691d161d7c9198d430ece1d941898d6b1c3a394c0f981ed1a621d7470482931d4a47dc6e88c110ea634dc8b24d43a4661a5c9aa86931f4a35ac22487650cd21d9c335875b1c26144c24a87570ea6010c8958d4325b2314c1a3900f1d51451e67a90429e3f1d941898e1d1c8e07dc0f9811b1a623bbc776817ea01f403c8ae8f1ea4671a5c9aa86931f4a35ac22486690ece48cc745875f0d2e4d543498fa51ad611243b286690ece1a541898e1d1f3e451c0fb81f30eba34c4704914b05263a946e88c111dde34dc3a8913b0c820d5c7b88f171bba123475352338eb6384c28984950eae1d4c021912b1a864b64754915d1c394b6634a86930cda444c2fb8fa304260a547524d438eca07b476c875d19ea350a745c69726aa1a4c7d28d6b0d2a1ff474586690ece1d9474783130eca38747cf91471cb24b643ae4e8ba3963a2c32c8f4f091a32dc3a952d98c6e41a29aac7590cd21d9c180876526aa1d6c189814b1f2e399c96c875f0b6638747cd8e590eba157c31b927b24654d569aa852d1b861d4a9aac6690ece1d949aa831322ba19ac336916b0d2e1a4c6e18759092a3dac26e84b50ea632d432c8ee9206d45ce95d91731ed54d5e75290469a87315c81b53558cd21d9c18087651c3a3c2c704875f0eca07b43ae81f50cd619b48b593551a861d629aad3431b861d4a745cda122954a165978ab725963efc7f08c5b230e2b6470a913723264a12774cee918de3b8a9a8d04322fd44b61a7900ea17b157c31b8f609b4b3aac89b924aa15326dc9854fd78946456c39d8c8297f730045fd4d739ae649144b092cca4831d7c737c55f0e1e39bc8314fcb9f9649026ffcd811c4e3f448e78dfe9d3b3a743b14fab995e3eaa923ca9d248d4b1e54e92c6a4872a7492151b7a36e3f5a998d1b7150d46d68da8fd6a43b46d45434d259a4a26a27e4cd251f913f1e7e389a69c4f3f1c4d44d819f8e3f22888d1111b0134fe88889a49afb35f469f4fc59afa3f126b9cd731a7d341e6838ceca3b7476c3b04da79b4e1d9a6d6cdad0ecd44f689e875aa3bf477c3b24d6d9ada389a790cf210eb532de65b8756a67b4cf43ad4eeb87b23baa904d2090ecd30ae61587649b8b37143ae4d9f9b3e1d428acc70b22b1354e0cd8d52a08331548204efb9df61d9a86dd0db0ea13eb63a988db21de3eb2984d1131995455e2c285c522ad3c861e68f20a01f1d54289900ea53f19a494f4faf93b2258469289af1f5e4c2490e9331215132e64b08d251afe32e44ec921d2512369485e4e038b9e380a920cfd1248137fe944921ca483490490e50a9a1524a22657cd731f8942f64d489a51d65335e66b89d91af642f46574cdf91b635cc99850bd92c2349266bccd722723f1c85e8cdf19ae44e47e38fc90eb226644d38fd11faa37fc3ab8043225a473a85ec8d91ae642f465c89a91faa266489251cf935e3b1478e4dff8eca07b41898e1ca25b1d9c251873923ca1d8c610876099bf335c89c8fc71f92276c6bd8fd11332269a66bd04f129532be7e48fd11332269a65ccfc913523f42854c9a9137642a297fc75311b643bc7d54faf935e3f247e78fd11d8a266c4d34c1d983a1d52800d0011b0a3eba7d8cfb125fd301e32083d11d113e267c487549deb3d3467752e1a2d615a49704f359b323502799cc0b0ebd35066a08fa31e653b860d2827d1dc1470e80291c29c9719647254be58ea22f9c5f28d991e69383676780311e21437e1d786590bed3cc678087d91dc9397e7fd8d5898b72adc8028c5aa1131d641ca9088a2871d441ab8c8ca0671254296903297df2d445a986bf17de46143aa90af0ead3a3e747875aa493492453c8fae9d1f3a1c3ab4dc38eae010c6e14dbb8ec6073c6dd52359686))))) (q (q (q (ReplayFast.packedGroup 6 0x4ccc9944cc98eca1cec27084e319e21d5466490e70c36188473c84e309c233c43aa8ccf1f3e426a73cc5f91cf207b470e4f9b88921d827dbc7550d923eda96cc76509c613846fd8f2d1f3e3dfc3ae864120ee3b2c7b08353237d369e3b283171fb53dd67ba87629afb35f492289611f7535de5978ad71fca461c3b08b4315a638548aa919316a22d4c8588d771d373a6c98d5225a44a1d62959ca6d24da4aca912cec5239141163a9827b0ea61d5c8228d60a63744dc8f98ae698d31d5c021819b182533963a988d922463ad2952d2831f4e35ca87ecd6f21f93a2e9368fa722214c860e78f909f2f2afc9425355a6aa3e5c990875f1d1639643b281ed254a1d74629855f19ca4d5433685b324f6321c634931b0be248943ac4f97875a40da745cce51c394c866728e1d26424d543348767075a40dc679876503e634c47455321a54a19a49aa93211f2e16cc7618da7075a40dc4d78ce525b2236c6578d8115e62d7c3b28b870eb627647cd8f971d1e1d927cdc755129a3e6c70e8d730eba298c6a78e270be23f4453c8acb1af61d644cc8ec51a1e473c8d089a321de4a2446289b7249a48ac88890a323923ed453692c91d2a2b0492192c715b22b4c7ef8e1515ce464c89b8d191ade492a7cbcce50eca3e5c0f68e1c9f2f3e5c3ac8da71d161d6c24a866b0eba4d541d69037225a19b4952916b1c7233943b286970d2649ec74b8e7d0cf636e274bc66b0eba3e5c3ac93551b4e19a43b383b126420eb481b8e8b0eb644b43b28ce51e5a0b1c70482fb05fa0b0c74b8e1d25b2236c65789991f8e26bc7628f1d13b24a241498751118a2f5476c8f5d0232043c4a689731ae635d48888d3f1c563ed49598a6f266232ca745c66919ca3824149932123ef1d5c0cd91f69f2f1d646728f9b1f2e1d747458da725b2236c65789991f8e473c9aa86690ece4c841d6866d254a1d7471c8a631f2e42e481b8cf319ca1d9434b86930cd638740f98d310eb627648b592891a5e253496a8a6d266236e43a888c521de32ca745d3550cd21d9c1d6903719e61d943358755225a1124364875b1a6207cc0e782351d163d8a6dcc75b0eba1d943208c07069a1cdc3998db909ea136479690771efe3b2a6dcc75b0a2a1d9477284c91e5a39cc33e92dc99672adc6d389af25b2236c6578d811d8a3f3c5318fc7239e3f544ec9289236a3844952875b0cd22bcc5af8b872222428c7da92c91d2a2afc9238c5b200a2b6489b8aed1fca464c68c8d6f249534be3ad84490a26410c77284c91ce5428e4ec8ec5135e4a727cbcab726aa369c334876726420eb481b8cf3135e339496c88db195e4a945798b5f0eca2e1c33d8679165e3e5c33c867b21724d543348767075a40dc67987650cda19ac8518e5903e607b4698875d1a5e1d643ad834f0c6a18fc3848ea90a2645ac8218f090e6e3b946598db8a147339470e4f978eaa253496a8f9b1c3a35cc5318e7d03e6389c5368751118a34c43ac8999239e43bc3ad89d91d8a37fc9449111236a4cc47da8e1125923a5455f924715b238547f291931fd23aac9259137253a316a659cce119661dca6d3c66926aa4a949908ce50ece0c043b28f9b1c3a1d7472c81f703e63c2c6d38c311f2e172c3af8e670c6e48e42f88d4f0c5a34dc8514ce599ca370c9904ce599ca40dc335866d254a19a43b3876506261d6c8b5932126aa0ec47998d3b0cd21d9c67290370cd619b4952876506261d6c8b5915d0b6644343ae86690ece1d94189875b18161d5a69dc75f1a7631cc24a875898e708dc8ae87650626411c7b58edf0eaa44ec639904f19623a243ae90110c821d44042806917aa2fc46198ed2a67338e46034d3b846e1d94189875b22d645741d88d6b09961d5c69d8ea90eb134ee3aa904f0eba32dc71c8c071d121d44808808500d22f5469d8c3385ba30ca799cf331ad6339481b866b0cda19a43b3876506261d6c8b5915d267231cc7718758a6734ce47998d6b0cd619b495286690ece1d94189875b22d6457496c88db26422e1c64584950eb1322e74489af13b21d6c6578d8115e62d7c823875712c235fc3aa894d215e4b347139109165e49bc7e8875d14c63acc6bd8c070c6e4a243a888c5156e46d48778e1121f6361453692c91d2a4cc455f924715b238547f291931fd23aac925913718b642bc4d7875913323b147494c0b8eca413c6055351a6a21d6a99ccf331ad626bc335866d254a19a43b3876506261d6c8b589d922ba4b6446d8caf1b024c845798b5f170e1a5c3498e5903da3b643ae8a6326722adc645875b092a1d62645d0471916395c3ab89611afe2fb43aa894d215e4b347138133026e49bc7e88d2b0eb226647598d7b180e3b14825902924da4a243a888c523d646dc5368fb521de384499892c91d264b2c55f8c5b1fc22b6470a8d5f226e34646b7900b201229e47de4f338eca4c847998e3b1db14ce62d9917a9e67339481b8cf30cd619b495286690ece1d94189875b22d645749908757008644ac6758f330eba38e499c87571e661d740e7804319623e2c7958cb7022a044c68b823523a233bc6038e890ea240449954d179a2e1d7a99cd12d0eb1345e68b8212a65701ac7584f338eca413c7d48f3299cb0eb49aa52d9875e4d52990c753075e4d52952c76503ea4a92896c7550d9244b2952c7650cd21d9c1888e1c9d17) (q (ReplayFast.packedGroup 6 0x3e2e69f8fa724dd339e39d83171ed539d683e8e74a41346547da4c058ec630143b384a324121d828f1c75d03da478a6e6cdcd0e0a339a610c4a30e723082838cec5261530163ae8c09180a4cf439d8f9e980b1d743b281ed062638726cbcd1921f9302624a8c08995336147664d699ad232a46cb4d3d83ea387273ace7519e13026296876516be30245c3876714f234f45658961180a32bc4b492a51a4a35ac8c1875320e242bc8278db314c6304c7c581351a56395c39d831106260c341878f21180e32e457989d9261e253472c8c710b0a392432092cd25863e3c93787611ff63acc8ac8473251211bc926922b18b2327464b924f1f1e4c7c55b87611c9a2cbc6b58db313b204d453c8e111fbe461c70b8ad715d6464c755924b1fde44dc87f8ae716ae2b4c5a48abf16823a8c64592cf04f2149c2978a6d1cba2a04684933aa49f1d8c75192cf14da44b45408e31156e157c9274e578eca395c0fa8e1c9caf41c43b28c09165e1d846b58f8b2306304c8278a631b6642bc3a98b5f170e29e469e89611f9230146578969254a34947e8851515e60f4472b8d3d25ae13d46fd8c06a5af34f43b29071181231dc55b875f0ec2460c6b58db30276413c53190af14f22b2c4b08fc9180a32bc4b492a51a4a3f4428a92d7129a4b349378eb31faa32fc27c89d9251249349548c05181241c428a8d3d0ec2460c6b58cbf09f2276432083d11f16304c6958a791596230c98191310b6646849828da0a2631d9c3b08e4d15e62cbc69c904f16be2e1c28a8e5322623d8c6c98b411dae4caa898c7650ec249ec7268d390a2a44c45a09355052644bc7c951318eca38740f98e53156e1d9c59787611b6604d47c5904f14c62d7c5c38961195e25a49528d251f924cac813913105fe382272bc76316863cb470e912b1d463e3c08b8e5903e6477c4d791cf129a301c76285270a5e3f5496684f90e6649bc4ec8e5713324b3c9448d6724da4b948db8a6d072e3ed48968ab725922d445a98f65055e4082718cacb1c2e38c298fc7610abe4c7a70bcd872209408671b8c1498ef19041e8876118ee157c38785b32342368493d9098a5532bcc5978f8b182634ac7088fdf230e1d4c3b290e50ece413c53189611a4a3acc944922b15e61d846d98139182634e45af8b871c3a391c0f982c7021e4aa488292cb19024b3c93390211c2e3f72954cad715d6464c954912b1ec60a4c8ef8e371dc238247c98bfd05ee4952897d12f1cce4162838c76518121d9c69e8d6b23061d54790907103ea3872838cd3d20e213d47568e1ca0e334f428a8fb70ec13ab672c8c069e43145439d83110626301c9878f2107a219042c284692226410c7568ed520e23e8c9764fd788d24ce265fd01b180d36767878e671b39322e64591e8a3a34a048808db123a141160fa90449c0738fc7768f6898131ce43b28d3d1ad6460c2968c0909e631bc7018cbf1c3a3f5c3b04c098eca0f443a985151ed232fc6248eed18123582718cad715d63fce5658ad71fca2cbc7f48b4323263aac5a48ff30ec62b2c6bb90ff157e2d5c94090151ce1498e93190fca243448476e4f05a5ca441268bca6d1a2d499693792651a7d34f669e873b0ec21d943ae8f051a7a1cec3b087650eba2b2c4b08c05195e25a49528d6b0a2a460c188831322b60c341878af313b22e1c1e8930f18de413c6d981ed18161d549998f2b0ebe2adc224916705823bcc6ab8ffd0da630bc2978ce91c623ddc5978a7914ca25847e48d251fa235ec3ae8ec71fb238447ef918716be36fc8e7928924564b2c56b8aeb23263aac925913715ce2b4c55f90b7259e26644d14f058ece1c1478286710cde07b46c48f2b0e421d548b38ef90892173c88d4f778ec61c9c81b85691eee3df435286d0985f2b7c5708f5304ae093c6174d3d9f3e1d7288dc7552086446a898cb8716be327c8988b2f05f20bdc4cc916f1a79448624591209de731e463a8f16980b236c20188d89d47040469c532b956e298c4b08fc9195e25a49528d251fa235ec8e79289236a384491589af215e304c6d9813b25ae2534966926f259e29b48828a8125923f9c6c29281223a344a7b2cb5116a645f487986bd1eca32128e8ce7f1b09345e9988e8e9d5b0d5c7568c0e992b32546695195933249b27f3cab71fcd3ede7db87549d433a843b24fb788923eda63bcc7718ea465296bc44925ad3ef699892c8a60731dc981502999d240d272bc52f25b14646336919099170a5469c531ba6362cd2923caeb1c2a45d46275105a59644149234ed3a5163b326c3c9d90eae1d548578d7f24de361c91252c994c63a5496492471fcd48ee91d8766986739647d182610c492fc68e7899b2249465628a91949987330c3ac503599da444c2b4903498e7189c72c8e1c9dfb3bf43b04cc5878a3312697d15d1a5d3e865eb90271f41483e90787509a7731d47844f339ad614b46e851c3a386316a7b1c0ff1b264692697c3110c493c8e791875c99671d4c32c83df0a5a475a84bc75b212e388a852c75b01124292623ce67188d35d626b933309a936e68778fab254a4a24985921f13b226dc94d894b1a7d3a5e5a886bd16a547ae8f58ec70eb944b684d9242a14746149364e8fa48e426e53c8a809c2f1d4c03980431b32021470b4e79a276144c7114dc58eba38e46e28ceca46f190491b532989ae) (ReplayFast.packedGroup 6 0x1d9497081011862479439c915f0ce24bc49ab52e1918a3f144a58d7d1c4e473c4d78d811fa21d54224851318ae1b243af84951d8a2bcc3a88ded25c237b43aa8513092a14b41d783df0cb24ca4664850d1daa11a488952e18ea6236c6b18db91fa64b843aa935526961ce43378671202645ac67a90392256477a970d15f26963c9c88992e1206a0eb48d78d111eda33c29a5cab7249a384453c92e5220a1d4487789610eaa252c462934b0ebe382417e82fb15962e1c5af8a79156e38740448c3b033607b46d98f2d02fe298c6229141185e45bc75b534b93b22b2c5c38b5f14f22adc7508a6314da2a049248abf15a62cbc91a5249a50249246d89267230a361277fc765118a3f146c08c2d215e1d447c7875f1dfe32cc94d90751c4e3f444ec8c5d18be47ac5978ab715e6460c53c931914c635ec7ec8e111b86473c9a58f8f0ebe3bfc6168dfb263234ec33b8b5326aa2d0c55b8c5d18be47ac53c875119664a6c4ec8a63118a3f146c090af20ea389c7e88d7b1fb238445978af31dee473c5c39289159626644d18b5f259e49ca9a5d28922be48ac5c38e0925962b2c17d82fd13322b5c4d18fe5259e461c5368a812502491c55f919315a63aac5af8f2d249644dc5738adf15c245d48f9824f04a603ec72e81952695453e5c3914ea0eb3f14941896112d13e3e7c78f2c9dff2cbc3af8eff22be30c479682c71ca61d7c6f68e0905f60bf483a875323c6311c6c98f631eba043c5f651e38ebe37b470482fb1e5a0b1c17e907515962e1c1618b5f165e3bfc98c8a63092a30b457991e3092a0a4c82c8ea520e5478e8f18cab26a64c828afc4950e0a1ce48af4eff8ebe30b43a893551dfe30c46dd916918564c943a94effa6aa4c64531875f1bda30b45798ef7170e382477f8acb05f60bf4224894d16be3cb416182c720ea4c8277fd3552632298c3af8ded185a2bcc5c38e0915960bec17e8eff188e08dc5af8f2d1ca63f7416182c71ec63d7483a8119129a4c8277fc75f1c120bf417d8acb170e4d5498c8a631bda12546168af30ea22d7c7968e1d05860b1c0f990750ea64524990894d1dfe046c08e811919363d22992cc2526493bde6168dfb1bda12543a891690dda1ce433786710ea645ac94d8c49207a49448b88f6b18de3e346768cf523bd4946338866f22d638740f98753092a30ac39c8751230644ec928901318de3b7c6b58f8d1b6634a48ef8ef7022a2fe264dd03f1c6d41d624a91830a5a329461f90731c0e33c489f8137022641d28f1cf2d058e0b0c5af875f1c120bf417d8acb170e4c645318ded092a30b457991832276144c4a693210a5a329461f90731c0e33c489f813720eb473408a9074a64323147e28d811d8a26bc7e78d7d1c4e473c7ea8751209229e48578ab70ea6236c94d8db91a7e27648da92cf1c22345c536923515022b4c55f924912c23612928c3ad196a12d46ba4d63918a1d4487789af1ac534ee63d8d3aa0eb34046eb8cee9d6f29b47ec8e11245644147ef8ad71d6d41be387855f20de18dc2d9906920ea4372655cf8119a232aa6add0691e1a356c9288d54a4b33a843ae86411c3a39647968f8f24b24c843b09305254d4c863af83d118121d9424a8e1d03e64c847298ea10eba190472c8f2d1f1e496428a8e890e661cdc8f18ded1a623b946378d571ff611cc64d8ce90eba1904676846f23821d828f1c3d11812125470e8e591d421d743208e890e6e1ccc67493211e5a3e3c92c851523c6302424a932107a2387472c8ea10eba190474487370e661d8496c92e309ae346c1d78eb8a3c73b946378d571ff611cc64d8ced08de47043b052a78b664a9a64dcc9b25c64b643b04eb9a3ee1d4a990d29106021d948d181011ca64c848138eb918621d7c8f18e6f0ec13ae67508eb90eb9468e8d183d12522302489987530cb231c4948876126aa0c048998c0907a21d4c32c9065180a19047508dfb1e5a392c8cf8f8f0b963cbc82c4c71892a1c9c6748cb3075e49c49a78e132532439c97a85c50d364aac6388c672296481c7508ccf1ebf186c7af5133981244cc9489183034236fa899c4950e4e33a493890731d421d7470e8f2d1cb23e3c8994c059d421d72948c3d1252230143b18c090a2a31dc39d87651cae37c497e8313262537c639d85151be23dac637849f094238e485d4e578622395c6734c778eca4a446028c770ec5381e8c18d1b1e7931665c38fe6a44b46bc6764e2b9c564892776d1831a3634e277acc691de9467e92c87ef233d4a46948876709463bb462c8c090a2a1d9418b8e06a5233bb462c83110ec936b64b492a4a4e31c9c825520f98c6483a939ca79156e29b468b8a8115ae491c7f29272a5d74b2c8828db124ce47248c292ea9c332d043b18edd1c3249c2776cfdb18b330143b18c090a2a460c1e886410eca316439d8c0718e216149148f6b1dda0c4c3b38dad22d2171c8468df707624a4262ccce9181230143b284950ec61c9c7cf8c590eca1d843b18c210ece3874785875f23064b0c7044c59a0e6412c70e8e5924f644ca8cfcc7b233d44ce3b0864124b233c42ad91331ed9496663d9258a58705740b08d38a18f32cc83e90c6a03b052c776901c984b03f46128f5c9e43460c09d8e2ca64b393c8364bd98c821d5488c8bd90aa64c9275cc7650c820f4439c85c71d72387272bc4a30ecd))) (q (q (ReplayFast.packedGroup 6 0x43048f390e718de319c7af8ede9cab373472a87649f8f37343b2852d1a7642e470e8ea11e5a39643ae8f7f075e3f1c81992c10e4e49c461f86990d1a1a6c8e28da918f631e463a8f831d9618fc9104da98e4e19641d78e1d1cb20f7c2968cf123ce17e46338da89f8f37343b28ea10eba36f48b48b8714c623147e28d81135e3b147e78d3b1ca638740f98d3113b235ec4cc8fc7239e4a248da8fbd156e38443af8a7924562bcc7968b5f2306363462f8c5d18f232cc8f58975259641d46408a6d15024a0455f8ad91c2a3f948c98d19240244dc62d8fbf1f6a49b468a894b129a045c08e811b192136365a18dcd0eca3a843ae8dbd22d22e1c32c8a63118a3f146c089af1d8a3f3c69d8e531c3a07cc69889d91af626647e391cf251246d47de8ab71c221d7c53c922b1cb22bcc79683df0a5a2d7c85c8751230636342898f3112c231bc234896922264bac8718bfb129635f47dd8c8114da2a045978acb246a2b4c55f910125023ed46d8926721453636750875d1b7a45a45c38ab70a5a25846c64bfb822e047408d8f3d17f638d27decdcd1d4238743ae8e591b7a18dc8f24d8d9d42298c7e28d81135e3b147e787651ca638740f98d3113b235ec4cc8fc7239e4a248da8e111b7a2bcc5af90b90eaa253496a90af1b1a3eec5368b2f24da3ef285ed0bd0eb947d68fa90be98b32bcc8b48c589b9b34ec6e687651e1638726e6c7530eca34ec3a891831d421d746e688c51f8a236c3a892ff254a389c8e78d811fa234ec90f8fd31d42298c8da87530eca33247fd875f156e3844640918923061d8c3938f7518422e1c5978b5f0ec639345a08a630eba2b2c9394dcd8eaa144c2248e870d921d7c7798dcd12c21d54289875d0892315c3a991110e72457c338866f202645ac67a903922563f72888c7510eaa1d947438dbd15e6394c4a5875311b6358c4628fc525fe4a9471391cf243e298c5368ab71a2e36047e88fd3236a384476289af21de2d7c70e8b87156e298c0f98d31133227648888fb51d9a2afc56c8e151fca464c68c9201226e316c7498be31ea6374a6e6d1890ec61d744a587650eaa3a1c4628fc511b61d4497f92a51c4e473c6c08fd1243e3f4c53191b5156e38443a98d6314da144c2248c571c422d0499890ef0eca37345c38e4d156e3b144d78b5f1ca638740f98d31133227648888fb5165e4b226e9cae715962b4a8c4d18915e53fee66487630eca3a843ae918b1ff53bfe5318ecd1d2a4b1a664c765165e1d443a990e5215e23147e288db25fe4a9471391cf1b023f4469d921f1fa63a8453191b50eba3b144d790ef16be42e46de8e1d1f1e3cb45798dfb190207cc5368d3113324cc489689d919923ed47668e95258e3bfc55b8abf15b238547f291931fd23aac6e98d3b0eca1d4c70e8f2d058e3a843a890e503e634c43ae8eff0ebe37ec85c91830e7230848af82e50b8e1c84338866f1dc245ac624903d24a24aec7b58cb101fe35ac74e93409ba72e1c925913718b64a744a68513023a045c08d8cb717da35ac07f8f311db211ec67a8bfb208640446e94eff8eba3a1c77f8fff18ce355472f8360a39b1d7c8e69217203e01ac12a8f56a44318d471952958c7e456288ed11d252935d6547913520ee35d26c6d0f3222e04dc7038d8ca1932d445a9917d222e1af48644d8d89c6363292dd193170e496a648cdb3017e32426bac71b1ae9409e6dd90269d6b49bc4b08eb49a2b23144b08fbaa3cf444c1d78727186e479c912907d1a2934ee69d8ea10eb934ee69d87649ab3484c6944d97a26e38548c98d969fff157c31b8ffe9acb157c387927b2132359272ac5b30cb2353c70e4d658c6e157c2d98d651bf649ec72a4ffb8abe3a1c3aa86371ffe1c3c93d8eff18ce355481b83611ff6356481990589fff31ec63a8fff24423c4a69dcd3b1ab646627ffd2211ffe3ca277fcd651bf649ec6434d5b8c6e3a1c2af8d651bf649ec64391e518ce356a612cf2d184a3f728ccd1991dfe1d8c610875f1c12460c9784fbd9f6a3ef28ccca79118a3f146c08ec5135e3f3c8cc8af3156e3bfc3b1875123061c9c98c87551296144c36484491c4235f47798c571c4e444c6ab91cf1ffa1b4c5658c8f0ea6236c6b18db925ca44147e9924d15ae38447f28f750ec630845c38f4f1dba2bac8c98d191c313dd624a83a709c64ca27a7c763205e1c9c24a92711a22113c7a7848b0a5e0eb43688f749c332cbc5af8e18991f125429691e72531477673391dd21a2323c8df5319a3323bfc3b18c211c9a2d04462875126324aa498c8a63215e29e455b84950e4e329481991eb1f8a360476289af1f9e25844b492831c4e473c7ea8fd91c22460c1d792d3170e2bcc5978999134626dc985922b25962d7c7968fe7022e4a044a68a811f764aca954c75325361d8c3af8acb156e42bc46287511f8a4bfc94189d91bfe26bc76288db0ea6389c8e78db9249a38445318c21170e1c9c53c849515e639345a0918312c23e7493792cf16be4aa45978d6b20e649ca664c9af24da258475a52f793324bda96dd2db19d948968899224a5e305740b08d38a33307d470e4d3b83ea387277fc7651dfe3e3c6168dfb0c6e157c7438d651a7646646338d5506c23fec6ac91e58b66392a681c50f0a4e137c68152e19e4e40d277fceff0eaa112428986c91de61d7c24a8c2d2306) (ReplayFast.packedGroup 6 0x489467683ad1a2247ac76e92811fc22afc56c8e152326432c90c913715ce2b2c5694d458e4e125402187650eaa1b2422485131a224ca47d2907709ca12e468d8bed17b240bc67885670ab638746a2868b1cb207b46698cd90d1e39048484bd98eaa0d5483c4f618c2e3d826dcc7530eaa1d94743875f12c21ce43b3873b1caa1b245798e531b7629e46dc84ff1c5227645318bf717b223126dcc7650e721d9c3aa8e870ebe1d4c39d8e531b7629e44a5913911b635cc71391cf135e12547628d811fa2010c55b8b870e6e1f645af8e550d921124289929515e63edc7c48c7f118a358c7508db91e0a298c7e9924d14da38445408eb70ea643bc46d87550eca3a1c55b89610e762d7c4a5852709f244844ec8fe124922afc56c8e152326432c900913715ce2b2c5694eb79dca31a40cd90ad15963d1c76e8eb697b333a45ec4bf7956e252c89c88db1ae637fc71391cf251246d470889af1d8a1d4c8778b8716be1d5469f92cf1e0a29b45409249157e2b6470a8fe52326432c900913718b626647498bf70ea643bc46d894b0eaa42647498fb5216640626ddd33f1c9e36ea5fed12b1a7234a47ee8d1b07622ff466bcded1f49405e39d8b4316be2cbc62c50518eaa0d548284fb38ea643bc46d89991f65395672a87649b7736ec67551a38ea6196468e4e55a34a3954827875c9cab39543b1875d2346405c8778a6519ae2bcc3aa894b22723c9c7438ab71af245748ad83131e7246845c389d919be236c71391cf251246d47088b5f1b1e3e34565933d118a34fc9678a6d1a2e35dc9458abe9b1f2adc532875d19ae0c4c4ec913919be389c8e79289236a38448ad8b8722ba1d8c3af8fa91d8e2bcc6758e371b2629e46c7922b15964b2c6bb8abf216e4b3c95b926f1e9a42fa6bccea10eb9459e8b38f2a9e4f39543b18dc3234746943ae904f0eaa37363a986591a3a3ce492cd2591b9939563ae904f1caa4d543aa91a31b863c9c39384951d8a26bc61087670eba3a1c3af8ab7129644e4021901721de07b45c38a6519ae2bcc5af8d7908d6387479591131eea0c3c18683131e720b0459791a113b2236c66f8e271e3a4a248da8e111b3a38fc1e884f322d623142b48f8b259e345c6a08195225215a48b3872708924d540f6905303f6476c7878de51cd647bc73386ad0d1a09e4712829109b2398412b8dcaa2532b2c56b8fe5230e363c565875d1d0e1d7c13881ed225245ac2b4831313b20c3c88989610e4e3ea480b90ef26aa443c1e888c507ca2cbc55b8a6515e6187c53c90b71a0e2afc8c28e1515a636148c98f871b49443e712910f0ebe0bdc6db8e250762095c5ea8f5b17ea33ac03582e71ec640fc60b8ceea21f443c7304d419f5209c40218d391c76304c6a08f6319d6033c6cc914900d23de417b93349b3b1d54610876703da3cac8b382c11c3a0c4c187915d1d0e1d7c7d482710892144c021901726aa4aec7b580fb01fe3d8c6b58e3719d633d403490431b3a15a48178d41183a033c0698f79188135e69aa87551e4e1c9c24a875d1d0e1d7c13884490a26010c0f68c210ece3874795915d06263ce489e8d7922ce45c47548d6b1c1a45ac60991131e4615a479a510f849e443a8d1c75d209e1d543a9865918421d9c68e8f392346373272ac75d209e3952977c31325dd342e12a8f989cab1d5472a8e210e4e125402190ef0eba3a1c3af8ab7129644e45a08ec703da30845c387671c9a299466b8af316be342c8ae83131e723aa48d08f2b13b2337c46d89612226459c5978e272406010c80b81ed0342393c909933f19d634a46c98cf9037642147d18f1b19d9480e7ba91cf251246d47089203135e236c7628af319d223147c592cf133229b468b909925464552901d03719da15a490183d1118a3e2c9678a6d1a2e45549458abea40727644a591391c4e473c94489af0eaa144c24a896108922d0472692bb1ed6346c6b58f7d205e480c60e926f118a4b3c6c28a6d1a2e3a52685cf9f0eb94a8e7da92a29e370eb42fb4d9d9b3a3c6a74ace951a1539563aa8c210ece1d4c32c8f391f8e34727c3cc5b15ce3efc62f8f5297ab1d7c0348bd5046e0b747c34d1d8ea60f7c68e50a9935e3b148544c1d86a232dc2488c1c9ef73dfc7964c6ba05e3c3a86ecc6d21a5468646d8961259940e66b590391e620f948d050998ea643bc46d8f9d1d153ce624a852d1e71372639d8f2ca57f236c4b092cca2a31d9c5ee8fa1029a454495f8dc8a52b1ccc94a52fb892a1d7431b87610abe1c3c7bf92fb217a426483490dd19e240dc2d0859f18d63cc428787730e323dea7e3d1a31a752f866b9926f12c24b328d0c7610d9211a423590eaa1233e0c8484d1f9a3e4682689cf6d19e147d6859920323e944767da9100a41f1d441e18c61241d426e84d92c6a3a326bc880928123a23614630911ca2c344fc8b05049a0923ec2997c50f265d2fa65f48be71a25317e62e8c5f23d52f7e5ef8be11a2534ee6e691a4a41348245374dcd9b9a34ec0a6814f1fb937366e6852d0eca34ec85c875123060f7c7e387631caa1d7c1d7865925821c9c8188e131a3634e494c836319664bd405f80c10172430461b8bf319da438c82f8dc1096a12dc7b9927b1de54a6669d8fc70ec642e46e691830e4e0ebc7098d1b1a7205b429692c10cb20f7c94c85671f3e1d742ad8e1d1cb2)) (q (ReplayFast.packedGroup 6 0x3414738500da01a0fb46b34e8592c23f24772894d227235fc7138fd118ae1ce43b2873b0ec63b0453191cf1faa3b144d78b2f1c3a2d0c5af90af1ad613e42968e8513b21d4c46d92891d064b348da926f259e29b4998912d1f1a07cc8ef8e37182a2f9c5f4920523ff298c5c38af3133249b47da8ecd1dfe47fc7b38ac09dcb315c39c87670e761f6472a85131dca455c7e39041245237347d08dcd1caa3b948ab87d918ae1ce43b3873b1f8e41049148d6b09ea3a9c08b8f2c9d4f3a9c65b8d1b01fa1d4c8c8909319ea3f727d0d01d1e62410c67a87651c3a3cb47ee81f302323e826e6ce551dca455c3ec8c570eca1ce43b3873b1f8e41046e687271c4233b41d680431e5a045c79e4ee59caa1b2462b87390ece1cec3b18ec11e5a38746fd8117092a3b9423d846b08d213d4643875f1e1204041808e2d184e30c2784c73b0e721d9c7968117023604743b28dfb1d821b2439b87d9252a37345f68d1b25c64b6483b8f091d96154c8088ced1d62370465a4ee598ae1d9439d87390ece3cb408b85130fb237347728d6b196d3b96772819b1e3d309e6138bea98af469472a87550a26112462b8fb722ae1d946dc8dcd1c42010c984911322d63b547d18d1103423562688c94b227236e472a87550a26112462b8fb71c424c2446d8d731c4e1d946e690ef22ae33b467488c51a7e3acc6c08fd1222645ac76a8a790cae195491483ad00861c9c7628c21170e25847438ab716be1b2494a8af3135e344499490a909ca3f4c9269179133238447d98d6d22023c1455f8ad91c2a3f948c990cb1e7a2f6476e8acb24c53cf679e8db31a3635ac7d24fb78eaa1d94743875f1f6e368c6e64fb78eca1d547438ab71b723954289844918ae252c89c8af31d8a37348778fb708d24c2446d8d731c4e473c714915b06262e1c4ec8faf25124ccc99e88c51a7e4b3c8db8e1114f23c144d789610eaa23143b28e87156e2d7c5658d7713322afc84c911ca667252c89c8db91caa1d54289844918ae3edc234930911b635cc71391cf0eca38a418989d925123ebc8ad8b872226373402184951d8a26bc5a189611d0e2adc5af86c9252a2bcc6b584f30a4e14bc9998db31daa3e8c32a91151a5229e492683b11c224784720917921a623146b18fb31e0a440455f8b2f22a9478638d91e09c5339543aa85130892315c7db8469222636e498487651b9a010c3b189611d0e1d7c70e8e291cb2298c60388c514f23e2453c8db91caa1d543b18e1d1cb2301c46287651c52298c289844918ae11a48899309092a3a1c57984f71f1a27648ef8bf719ea433a7c4cf8909fa066c6198bfc9f1312543aa87651d0e36e472a85130892315c57989d91ed62fdc1f290cf8e42433a7dbc7550eca373402190ef1d8a252c89c8d81135e3f3c24a876312c23a1c55b875f1b722d7c72a86c90892144c94a8af31f6e3e247888c7f256a380c4628ecf11b635f469f8d631c4e3acc8548fd3236e384479f8a791e0a3c04187830d22b60c4c89e8b8713b245c49978d6b0a5e44846f1912b1fc23ea45658a6315ae29b45758a81204649246994f019b721d5428984951c063954364844918fe1d946e680430ec63a1c3af8f0114f21d943aa8dcd0a26395436484491e223b3c79f8db9092a380c63f8f8900861d8c4b08e870ebe4a546b585270a5e378c89591211b262b2c8dd8f251b6642b40a981431c8a37b477a92f9265146ee3aa87651d0e2adc6e6894b0a2639547db84491b724ad446d8d63227223146be8e2721de34fc75990a91e0a2b5c5758ec51b0226bc7e78fd3236e38447f0849516be315c57989d922e20f948dd8a6314da2a049248abf15a62b9c81190a7170d3c0678091f7033631a471d90ad23be346c722815319ad429e39085c7219d3cfe02181f71e7d3ea63b1827103da3ea46758069214e3d0c60a80d501a63a7410e81bd264e08328ddc76503da3872641c7670946320a813c7670ec630c472990269b7336e43aa87650e721d9c3ec8e550a26112462b86c9092a373429683af008646ec3938e2125a62f648f351bb9b720ebc29687650eaa1ce43b38dcd092a3b1432c8e87156e1d7c4b0873b0e6e1f644a591391b023954289844918ae1b2494a87631b46387475089af1ca639640f98a631f9e46ec4ec8ee51af611a48898e4b0c6a19044628d3b1afa3eec2088e2720a243248e79289236a384480b84951d0e1d7c23a8d9b01fe2fb424992d11c81366e72c8767092a1b2422485131db2364c67a90430aa63c2483b8d9b252e39ca80bc97524de4b3c5368d17202e3b347da899924d946ee3b391f71a6246ec7044da38ec6368c6dd4db98ea61cec39b87d91caa1d54289844918ae4a5424a8db91c42455c9128ced19ea32d41d6921909ea351499f8fdca43339543aa8513089236e424a87530eca3a1c3af86c918fe486499f87390ece1cec7298d9323ba327a90ccdb914f2252c89c88db1ae6389c3a990ef0eaa144c72a8fb7118a34fc75986c9089231fc62b8e2122ae1f6424a87651d0e2adc39c873b1ac642a490c87550a263954364844918fe315c71091130e4e125439d87d926aa3a8497083ad235e344467885670ab617dc866861d1ec1486678292190e763e7a90cca6314da2a0455b913911b635cc713875321de34fc7598d811fa242a47e9924d1c221c9c5c38b5f15e6) (ReplayFast.packedGroup 6 0x2adc32b9115225a2afc56c8e151fca464c7f48eab1fda2d245ab8e991c3637d49358d5d16aa2d1459a913718b63efc5478f471aea44d483b91270be23f32811ca79234a315c8278a6313b235944a691391afe389c8e7928924562f9c7d791b516be1d8c65890af1caa2bcc81188c507a214546748c07267a4a8499c8e591bf635ac46d92bf0882329c187830d1d0632dc5f08d2b026a4b3c536912d150238c455b870f0abe3262811ca7918ae413c53189d91aca253489c8d7f1c4e473c944922b17ce3ebc8da8b5f0ec632c4021849512c242bc72a929515e63eec93792cf14da44b4540902307be4d241d79025156e345c5658d77157e4a047a38d750e4a3292811cc57209e298c5368b5f21de3b144d78be712c242bc57988db1f66440477f90231d863f845658ad723f62b044cc8e92a047413c77f8a6316be43bc8578ab7157e2b6470a8fe52046316c4cc8e929acb315c24a91a517ce39542898449208e3f5c6b28b870e0a30ac08b9039196d35967438ab717ce3ebc62b904f14c627644628fc5215e41d471391cf251246d47088b5f0ec632c453c90ef1d8a26bc4b08af311b63e7475a92cf1a2e29b46b28abf15b238547f2902318b6468c5ef8fbf232a3ed28d1cd2b23453f5e24a8ce91fae4c32823c3df0a5a411a6b2d04f215e3b347da899924d94bbe18992ef03e63872760c31325de07cc70e51a39fc22bcc56c8e1520462b9c5658ad2a63b12547108ea9208645ac98e4be797ce468c3a986591a39468e39d87390ece468c760933f0eca39547ee8e4f1aca1d7a8d1cbe72346315c39c87670eca1cec4b087371dca35fc760904f0e4e1254726894d1caa4a54579804321ca3dd48378b41182a2f749778dfb1e5a27647f389611f923b944a691391afe389c7e891cf0e721d9c62b873b170e3b048278a631faa1d948728c1517ba4bbc4ec9289236a41bc5a0872700863dd45978e4d16be42bc5798d6b0a5a3a0c65b8c1311b634ac09d92cd24ee49bc8f592d514da4cc49808a7915024a04963927515962b5a7f3d27123d629e47f3918b25f53f9e7e491391c4e3f448e7904f14c63f5494491b524564c045978b5f170e2adc9658fe725022a0453692cf1332268a60ac73b1bf641bc5a08c570eca258439b873b0e721d9c5c38ee51afe3b0439380431eea43947e4894d2272389c7e891cf209e298c7ea8b2f092a39345af8e55252a2bcc70e8f2d1fba07cc67a92ef13b24a248da8c1524e24bec8f58ab725ee38447f389992502268c96a8a6d14f22a0260ac08519ea315c3ec8be71d821c9c0218f751caa455c6b584f50a5a3a0c65b8c1324ae04ec60a8ced24ee340469a506f98ae1d944b0873b0e721d9c5c38ee51afe3b048728fc9129a44e47138fd1239e413c5318fd5165e12545af8e5515e64d5470e8f8f196237ec0f9906f25de2adc4ec9289236a384494d8f8d133249c44d18f4723e64b545368d171fc2461c53c8a8125022afc56c8e1523263aac925913715ce2b2c569529b8e761ce43b38e5518ae1d947c78961170e3b946bf8be71d82413c9aa8dfb20de2adc7e4894d2272389c7e891cf14c63f548728e1d03e64bbc4ec9289236a3844658872700863dd4597849516be2bcc8ef92f719ea26644d192d514da29e4540929b0e7637ec7c793551eda1f646b584f5196e495c09d903524ee34d294dd2711e8e47cc9408fe1157e461c56c8e1523263aac925913715ce2b2c5694d359a6a33c296ad2cf25aa4a6c4ec4ec18e721cec72a87631bf63b048138dc30ebe47943a94ec197ce468c3b28c570e761ce43b387631c3a07cc72989611f923b944a691391afe389c7e88ec114c6473c7ea84951d8a3a144d78b2f1bf639547c78f2d16be2e1c8578af321de32c402192ef13b24a248da8be50a1e137c9718d1b17da34e409d81370226043c08a8acb1a0634ac06b8e371eba26646b392d51b820fb453688c51e924cc489680bf1fbe236c7d99187253a3b3477f8df29c6f035c0f984951c6e353c806875e97cb25847e48ee5129a44e46bf8e271fa2315c39c87670eca1cec3b18ec114c6473c7ea8e1d03e6394c97789d9251246d40218cb11d8a26bc5978f2d058e2d0c5af8b870e6e1f648578e55252a2bcc5f28cf701fe43dc60f8acb13322fb40d28e71134604dc9678d2b14da4cc48968fdf230e4204755919315d62b5c68b8eff156e3ed48c593431c092f964b08fc91dca253489c8d7f1c4e3f4462b87390ece1d9439d87631d82298c8e78fd51c3a07cc72992ef13b24a248da8043196212547428b2f1e5a0b1c6fd8e551f1e2d0c5af8b870e6e4a545798e3717ca06940ca92051f9244e47138fd10eca1d8c7608a63239e3f5494491b51d8a26bc5978f2d058e37ec7c78b4316be42bc96c84e520ee231489a90bd1f762adc9378e11259e29b499891ff22fa3412902d2e31a362fb40898115159639c46a78ab725ee384456b9275026e34aa5f2c9611f9244e47138fd10eca3b0453191cf1faa4a248da80431c3a07cc76289af165e37ec7c78f2d16862d7c8578e831a7232dc68d8113022a4b8c96c84e520ee231489a90bd1f761d7c55b926f17ca3844967920514da4cc48ff51e58c6e4792702ce0524d9353e2d98637217a353c8348fa322c23d1498292a6a5ef2adc97b8d1697cf1ce43b3873b24b139c68be8e971a0b)))) (q (q (ReplayFast.packedGroup 6 0x30d461c915100d23b6c7aa8ceb1cce33cc96d509598ae415472a90ef0ea645a43b3901d13b2236465790af12c225a49418e2717ce332c2e285c907be36fc6b58ee320862534966926f1d664a242e593491b0e413c5318a6d26622adc4cc8e892022301c4628cb9236a38445af81a3195a2e1c579909518ae43bc3a98659227e460c68e50959a5642547d88ecd157e3c848c192591c5a0c348e6901514f24a12790c7530cb23472926d24d1e424aac65953078ea619640998e2d230634728aac9d9195e25a49418e27259a49bc759928924562cbc726909519de33f463592cb22aa2afc9408a8114da4c1c87d4c6b951e317c2c5858918d536fe877875317ce39546df8c5720aa3f2c8b48767203a332c2e4924d1e423bb4659c75307be196424a872719660ebc29692771dd231949a6524d8ea6196468e4dbfa1de1d4c32c90551b7e460c68e4fcb98ae415472a90ef0ea645a43b3901d13b232b446c8caf215e25844b492831c4e2f9c9a48ab70ebe332c2e485c5170e0f7c57987630202266456591251f964a2453c924d1c223f246b5819303463b8c8218b5f209e409c4a68a63061a4b346c38d1714da2b5c5408ff315d6491c62e8f529f931d4c32c8d392306347280ec313203943be3b2905521de2f9c4b08fc918ae42bc72a8af31f3a315c82a81a117ce39546b28c2122ae1d9c9168e4f195a4514872933f196e3b648368d93027204d495e8cef1b3201ac0388e3f248a161c6fd8e4924520c3c1868f4b0a2a3afc6c8923d1b9e3e627a5c113022a01ac7a58dd71a1643c2922cc071d1218dc8088f4b057e0c3c186923d23993e763af8ab524823b0c9a488c514f2236c7ce8fc51b863a1c7d58acb248a49bc3b1894d1c4e3acc7d68c211cc63f448388b87245a3f4c9268d871c223c147ef8ad715d6464c8658b5f24bd38fe1ef8e3f23e148f613c923d184649f27a5c11502263d2a6b2d0551b861d8a82acbe718ae39548d290551aca1d9282ac7530cb245a466593491a3a2e1c55b92590eca236465785c5092a1d4c1ef85c90a5a41546bf8e27239e3b144b08fc9135e3f3c857894d259a49bc8548fd3075e3af432c8d1d15e60c4c4ec8ee9259e2d7c82792f5236e1d8c708913f1596298c4a689af13b24a8475792cf118a4aac5368d1725c635dc2708abf252632a26b2cc57008635943938f75092a44348f58c21170e29e487791a5135e2f9c4b090af1caa2bcc5af904f14c64bbc4ec8faf23863b045a08c57209e298c5af80431aca1c9c7ba8495221a47ac6108b871c9a29e45f390af1caa4a5457989d91f5e3f6483a83d119d240b499e92a11fae4ce429788db129a35fc3368caf17c2389c5978eb321524b3c9158a6d26022a04940909b22aa2afc55b870f0abe16cc6c592e71d3d41d653c8c57008635943938f75092a44348f58be71f5e3f644ec904f14c62d7c6108b871caa43bc4d78961215e2bcc4628fc520ea389c8e7928924564c0475a8ec326923a1c46d894d1b0a43ec53791011dfe3efc7f08ac115b238548c990cb21fa44dc5738acb15a53ad662b80431aca1c9c7ba8495221a47ac53c8be71f5e3f648278a6313b223147e290af20ea389c8e7928924564c045af8c21170e3b144d7896115e62adc9658eb5075e411c79e894d026e04cc7dd8d2b1332361c7f0926d1f6a44047df8abf18b62b646cb4eb598ae010c6b287271eea125488691eb14f2413c53189d9118a3f1485790751c4e473c944922b156e4b2c5f38faf1fb24c045af8c21170e43bc76289af12c22bcc46d8f9d1d6a4b3c9048a8125022afc56c8e151fca464c86590fd226e316c7df8fb5133249b28e1cfd90ebe2ad49208ec326923a1c70888c511b625346bf8fc51d6a361487d8e271d6642a48808fbf1a2e2afc80291c31fc22b6457691371abe35bc865900b20122b2c80152efa1ca4bba760cc5721ca469476091a518ae413c0218d650e4e3dd472a915721ca12545f3935519620f4428a8ce9180e190499e9173267239642c38dfb1c9235ac14a8f630882329c187830d196e303493e8d47263e04ec09a827924ee458c90b8e5b19e24c5c1a9901f1e2609546a44cb19caa315c5f380431aca32c43939157092a4a5432c83df19960ebc2968eaf25ea4b0461f85c926523cf47b58c6f24a61a6434684e5027610446868cdb20ee3e0a658c8db1962455c24a8e211d524c748b5911319ea4d5c76a80ff052a3e8c76c927c996325346588faf13b2413c5318c21170e455c53c90ef092a3b144d78961215e2bcc4628fc520ea389c8e79289249a48ac7dd926f259e48248968fb322023bfc74985b31d86462c7f0917b22d6495c27992711e8e3efc5608ad91c2a464c86589991d862d7c8038ae7226e35bc8058acb1f713a4e55b88c518ae3b144d78961215e2bcc7d99101157e2b6470a8fe52326432c62b8d6518422e1c8278a631332236c4628b5f21de3b144d78961215e2bcc7498c5b226e35bc925510da4ee49c409d8d6b196d45ee8bd910d194e4c7a7c1c6c31f0535968d28c5721ca3b045f38faf13b2469462b904f14c62d7c3b18cb1168629e402190ef092a26bc4b090af1caa4a545798d65129a35fc89c8e27239e4a248da922b20462e1c390915b0b8e457c8b48dfb1a9619bc33888db165e23148b58d8521f643b4313910b1daa29bc8808eff0c6a) (q (ReplayFast.packedGroup 6 0x4c04965925aa4f349e46b7531b96ae393498d52159d563fc47268b429da31d9c24d91a98ece171c39091a898a31d9c3908c50a1071d9c390908298a316dc77c4fc19f8231427f7c19b1c753f3e55f919315a63f3a5f3ceab166a3a445f38fee9adf48c45ab8e991fc2383c8c38b351ade2d1476851d78cb2475a7d3cfa71af9312e877875b18960c4c3b24c4b98963e7c3ae4c4ba1de1d6c625814b242a1d92625cc4b0e4e36ac1d7906921de1d6c3b28da70626387c72986590b6618dc87c8c3703e634c48fc8451213d41a6877875b0eca0c4c8348c4b21de1d949a48dab0eb60c4c3af85cb046a08dc6da8e1d0eb60c4c0fb8ed91a6233dc79990871b7941a68348dab189643bc3ad8765269230dc39383af062619640c28d37217a34b4608909f011e354c68d8e071c8e3f740878f5ca0d341a46d58c4b21de1d6c3b29349186e1c9c1d78313235a43a467b8451213e054c79251ad8ec21d548d684490d9236ac62590ef0eb61d7c3b29349186e1c9c1d783130cb2388c608909f1ad6066c6a98d1b08a239a470385c90b8e444c95690e11e223c6473c813f028a023c7788e471fba0be46268f5ca0d33e7c3ae50bd8eca0c4c0a881531e49388e87787650eb60c4c0a881531e4946b6877875b0eca0c4c7cf4ddf9b2a377a69bcd3721d246b42288fa4a4bb299468b925c986f171461b4db59b560ebc877875b0f36022469b86591896172c11a8e691ad636d26dec3af0cb230dc8748e698e4e39a47d24c4ba1de1d6c62583130ec9365629585350ee5312e62585b31b2a36ac32c90ef0eb60ebc6088d6b032e1d9470e8f2d1b7a3a8472c8f7f0eba18dc8fe862d1a6e388c696913b0eaa1d8438790bd20d2157c84b9089198e33c477e906b262a41349918cdd092e1ca46f68f3b2472083c301846d0b5e3fdc2384c4b8ebe36546d586590ec643bc3ad83af189608d460881971ae634b49468d3701fe3d746a98ded213e381c0878f2c9ae743bc3ad8d950ebe312c11b8c110336236465781971ad6172c6d583af1b7a2bcc55b86590ec62d0c56589db0eaa252c6b98e271bfe473c9448761165e2d7c7968ea123be1d7453180ff1eba37b48da90df1c22378479b8f91188630641718ff51c4634dc6ef8961216642c49668a7924de4b3c68b8fe3230e453c56f9175189d3fd60c38c4d989a3fd46a64c4b9b560ebc3af8d950cb243bc3ad8c11032e1d9470e8f2d03e637b484f8d1b189634b49468d371eba354c0878e0698973654877875b1822065c3af8ec5135e066c46c8caf1b02276c7508a631af62d7c3b08b2f032206746de8af3156e2b2c4a58d731c4e473c94491b51c22312c2e38ef113320bdc17c89a322de4b3c5368d171fc6461c99b8abf250229e45404c4b9b560ebc6ca8761188e43bc3ad8ea10eba1d947968f7f0ebe37b43aa84491822065c84f8d1b1c3a07cc72c8191033a066c6b58dbd0cb24bcc86f8de11e6e3e446258c4321e245343b087551a361d7c0c390f5213a31346e0824f05a247547468f50a29b388c69b8d530c5a45346ef849919464c8c2a9859125563c62746ce8d1aa13656877875b02a2054c8ef53498eb6052c90a505598ae41527f6d2311c9a3fb26d5c75321de1d6c044875b03361d946d58313210e054c8ef533795962d0c5698e55232648c47f8931b266d3fb67f69348a6372d0c3b18b5716b22d445a990b1168a0ac498d50efa1de1d8292ed0b724b93e9e7d38d9499f74a0c6fa525d957e4972617cc2f19f634aa99bce91266d41569418d82a2d32b2c92ecfe315a6461c72a925c9f5735cc7d38faaa4bb3fb48c9925c989f345c5368fe31502461c7f68e911b064a0c74c8b572462464c8478fcf15c22b4c3098c4e999735ac798525b9fbe423c8c3925aa6933a445ab9337a66e360a7f7cb571bea4cde74c92829a572b7c5708d2b04ae093c99b4d6f9ade3fba5f3cd6f16953aae7558fee9cab2b645764fe395ae3f8a7e7cad715d936066c08fce9fa336047e84fc3970a3f0a7e0cb851f813a465c38e9098af2e1c7e15283970e3f028b9d1730eb549966b992649a7b34f43b2508d87964232798cf310eb53bae2538eeaa0830f9c8204d3f9afa34fa8fad1f521f543be87787649f573eac94150efa1de315c18891a498af36f4877c76521de23646578c57215e25844b492831c4e39545f3875326922adc66585c90b8a45a45c3876707be4154579901d195a27647e58dbf1ad6068c771904316be413c4a68cb914c64b349378eb3251246d4708924d0b0e38e4914903714f23d0428a88c5260e276446c8caf215e25844b492831c4e2534966926f1d664a248278a6314f248ac2e48587206e396455b8cb9236a38445af8cad0ea63cac65389991b0e0b0c1638f6d14da2a0493f88d9195e42bc4b089692506389c966926f1d664a245318a79245617242c39037156e1d4c32c8cff227e47648c18ebd1f6232242f68ecd18d62b847cb527f9a5649fc5f481cd2502484455f82a920924a1293fccaf12d24a0c71392cd24de3acc9448a6324562adc93f8cef1f6233f47668c6b1f2d4c1e5a0930722aa3404863524d9caa2f9c877875318ae41548b48767203a332c2e285c907be36fc6b58ee31f964934877875307be2f9c74490111f9639549a4875f199617242e585c522d21d9c82a9355212a073490886ad23a6) (ReplayFast.packedGroup 6 0x1b7484587650ea21bac8ae91b922763b243ae87590dce19048d990870ead33568ae8dfaa3671d843a891b320b649ec81d508ba1da422c72c915d1c39422e3a8875d21da41fc3748753246e422c3ad503b8ec21d7481d8cf10ab6335283fc7590ea21d74320907f0eaa0d5c28f90630eb643b48ae87610d9211243ab8f17032e379c82e8dfd22861d7c55b905118622b2c6be8f0d0ab633c46368cb69afb1d743b0894b11861d444b08fbb0eaa0d5c5af86c9165e276c5318fc51afa389c7e88d7b0eb645743a988d9224649947599289236a3844786855b21164d1457990fb14da26649988fb11da5418e83f87590eba1d443aa83570a3e1d6c876915d0ec21b2422487571e2e19048319087033646cc8a18dfd20a2406c6668cf118da32da831c7590ea21d74320907f0eaa0d5c28f8deb0ec2418c8768b5f1296230c4b08fbb0d922cbc4ed8a631f8a35f47138fd11af6473c94491b5135e45743a988d9078a3dbc1d792652286459455b92cf1c2229b468b8be71fda387480d8ded199a4704957907d1c024d14650926109a63b347998abf04ca4ac45798fe9266d3fb683f87550ec2276c53188c31f8a252c6be8e271fa235ec3ac91cf251246d43ae87531ede2adc708875112c23eec46c9265259e345c5f38a6d224643b45af8b2f135e1d6c8ae908b15e6461c7f6919325622afc9248a791501418e87687590eba1d443af90630c46417283fc75720fe1d6c876915d2372066c9a84e0b8eb21c3c7055351a6a2391a705c7510eba1904876915d0eb20e5c705855f1cda111c2208f7b192a347a83fc7570eba1d64876875320fe45743b08751248230c45af89db14c6230c7e288d922463eac7138fd11af61d6c4cc9125251246d48578acb165e0f148b2908b15e63bfc3b18e4d16821d443a9912311b2298c3ae88c312c232b46728f531c5629b4998912d1da6496c7d88dd11a2d41fe5658753165e1d843a8912311b21d744ed90ed22ba1d6453188c31f8a26bc7628ce9075e36046bd907f22ae1c9c3ab8961215e3eac6728e8b1c4e49bc8e792cf251229b48da9331225a4abc5af8ed31a7a2bca83fc7570eba1d843a8875924821d943b190ed22ba382417d82fd20fe3cb472e8f1516be276c5318ec511863f144d78d811af623643a991231f56389c8e79289236a406c5a18acb0cb22cbc1e291650c8230b45799107156e26647088eff1fbe4b3c8c38d17229e2d445a990b121e61afc14690671ad638f2957c7610eba1d441e291650c824d547c7901b1eda41f49578ced069a436c76584130832399482c927719461c243858ce11b2a3e92745cce51d8a1d443a9912311b2276c4618fb513323a2a6e8cdd1156d40a63b187270eba156c8c78e7d08a240a2690cd210eb537467b7894c9a4334840cd8dd0a1db1d843a8875d21da192c3ac83970e1e1d942d9919d0c0a46ac18883130eb614541e8933918fa11046b851aba1da1d443ae864b0b6646ac9408764a35746ac3a98c7323660f4484387569dd71d443208eeb082638e486d84410b1e16347f550eda1da1d443ae8e0f0eca1d5c7448e591c3a1d743ac8e0f0eae1d443b290ed1d12161c2c2876121861d8c7268b41156e230c7e289611f4e389c7e88a63062627646bd875b07a214549148f6b181241044a68fbb0eaa42bc9378eb3251246d47088a79245640ac8a28b2f16be2bcc67492a1099e133481b875311b6463c65b813b24ee3d1c73f92cb21f629b45408acb23e5430e3a883130eb60f443ab8e890b0a14542c39229020245ca744c641180e3a243ad91b30626430a82dc75d20b61d428c6c7050b8e33a48c68c53202543b687687570eca1d6c18987510eba383c3208e1f1cb232747078e1f1cb21d443ae8641078a3a2264ec753210e46cc7444e1f8eca43b43ad83131c3943b63a8875d0eca43b48ad8e1ea67333a499c50ed8eb21d447078af30eca2adc3af875d19d2301c99c8e590b0a3cac70e5351822632da8e8ca7914c61d744618751259e29b468b8a8117ce47448c38abf1fda3da695891929e57298c4d788c31f8a3b146c0875712c23e9c7138bf11faa29e45af875119d212541e885150eba1904189830d061e3cac4ec92a11ed23dac9a890ed1efe4a243a988db193a35ac2978755129a46d40218761165e32dc85782c31f7638446099159026a04ec617926f259e29b468b8a8123a22afc95891931ce239347b692771fc239fc7a39001200939c63b18b431ce245a2889d15722263d649148c1aa0cf1d44833916ca0831d44320875b0a2a0d5c8208deb181d416e1a98c8520b6488a707c76503ea0c4470e5281862234f26f5c751071637aa8f9d1f31e8e423c9404d19a11e2b4c8c98d191c1d4cde59793369c1f383c9478ff11d2237d49418e99165e4c6a958d2b11ca92f9e5658fe29fc33f84707918717cd45de8ab91769dff1d443a9912311b2230c4d18fab0ead41963a9865920c93b4e3b18e4d16823b4c77f8fe324b6461c7618fed156e3f3a786c75d0c82406c7864e8f918623646728e8aa43b48747475281a3264a0493c52f38b8e1c849795347a68e4d4290dc6590b8e486a8d3d1a71bb5440e88187649c3f387c7ed8eac9d77099c7ed4c5398aa314c1e78ebaa2073b6470f520b8ea20f2c9054ce5918633943a85301a60244b476391029fdb1d8c5a08fec9adf))) (q (q (ReplayFast.packedGroup 6 0x4cf66d78ea1267a49948ad8764a67b36bc7cf875911863f143ab89611f4e389c7e887630eca49946d78b5f16861d448ae831306224a8499e875b13b22bcc46d8d6b0fd24c3c92e8469267229946bd8a791d8e370c743904f00862b2c7ec8761165e2fc455b894b18264a247088fbb259e42da92ecdaf209e1d527a9cf53232542de53290b724ba4b7c68c4fbb91863eec3a852659b5e49948d3876503da3872783c76709363c1a932c7670b8e1d843ac8ddf8ece1c8424d8cc4a2fb1d4c8be90b11bbd3eae7d587569f773eec9324daf8eb21d743a88daf072e420c3aa835719c634f46f487649a7b338c3b391a71b5e1d643838d3d21723142671d0830eba36bc3ac875519c6417469e875b02a60544881505d8ece1d943a8875d1b5e1d64841875520ba147c1ab8e472336482c1e78f7f1b89420e3ae8daf0eb2420c68787510a2a0e5c3258d3d21721d841e88c7d0e1e35a2841c7651a7a1d6c841815302a2415418c91dea1071d746d787610abe1d9c82a875b0eb234f485c8751210633a496e92c4a0ab34f43ad90b90eb236bc82a815302a23b641898e1ca0ab1d9c3838c509b5f1d946d790550eb61d843ae87510eaa0d5c3ac85150c8239ec6f591189b5f1d4482a875b07a21d6428a8daf1a7a1d5c78591c7180e3cac02190569e571d6c2968752980f1d743a890550eb636bc785831122ba301c2c28e5915e634f41758ab70ebe1d6479593389e1741543ad8daf0eb234f43ae87510ec2387472c81f51e16301c579920f20aa2d7c6d787570ec22cbc70e8e5903ea34f4785899914c607cc4618fc512c23e9c0fb92b714da1d443ad83d10eb214543ae864120b6330c88b89d91c4e3f446bd8bf1251246d4998930122462bcc55b921d17ce461c6748ec5180e1ce44d790af21723cb47c7926d0eb625349888e7b2086332c65b526d9f7649b47da8ecd157e4ac48c98eab1d322d5c9188b4326aa49dc689512394c62adc4ec875711863f144b08fa71c4e2fc4944921d0eb21d446748ec5135e1d74320875b0a2a34f485c8753224619642968e4b1f6a347479885c51d9a4aac6378c5922ee2d0a907c76324ee483a82acdaf1a7a1ebc0a981511db238728cbc7670cd2465a6d7c7670eb21d843828d3d217236bc3ab87510eba1d6482a876118a61d6c3b387051a7a42e48fe819b196e434c3ae87570ec2314c3ad819b196e3fbc3b38ed1231a4b14792811318023752869c75506ae1b24224851f21a62f646368e750ab6349c77e51fd8ea241543ae87590ec2314c3ad8ed120aa47f43a94daf8ec619a438e8daea3fb1d441e287610eba19043b387591a7a42e42e391fd218a404c8b250558ece1d6469e90b90eba1d4482a83d10e7214546d38f6b1ad637e475d9044a0ab369c3ad4e999d223a6482a873b19f5448e4b087570ea21d4c8918e8e9a33345c5f38abf1a3133163b38cc51e0538be3b385c70e42469c71791a898a71d9c38284a30e7219042e38c53247637dc77c85f521194b7696e90129a7b34f466a91a50ec137e63b387391bf2486c62a8c830ec13d4e7a9908e9a7b34f43ac4e7b8eba1b242a98e7a998b1ffc77c51658ece171c3a886410ec21c148b28df9198a48dc8fe87310e6a39642c28eeb1c7247b42208daf1f021c5c794923f19a2163467890d921b534f63b08cd50eb634f4768c7670e0a3b4269eccd50ea21d743b087670b8e1d6c3ab929f0eca1d8c70e901b1a7a07cc91b87531fde348294fc7670e0a4a7a66ac75919aa1d843ae875120fe43b46e487632482457439c8e0921ae49dc3b14dc9a482457439c8e090e5214543b284471b9230c470e8f8f092a32943a98c47046e364c5eb8ed89b271d5c6c98f63207e2fb408790dc988f311c86852778eae12543939277209632946368d6b196e1d4a86bc75702c2057486b927699ab1d743ac87510ec241fc28a90ed19aa1d943ab915d15e6321490787630fb2190493d875921da41fc64287610eba1d8c8ab87510fb2190428a83911b3e324c69192291acd49ee93d8e1d1cb2416c678855b1eda39f4830866d206e1d548898cf5184a1d4a907c75d0ea21d8428a87650ec633a43ec8641241e40dc6fd927b069a3332907c75d0ec61c9c3ab920f1ca247ac5318ec511863f144d78d810eae25847d38e27239e3f543a887610eba1d8c8ab8ce9223242bc9488727165e2d7c3b287370e661ce467892a70ab638748c790290ace2adc72c84510d921b0c7c2894d245e489c7dd84f509fe167c9378a791c6627648548fd9075e384446d91d0999b3334646520f892a483c27183a70ea6010c9944e518ea233a424a875d0c821d843ec87370e66394428a905b18fa38e4220925708a23e0427a84b925c532163ae87610ea21d6492090ed22ba41fc39c8e090e5230c43ec86411c3a3e3c72c8c851c16172c9a787570eba387472c8f8f1e5a125492086411ca6364c7b18f8d207e2fb4839810f241a33c2705ca630eb241fc8768cd50e721d948ae875d0ec21d449208c311d8a230c7e289af1b021d5c4b08fa71c4e473c7ea86410a2a387472c87d91f1e321476e8acb165e2d7c5798c471332330c70589a323d640ec88b8ab7215229e49aa91b524562d0c6b74e519ca21d4266ac76521da07d48ae8e1ca0ff43b483f875119aa1bac86a8760991b32346428cf099ab43b466a90ed20fe) (ReplayFast.packedGroup 5 0xc443a88f9b06261d543ab8a79168236bc6058ab712c23764532894b15e627648ad8c6118ba3b746318e7f1d8e230c95088db165e2b2c7e291871f4d4ca6393849509c60e9c994506598c63174630875107a2419460487510ea619647734e1d9b5e1d940f68e1c9f373e6c8278dae9f37465c3aa8daf0eca3e6c75083130ea20f4428a91a703da4cf43938ce9092a45fc9509287208645cc3b087531ad617142b4866b22ce32dc68d9079205e3df478791e919763e8c6974ea18eca36bc0f68e1ca34f469c7508daea32f465c7e1875aa32f4cf43b384a3232e1d827d3cfa71a7e4a24565922b2596423c8c99231265a485485a8e9117de43ea6d3cda70eb643bc3ab4bef97de3f8c9418d83234e37d2996d08f232648c49968ff115a63a449348df517be317c94190f31fc54cb6996923116a2485462b4da78eae369c3b08ec518961d9c24d876521de38bc8508ed9223d3b166258ec50eba3e7c3b04ec59d8a331446c8caf135e3604625876715e64a7c5a1875321de276c56592f30b8e1c8432c83af0ec23e7c6ef90a11e0e298c3988e590cde19c46bd90e90c5a258431a8e431a7236b474b91cf251246d44cc907b23922cbc53c8f04a1431d9c24d8e2f1c39377e3b385c71bbd3b660a381491db14a7e625929f0ec1465e8cb8766998b312c3b390ef093633148508e2f0ec13316625876709361c842e3819b0eca43bc3aa87611f3e38bc94f8f07198a19c43ae90a50ec61cc439a913b1cee387480d90770eaa1d843ae86c908921c1465b8e3b1db22f6467a907d21d6156c8de51978e0a465a783c7670e423c1a782c76524563c1485a8e112486461c5ef8c5f1ea63aaa7cfc767093638bc7cf4fc38eca4cf43ac8fc306260c643b38efb0cd21d82921d2431ed13f0e6d7876503da38727b4d18724d23da475550798eaa0d4483c4eaba4623aac7f18fc31f813e9e7d38d249a7336b469251e98eae010c8f482951a714cb69188ff11d2237d49418fe3265a2d4c8588e9b2155315e7f18c5719f54cf699e92650eca456c7508daea67b36bc3b281ed267a3872921cacb24854cf699e87530ea249948ae876506264a843ad83c30a5a0c446d781ed0eae4d1c6d781ed22114d1e3aa917f268e3a1c23591670cb241946f791d70b8a355c5ed862506da191465d8cc1197a3fe486f8e250e3646c48a94fc59f8a3eac7138fd11a7e3f5494491b51d02384456f8ae122ea345c30991f49f4f3f147d387569b5b1d5c6578daca65b2d649964fc396ae3f0a62bcb5718ad3f8e5ab932c9d232d7c7485243a4863f8a708ce111fc534fe69f8eb29d2f3a5c8be5347878a4d1a8ebd1d70ea5)) (q (ReplayFast.packedGroup 1 0x3f0c3ad4daf9b5e413c7cd933d0eae419402193291f361d5c83287650ea214541e891971c3a1d8418991a71816040424a92ba9817469c3b291971c3a) (ReplayFast.packedGroup 0 0x3ac8da71b5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008804000008040000000000000004014004080000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008804000008040000000000000004014004080000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008804000008040000000000000004014004080000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 79, 86, 98, 100, 110, 174, 183, 206, 215, 219, 234] 0x40008804000008040000000000000004014004080000010040000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
