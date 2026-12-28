import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374668c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1141d9)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x14620c11803)) (.fork (leaf 0x1822e45a899) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ca38c62865)) (.fork (leaf 0x11518f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac2582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1942a845)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb6565234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0x10b139) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc214426811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1b235462855)) (.fork (leaf 0x1021c434831) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10e195) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1d239c728e3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xda1ac3284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d6394718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12d82a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1de3b47586b)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xda1341680d)) (.fork (leaf 0x1101b9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ca31452865)) (.fork (leaf 0x13625449883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10915f) (leaf 0x1ba36c668cb)) (.fork (leaf 0x10f1c5) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61ac2582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2ac5288d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d9)) (.fork (leaf 0x19623c45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd219c32863)) (.fork (leaf 0x10d1bf) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61cc31853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c54869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 27 1 1 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(bitC h 30 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1de33c6388f)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb255d2b8)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e27c4780f) (leaf 0x110619430))) (.fork (.fork (leaf 0x102159) (leaf 0x1da394568a5)) (.fork (leaf 0x19a324628c3) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d432855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822e45b899) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xc357f23c)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 5 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3746684d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x15222414809)) (.fork (leaf 0x1f22e45a899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x107147) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1762d4598a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1ca33462845) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61bc3584b) (leaf 0x124898))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d62b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13623445883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be3646b897)) (.fork (leaf 0x1e61ec39863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22e44c889) (leaf 0x12263d272))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xb8569236)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 2 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x2022043c841) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15a29416825)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ba35462855)) (.fork (leaf 0xee1d439853) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234466851)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c631c61883) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6a054)) (.fork (leaf 0x1722dc5a899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xc157b2f4)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x104a07) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x420740c815)) (.fork (leaf 0x17e2ec5989b) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021c436869) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1aa25449815) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e638c69873)) (.fork (leaf 0x1da2c45688d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1d239434865)) (.fork (leaf 0x2023045f8b9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x4f01e)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1101ef)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18628c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5683d) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb4561234)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21dc39837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45b899) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1c629451883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc4d82302)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 30] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 5 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3346284d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12222408809)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2d459893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca354668c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba15422815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11b806)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de3446788f)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10e1ed)) (.fork (leaf 0x1111a7) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe214426811) (leaf 0x14227c1081f)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a4738c7)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ea3cc728e3)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d639471863)) (.fork (leaf 0x10e18d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c631461883) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1da3ac6586b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2b452825) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2f45d89b) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16a2644a893) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1be36c678cb)) (.fork (leaf 0x1151c5) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1622b45288d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023846e8a1)) (.fork (leaf 0x19626c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1141bf) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x87)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14624c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb355f2bc)) (leaf 0x1151c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c456891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x108159) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca324628c3) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b899)) (.fork (leaf 0x1ea1d432855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c48821) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3344684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021e434839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1f22e45a839) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da39452865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x13623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4d893) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd219422825) (leaf 0xb956b236)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c6388f)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1141dd)) (.fork (leaf 0x20220430841) (leaf 0x131832))) (.fork (.fork (leaf 0x107151) (leaf 0xde19c17827)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3544a855)) (.fork (leaf 0xf61d439853) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb155b2b4)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d639c718c3)) (.fork (leaf 0x19e27c4888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c634c61883) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1c23646b899)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x72064)) (.fork (leaf 0x1722dc5a839) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x11e88c)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43d83d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762cc5589b) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021c436831) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc59893) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e634c59873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x2023045e8b9) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5702e)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239464869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 96 [94, 92, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b43582b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1161ef)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1be36c6b85f)) (.fork (leaf 0x15224444809) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xba15426845)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61dc39833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce31c53867)) (.fork (leaf 0x110197) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10e1b1) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45b839) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1c629c51883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x11f88e)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba3346288d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1822e45a839) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2d4598a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca354648c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762b45588b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xde19c27847)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b235c69897)) (.fork (leaf 0xee1cc29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2e45b837) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xb6d66234)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021c428831) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722d4598a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x13e2644b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1da3ac728e3)) (.fork (leaf 0x1ae33c638c3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d6394718a3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x19631461883) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5d03a)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1ec3986b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x115623444))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1131c5) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1da2b4558a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x15626c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1101bf) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda19422825) (leaf 0xbbd702de)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 30 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de33c6384f)) (.fork (leaf 0x1d21e434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18622c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea1cc31833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c456831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c718a3)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x104159) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1aa324628c3) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45b839) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c4c821) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xc357f2fc)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 5 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3344684d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120810))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e434859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x19222424809)) (.fork (leaf 0x1722d44c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x10f1f5)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1da39462865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ca35462845) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61bc3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4688b1)) (.fork (leaf 0x1d62ec558a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x19623445883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61cc29833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc7c881)) (.fork (leaf 0x17e2dc53897) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xb8d6a236)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a432829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10213d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x10e1dd)) (.fork (leaf 0x20220438841) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0x7e0dc17827)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xb0d5a2b2)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233448851)) (.fork (leaf 0x1da1b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c632c61883) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d439855) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1d638c6586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x11e80c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 0 2 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021f43d86d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021c436851) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce324638c3) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2b45282d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023c440871)) (.fork (leaf 0x2023045f8b1) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x126645274))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x114a27)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x20230440841)) (.fork (leaf 0x1822f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61dc39853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c53867)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb4d62234)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d2394718c5)) (.fork (leaf 0x10d18f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca354628c3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc4c839) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15629c51883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11f80e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3746688d)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x1722d454839) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x104147) (leaf 0x1ea3545a875)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d239462865)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1aa33462845) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc35863) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762b45582b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb7d68236)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1161ed)) (.fork (leaf 0x1131a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3546685d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xda19416825)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35462895)) (.fork (leaf 0xf61dc3a873) (leaf 0x129822))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1de3ac738e3)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e6394718c3)) (.fork (leaf 0x10f18d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3545a895)) (.fork (leaf 0x19631c61883) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x6704e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17e27c4781f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 97 [99, 101, 65] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746d8d5)) (.fork (leaf 0x102a03) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762dc59893) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de3ac678cb)) (.fork (leaf 0x19e324638c3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c234467851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d639c728e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1161bf) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x4e01c)) (.fork (leaf 0x16e29c4b837) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4d81b) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0xb215429815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11a804)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b448831) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10c159) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0xf21dc39867) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1a22c448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c668cb)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x116a2b)) (.fork (leaf 0x15623c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x20238440861)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x5)) (.fork (leaf 0x17e2dc53837) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1151dd)) (.fork (leaf 0x12622c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x1822f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ea35462855)) (.fork (leaf 0xf61d439833) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb1d5c2b6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622b454831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x17a2d4568a5)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xc2d7e23c)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a233c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1da3945686d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43683d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13e25c0f817)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021c434851) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x2023045c8b1) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x5a034)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239454869)) (.fork (leaf 0x14227c4d897) (leaf 0x13b846))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xda19426845)) (.fork (leaf 0x17a2d45683d) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e2e45b897) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb5d64234)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1101b1) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x11218f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xee1cc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12620c09803)) (.fork (leaf 0x1822e45a8a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23b4758e5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xc658523e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x234a1f9c1b715b90fc65368a2115850fbe5398a7706a10fb64b8897304b10fae498893915f50f9647183e487d3247448b8afa87cf0eac45b83e591ce09ca152c2a504ad023604686b087af167456b80dd07ab040c1e7c10504d90ef6437887304b10eae57488b3045622da1d0cad706fa022c06a439f86660cc412b439d87162bac436891087370c14185826c87333e4c7d142e785ce37321cbc2e71b950e561738dc887230b9c6e3438f85ce3712075c0eb19bd0e360758cdc86ef03ac66d437581d633621b9c0eb19ad0a3e1478cd086e30a3c667436f851e33321b6c28f19950d6e1478cc885230a446594349852232c21a2c291195d0d061488cac865f0a44655432d85b23142195c2d9189d0ca616c8c4c864f0b646254325832630ba158c2b1183d0c8e1588c1c856b0ad460842df856a303a14bcc0105be0a5c5f9432185be2fba18fcad50f610c76568878e85eb2b442cf42f395a2158209bcacf026d026e569809a85e3247c57542ef84f2165c43c859285d703ec56c42e79b8200046e142e3996a185465b42dd8dca1b9c37486eb04e6218c4338afa858f06cc56e42a995ba016c573429d8116021a14cc97512ee096214acadb0cce199440682c9008a2b5a149cae5059600e41694291994e09fc654428f998a331c0a9c15315b9065e65a8b29196d03ae669828519a9038e63d80e318f9002e0058c8d18f631f40cb800b05360b6464680eb18823144631800b191e31ac63a419798aa2c8c62b40eb98fa31ec61b8b1f1871002e17180eb05b2314c14d8c45058e30d41588c25032e0a44149829505320a3c0058fa11f3e2ed2005c00b17850a3e1478bd085330a745ed429585322fa2149c29517f10a461488c08832f0aa460b40eb85b20a6c0c982b1056a319c6348c5518ae31446208c43186e30e46188c1f182203ac14b829317e22fcc5f68be1032e2f7a075cc0117f62ff407582dc85c731ac63c42df85be2f7413a8bde85bf0a4c5f042dd8bc62b6216ccc470506312214dc193058e30ca0c9c2d905ba0a6c14b8293180630145fe8bf117e62fb45f0819317bd0b7615a8c1285b30ac461042c7858e0ad41548c14858f0ac461142b59816000c60642b1983209e460d42a985220a6c6034291852a0a445fb429585320a545f34299853a0a645ec429d853a0aa47cf8f9d17650aa60058bc0853b0a3c5e7429b85220a5c5fa4291852a0a445f2429585320a545eb429985320a6c7ce8f9b17610a6e0058bbe85330a3c5e6429785220a4c5f14291852a0a445ea4295852a0a5c7cd8f99175d0a5e0058bbc852b0a3c5e5429385222f4c14982951f2e3e545d5429580162ee2149c28f178d0a4614882931f323e5c5d6429380162eea148cbc9051f2b4c5e2400b959e2eda004c00916c2002a146c00916be002a145c00916ba002a144c00916b6002a143c009169e002a003c0091676002a002c0051616001a142c0051612001a141c005160e001a001c005160a001a000c0011606000a13fc0011602000a13cc00115fe000a13ac00115fa000a139cad515a22bda136cad3159e2bd212ccad115aa2bca12bcacf15a62bc212ac00b159a0022129cac70015094655e800a849f2ad4005424d9566002a125cab10015091e557800a848b292400542439486002a120ca41001508fe51f800a84731f2400342338f8e001a118c7c5000d08ae3e0800684431ef4003421f8f76001a10ec7b9000d086e3b6800284331dac00142178ed2000a10ac7670005084e3b2800284231d8c001420f8ebe002a105c639000d082631b8006840f18c400342058c5a001a101c62b000d0806314800683fb17f400141f78bf6000a0f6c5f9000507ae2e4800683cf170c00341e58b82001a0f1c591000507862c78006835f1634003419f8b16001a0cdc5530005065e2a480028327151c001418f800e15140024187800e150c002417d800e14fc0024167800e14f40024165800614e40004163800614dc0004161800614d4000415f800614cc000415d800614c4000415b800614bc0004159801214b40054157801214ac0054155801214a4005414f8a3a002209fc51b001104f628680088273142c00441358a120022099c507001104ae2518008824b12840044121893e002208fc49d0011047624d8008823712640044119873a002208ac39b001104461cb8008821f0a7400240f385360012078c299000903be14a8004818b0a4c00240b78522001205ac28f000902ce146800481630a2c00240af84aa0002056c253000102ae12680008153092c00040a7848e0022052c2430011028e1208008813b0594002409982c20012042c15d0009020e0ad80048103055c002407f82aa001203ec11f000101ee08d800080f304640004077816e001203ac0b5000901c6058800480df02b4002406d81560012035c0a9000901a6053800480cf0294002406581060002031c07f0001018603e800080bb01d4000405980e20012024c06f0009011e0368004807301ac002402f80d20012016c067000900ae0328004805301840024027805e0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x197c56d460f90222b922fec28d158517ee40a8ae486030c0457342f785ee2b9a2fcca6515dd17de52f8aee8beb1c9c57145f38d622b7a2f8ca6715dd17be5318aee8bd7298457740f981f22b6207bc0f715b1136626c8aee8baf17bc56c459384f2164a2afc5eb15b1149e3948ae288331c8c57143458e3e2b8a194c0090a4d011620c841f15f1010e022804315ca157c56d42b5868a0ca464d8c9d192632446358ad702162b6463d8c8118de0ad462a8c570b93175c5754329865231ec2e48ad718d631bc15a8c55017e315a2f6ce850a1a3a1a0d2c1a515b5179e15582ad04ad178e56e817702960b1a2f0cadd028a177e0e681b48ba72bac4858b910a5d0ec61d8825681fb03f456c45d193f22e4c4f8456f8ade2ffa194c3291909126e24d8f668b9f126c7b245c98652321a2b0c561185506de0db8c3a8b8f2ba43c28927116517164098ae48b872b7c37486b48b8338d41868e368b7f35a43768d6a8b7b2b7c373860d0d7116ee74288e91d0d16de6b486f31ad516ae11e893d0b5317a407c45a7812e24ec56c45a595ca0b2c06282cc8b471fbc486459f9b4e08f46d2459d9aee35a46b58b38859f0b3c572459995ae035459080d28b2b247c48d8ae505420b2a2c8c5d50e3d163e39887208b1b0544204458b95ca16261698587961e0b3a2c2c07b00f20b1a2c1c26b06a116061358ae8837706ec56e457f847a1d1456e8ad9091e016c163457d829a2b722bdca6d14d62bea2bcca7314ee2ba413583da8aef23944708afa8aeb099c2b9c41307bd15c656b80dd161e03621b2c26b09da0f6a195c48902de1162192c7dd0ab6204217ec6410c92096211ecae305fa08f456e42fd8e962b6216cc5b50bd50a6e1b288e915d10a4617e8ae6851f192c3268258832f0eb423083da8327104423d40eb95be1ae45b986b481c721e443a825881c338d418d8e3681832bac4878b9b1215002e0cb857101d60a3c1588cc305220cac192800b03260a6c16c8ca31922329462a8c6b01c231546488c2701822b5a070cc2f1886038c62b8c551926324461b8c3901c2177c56c40e398a230fc6278c6518ea038c6444325864a317c6358c72865731ac1958c751916002c65245718ab233b20cbcd0119fe15c4677819719e115c61588cbf06e20e341a4c55919d50ac61a485710652322c158832b18ed15c66508329190a31ec63e8c9f19262c946484329856231ac63942b5852e316a158c297064a318214bc3290ae215cc15882b50ade0a5a2b9c561185915c60db8c3c8adf2b9c56e8bfd00be2fea2b6cdb3000e36d22b5cded000a37ba2b4caeb1bf61fbc6fe456595d63b0449e8ebe89df3cdc23b8f388937126c7b184ef1ec1126e24d8aee8ac73e0c1468f84865b3e2c0048f8c86570c94632832d036e0a6c62043258656158c2b083248ac706dc61f4561984e2b7c614844715ad15666708ae30c9e338a2abcae71bc20a046ef455595be29c42a9c6130d61154656e81c50a9f013c1f941b7986e16e461c41b395ba06cc04081b68a9b13bc52684e08a971adc56f442d9e2a10b478b4549929e1ed220ecf15083a3c5a100cadf040a0804359454783c209ca26ec4dd15dd15165778a9912d6297a2a1c96112c609622a0c66115b514fe3238ae28a7b21ec575429395ca0b4c14983e307b603cc04c826c88cb11742328af88a771cc439a8ad715b6010406b453988c60ebc1ed43c78826105413643c5878e0f1412b453795ce0bf41808b1512962b6229ac86110d609ca299c39b059914c64598ae88a5f2444575452d9e2a272478b452b92262baa294c4f504e2263c1ee447788ee28445724525825e11ea291c415025e0f8218ecae515d20eac459826f063904060808273000a0f5228fcaeb11221764485451d8cea19c457d451b8ce619e457d451995ba2b9c2598489093a0bdc0d980b3010209b2239c89108e5145e3ea82588a232bac44787d51219126e7b08f63093629d4574450f95c61d1434c87248a1b23e447982728a171f5c4ba89f28a132cac0dc403380662b5a283c96f12da096217dc2fb15cd141668e8d3281ff03fc56c450391762ba2240c3a50901140646e8b6911b510ce2198af889fb2b740de8b2d07e513ce30485fe89e33d2c1448f4c89bf0eb427044db95b2134611b81008987040456c44c184e61dfc45d40fb95b22c7407d44bd9cb239b2143cecd050e3b3a257cf6d095d12de5a684de896b0eb426c44b395ce122417d4495892a3dda257c4951ee9127e24f8ae8894b270c4e08afa89472a545468afa890313b4270421b84361202103cadb0cc2081c32f44a18c8a27e224fc35516820d5a24ecadd09120fca23ec28908f9105e78a84171e2d11f622d840f08fa129224dcf6109ea3d8a24cc8f515f512567b8828b1ee51236350869f04b1121e4458486889f07ac13941f582a607d42274487911209620dec1bd15b912060f6825888f70f7c5a083e088f32b8c322872687cf0f9c5744473911e0962235cae705fe2d0c17d42ff85fe2b9a227c6990851113626d8aee813716e404d42a385460a7c12b444781221674574443987b60f8c04c841304d910de56e8151090a0b1a152c2a705490236045808d14e62ba210fc8d3043e2362214ca9d0db1109e0a88400884b2bbc348840d94e62982201c66b0ce20f921fbc27f0c0e19042ff43f58f52) (ReplayFast.packedGroup 6 0xebc1d8448189022bba393c1df03ba095a392c26304b51c8e11386408e43098412b8129076a077438cc14b0c590f061e083bf04ad068e0d18b3103491c4e0e081c504d91c46572826b08ea0b2a387c03702f2189a2e6c5cd0b250e0e1c1892715d11c364b3896904b10dfe386891f06fe2ba2386c92315c909be137878715c914c6574891b0a611c2e39885f4861b21841868ae487e32484146873d07e11c2656b80dd1636035a383c08f01b11c1678c85608e073bc4785469b9de23c121c8cee11d6a0e42348ce8b1d3d19fe7308e7a8cfb398473a467b9c76394233ac3231c4919ce7078e248adb383c71545698ada15a2338cd6f1b0919ae6b78d8a8cd313c46ac46679a863562332cd431abd0dce1b98d3284eb09d4687466399ea343a330c2751a11168667a8d088b3f167c78d869b1e05167e2b2869b1e0d15962b2859f0d223b8a2b2c5651de5167e2cf83910cfe3ada2cfc56b0cfa3a822b5c5570cf63a322abc38f0cea39da1c7c38f0ce6398a1c7c36d0ce2394a1b6c36d0b3e38f21b6c3230ad6389a191c55706460db41c78dd68aaf155c70843238ac60c8c3358d9c8ac7158c3348d868ac715643338d708ab313c43328d5a89e313c43318d4489e30dcc3308d3486e70cbc2ac8d1e80e7006c00e800315b20f5402880ff05b601ca197c27506e6342a14ec27900260e7c14e427586b60cbc67b403195c605bc0bd858f15b5003e007800d04ea015c151803083eb16e411e81f489df1cf4146892514422a045614497957628e21c9cabb0f650b7e55c85a081430e4c050413b892e04ea159c49705650a5e14b8c8105be158c64c435b852e0d6c2788c82893713bc24d46ad89de1ab2351c6a30d591c067898f268dff3c4479346fb9e263c9237ccf111e491bde7748efe8deb3ba477e46f39d560e5a378ce831d311bbe7408e988daf3a0c74b46d59d023a5a369ce591cdd1b467188e468d9f38cc72346c99c663922363c3771c350b9e6c882e68d8b364c17346b99ace35ea35bcd651af51ad66b38d7c8d6734ec6a7400b801634aa358c00b1a510a5e358829718b91ac662c8c70865b3dec196438d9ef20cb21b8cf7b1efd0d267bc8f7e85630ac4689432185623442005c2b10016345215ac32119f10ac63588349071a0dc415a82b119811ac61908cfc8d5f0c8467d432d9efa0cb224acf6f0929126e7af849a8d5b3d7424d45cf9eb6173a353cf590b9d13be79a84ee8d473ccc277456f9e6215ba350cf2f0add158679685608d3b3cac2b0469b9dde15963488ede872f3af41cb43959d760e52143ceb9050e15947634287850e3b52348c67f0d223acc2b28ec28d230a1c768467f9d3a19f6744867b9ce619d672f86739c9e19c671c859f9c4615ae2ab8e0c86ef37741bb43759bb60dd21b7cdd906dd15a66ea836c8aaf0e3c2b4856b1ba6155c6f1456b8ad637c22b4c5691bfd0b9e6d182e6868336841a043279b3e0c9a2b6cd9b06450e3e335838f0ada36642cf8da88adb15b46db466b9b0619a66b686679aae19966a086639a62198668d85599a0e0dce1978cf286b7325c16f432f8ac615641b9835b1972325419745598ab233922b1cc7f09e3316463641b797da06da1cccbeb036d0cb61cc832d0ac63e22196c32d1f210e661cc84f10ac63e1a278c32d1f1d13be2788f4909de3cfa278c4f11ea515be2b78f4709de3cf22b7c4f11ea115862b08f4509de3cea2b0c4f11e9d0e5e1cb85651d950e5e1438ed8872b0e542b28ec8872b0a1c76b4391872215947624391850e3b4a1bbc3770722155c6f543918ad637e21bbc5691c0d0dd61ba83770aae37a21bbc56b1bed0dd62b48e0486df0dbc1ba85571bcd0dd62b58df486df15a4701436d86da0dbc2ab8de486df15ac6f9436d8ad23802173c2e706da167c6d8436d8ada36fa1a0c3970682167c6d743418ada36f2193c395064e167c6d643278ada36ea191c3910646167c6d543238ada36e2190c32106ee0ad465e836e8643156467442df85be0dd41b6834119750b7e2ac8ce6836f0c9c0db856106460b7c190856e8cbf010c56b43a99d623abc1d48eaf06fe3ac21d4c2f115d10e2e4a58ad907162b9a080c5b515b216e42d68100824709fc1d481290245021e13c80bb012e021a2bcca710af1137e57784ed09bd13ce13f84f28a4b105429242ef8bb21a2c177465d95d624345b689128cb72b7c35c8b670d6d196606280f307bd05a61428415028e0704097816881f703ec07f40b9850602e226bc4d715dd13862708aee8cab1acc56f464f8d722b7a003c0070ec119263338ada86a30d44574464780021dba145c28b156d1486146852081b3036456b46418e4a2b8a31ec72115c5172e14185ca8c7722e4574425b8002096a31cc8b715d118de40c8ae48c6b205c572463392262baa318c90d15d518be4878aea8c5b09fc091434f869e2ba21a9c35315d10d561aa8ae886b30d64574435786ae2ba2315c2850c7918a613c808681a7034c56b40dd81ba2b5a06ac0d515ad035e06b8ad681b7036c56b42cb85962b92313c275006106e60dc8adc85930b2457241b5836a2b720d6c1ad15b5069e0d38ada8c4b000c03941a383462b6a0d4c1a915b506ae0d58ada8bff09fc2ff4249800e0922311c90b15d50be617c8ae685a70b4c57242d185a22b92166c2cd15c918863328ada8c2f))) (q (ReplayFast.packedGroup 6 0x2441a1855507b601ec43f848915cd226e44c8adb0d6215541ed83e3024e214244cc173025218b40a68adc912b2564449ca9914d12246320823d03791ef62ea87bd15ad2236048855507b601ec56e804f15b2222e5758ae30baa21fc2448ae6824b121456e40a3814606ea088c139005604940538af90452044411780fb01fe028404d487f81222b8c358875b0aaa08f41ed858500f221f601581ba90f72b6c3208add047a07140d48079037521d63468ade90d72b6c09881a88e6b1cc439a81a690d31a342aa406985d601a407b45c98bb611ca05fc0bf0b922b62432ca99090e29a2431c14d15b9216e31b81af046209ca20fc3d5083e214a42cca9b0bed01be06a806f01ad215e1f7826a90ab2b94135846105950b4e572826505a5214e083810915f12146087826c909f2b6c3098a090c2d12d657784ed0969017e02f8ae685030a04573435b852e0d6c4028c7a909b1754311484b86fe0e2c3194849814e028c1f9478795ba051c0e081b88103100420580810f0d211e3868750856b0b8c6828add15b633c43e182b51a1a34823d7c78b0f5d1e263c587888de70ea437943918f4a0ea41c847058f161c1234ec78b0d39159617187a5075206dc3d185651e150a1e1d482868d5f0b8c35745698f4615a2191c2e30f4606dc1918e2a86df1e8c1b743758f460dd2363c7a30d8d0c861718320908b0b8c15a4275836e0b8c13a42b185c60ac21c7c1b70f460b8c1c78e748ceb06dc17187a30ce919a617181b70cd1156617181b70ab1155e0db87a305c6155a1b6c1b705c61e8c1b68e508cc306dc17186608ac70b8c0db856286e70b8c0db8372865f0b8c0db832e86b70b8c0db835a852f0b8c0db829689e30b8c0db84f11abd1ace00586b28d471e2c351449b8f16126a356c78b0d5915be3c5856e8d431e2c35046f78f4a1bda37ac7a50de90e561d48394872f0ea4756839690871e9477248418f4a3b9a138c26f04e22ba241fcad7020a00ec06e483d834a00bc0d5483b88ae3ca241cc0db161a036241bc485029a0b1a41ac1b5166606f2419c9ed0c7920c634c8478905f2b94185803d05a1111e2238ade905b2bbc34c8a9d0bed20ae2d688d68e3f2b8c34c8ae30a1e1d145bb871e905306dc1718d0506e5209e1668825860e0c2457c4823873609ec1804821923618c240fce2115ce390c722881d8b8238a47048e1290371e941d48eed1c422b9c70a8e291c8a395c7348e7d1d263a9c1ca8ee71df2205c77a8ee5050e3a8c7478e791cca395440cce3f1c8217047048672902f1e2c78787cd0e021ab43508811892a1a9c2578810902b1b6c5bd86d890270e2c17b480f940e27ea358c73115bd002e17186b11026340c3d6880f0015204e190800a8f5b1f0c67747a59db60f0c76e42e3996a32dc3d282e315bd1e960988ada8f171e2c56e41b7836e2b5a3d1c7a315d21eb21d4cad707521e9457248119f020cb2407c2b50561203629a846a900f120c200421d843a08c446d4491892212144fa479b953625ac53447718ee21e6c32348059926042c64847ff95ae105420983c707aa00cc38447fd84b2141c30f83f68f6b2b9448d87b48ff7015c3f947f992be29a23faca9d1552138217ecadb04b20bf4303819e8fe700d431347e995de2a742f7404d8066013431347e795be1b9c308854a8fcb27b42fb47e384c61f8613e825a8ed3043c1b5826c84032b7c10087688fbf139427147d395361d7a31ac6350c6d1f46188826c8f9f116c57c47cd882e3c823e5cf091e391f2668b81d51a311f1e0a986e08e7734142d046e5828e10221cccadf0e761b9432d429798d60a5a0dbc399008606da3e2ce3f1c2638a2337cd170cde34623e1cd17039234620d6cadb04da1c4c01d81ac880b10145a184088f832b6c306866f0c411efe69f8d468f7b041456c42058dbe081436c47bb941e27ca3dcc7770c8d1ede2488adc8f6b09bc0d747b3812a02e23d8c04f03691ebe78084170df23c3479087888f5b373c1388dd08f4f098c12b47a59d5e0e0c75847a39b9e09bc6e8478188221e020f2c8dd03ca234a300c6010bfd1e7e372879e8c6b2d8c31a475f8dce1d7a3d0c59704b1045e08b826c8f3f1bac57d479d9cfa3a4a3cbc0890c511e567498ea6833f185c0cf86208f27280c5068afa8f1f3be47868f208f1b0a6c136478b9e8212447a147898d461a8424a86a7069212bc1c64787808a09b23c0c40f15f11df637482728ee717145c185fa8edf165c2c9476d8b3622f223fc40f08fe10223b5c55d0b8a07842a047698dce1b823b3cae5140e1d963c281af8c1e06bc31b44c195d20f9c1f2859b098113d6231832a83e72a1c27a8ae883cf17cc0f3854a83df07bc0f982c68b8f2ba454185c68ec71cc4321872a8ec32b94234804105951d7e30e86e08ebb28044fd472989da1ca20d6cadb034e2c9c0d645a595b6169438981a68eb70d145bb86408c87190c31f8258878725e41e18aee8eb305343164757859a2cfc168475595d2165c541853089e718fc279453195d21e1429844a59232248425242f595d2024417a475392b6257412c47518ef2191a3a7c7310c8a1caa293c16f15b61cc429f85268e9b1b8c5ba86de8e9713d427685ee8e9300bc02380da8e7b02741f0409181222b5a39cc23d0c81142656e850907e51ca627a85ea8763191450489fc875f) (q (ReplayFast.packedGroup 6 0x50e26484cf028622cc26684b10052229c4588511028222c401484b1099a22d456f888d0c2a2b8c398868d04fe2bac23981730c4514465728aeb15c6246c288848d114522ce56d8128914f2ba41ac8b1b06a52236571868d0c2a1cc413f8aeb08e616242f9859704b21fac31888a7119e191a225c14104fe2bac458847300522b8c25884c9099e13341c585d30c4614bc57287ef06fe01f445a876115b6050c56f868d0e6218540b9c5f30b2e1fac12c4143911a18b40bb8adc80fb2bac571827f116211cc0a084c9097e133c03e814307a101f6575827f116211cc2e98ae50a5e0dfc230826704da01f20a1c1430896050c316817715b901f601e807c828322c401484b1099212fc26784cd14a605045398ade828309fc575847315d222dc57285d30716050445b8ae515d22bac57187d50a220dfc1ac827115be191c538826902e61ac431e8add0a7e1ea42be84850b1e0f34204414184b222cc58d837f06a618c43f78adf15c629c413481730eb61cc411e863d0a7e1eac0a0826c91670d5422385930b6505ce56d817308c604a423d862d010609b401d81a90e262b72458c4c9099e22c45298adf10d22b6c0948173116618b245bcae9116a09aa458cae315be1a344588aea916b2ba41be835890d3057c0ad886915c522c644188b09167053456e48b1953a29a2456c05b096522a61bf863080532b8c014868d15bd00a626784c90052163c0bb8adc86c72b741b187ab95ce2b74029848905f6016424e453380a203ea03ec53315cd00a603e87ab00522ba4451cae3115204a456f859710d22b6a223c44715ad22360a68adc90d31cc4321863c8b131a345398a688a6f14dc56e444b813210242428adc80fb2bac0148ae9099212fc26785890fd601f21e8c699153629a203ec77b02be058c3868aeb10ee191c1e8807d089603421e8c86900f21ea41e8840515cd21a62be862c90cb1a3456f458f8afa18b22c4c7ab15d600a4574887715c612c426484bf111a16244b882190c620dfc48d8ad715ca1184432807b024e04a456d88690b1d21961f083c7082a00f42998ae68b132bac3f587ab15d600a457488770962132425f84cf0c62191c1bf891b15ae2b94230858915ca118403c819707c203bc041826d007a14cc573458995ce0a842c4829310ca0f34316844b01a121961f0812710c921a656e848510d122365758877042209bc31888a711512196451853395ca0a8429947ab95d600a45748ae30bb617643d583ed10ca2b7a137c77704de065c572486584fe2b8c3468a7310c9218e02880fe8f571eac57580290a26145426484bf099e2b5c4318447111a053456e488d95c6175456c840902720f1c20788b100f62b741e9888d03a222b2458c62d02ee2b72431cae315d222a4431817715b9218e431862c915b045457c48a9825a04a456d8adf0e621a3444cca730be5222e027826c8b1303bc0788588805300a42428adc90ff2b941358292907b1ea432347ab89062b9a016ca7114d100a601484b1099212fc267802c8b1f2b8c3ad868d15bd10fe4b3835c81a31ea406843ef80b62b621e9cadd03722c4c0dd4141828218b409343cb8bba1ef441c402d805a2b6c44c436380b61462051cae506fa1d82016cae306c600b43988ade805b2b7c5718aeb005a176c2ec85d515b2028c0bb8adc81472b8c32285f504fe0a6421f862d024e028c538886508120f42051c0a3047a2b7402782c68147028c13643638d1a2b7a1aec7d50ea1044656b803d06fa036a068c7ab0801028e077810f07c500e61be8854805b2b8c3228adf0d1a163a014c0290a26145426484bf099e133421e843b086a10fc316888b04fe2bac5718883024e04442ee85d50bb6176456b8ad904b200b413f862d024e2b7c57188ad15d617642ed82590baa2b640688ae301e209b402c8039014621fa016cadf0d1a11841e983cb01a22b9420488a501e204643ea8a9907da219413683d506d20fbc01688d7109620f2088cae30c5a2bac441812715b60d74456846115ca174c454893b01e2044456c435d8c5a0d74078826d00b200b40dc435d95b62b8c4548ae5115606ec2c2802b04da0d8c1ae8464907b16e407f40d195d6220c23083d307962b9420487d515320fb453483ef10962b9c17d883d01a10446088826c915b1a3456f41198232047457c48ab95c608f434c875a91532bac44185d3071624ec57382fb01a22b6441ec051107922963d487ab0815228e01e826c91430dfc48d8350913b176c2ec8516913709641f687a911231f54323488d8bba1d220a0c14115b9222e094843f0c5921fe2ee87bd01b921d6111883e887f053456e4029887e00a2434cadd047a15f441b81bb080200ac41ec0b504d9153e4348ade8a6f013c092c237058d0446571875b047a2b740e8854e81a32bac5738291060214dc58a85d30123175456c40298686024457184b10992133c43a889b15c6144c28a84b1099200a43588adb02e62b7c56b803b0e6a071456e402995c621d41a18091005205cc09483db0aaa20f408880d115ad04460d481c515b900a65718875068602445758adb0aaa0f6c03d8079111a00a402387bd112100a61a18adb111a02442aa83db00f201ec5758ae310fe1774014809106862b6c2aa83db00f201ec1f1801315ba222c0888125037100a6384802f005204940dc487f95ba) (ReplayFast.packedGroup 6 0xdfc48d876092a700141394951900e120c041840a87cf166c1f3494f832e1184483c09907c523b62dc86dc8d73025446f430195ce0c0458a829083c72bac4438331015a02bc000894f15be078c35c8aeb15be2ba441b8977083e2b8a35cc6230d720e2c56c868715b91e4671a85351c6d1a1e573848f063b016c17b41e3953a1a1c3fc879b15d220dc3f687d9053216cc34281e31212241c476821f063a0c7c1c98790929f0cc45748a7315bd25364a285fe9297187c2ff494995d61f6421948b188ee11d445889f2928f1764147494582a6187c56e848f0801250e2478426928307cc27685f8927f1bac36e493d9b2e089c6ca42b18562341468640ef92360dfc09380ef06a11fee572846104c20b2a213c4ff084d05d60ba87fa926f2b5c1be80410b3124ce264829c8d1f1a3c56f492f838e070c57c48ed91a62e6446a488993f62de44f848418eee038c323482791120fd237bc5bb1d1d126647684988d732bac441893b0c451ad635c86b51ad235ac6b08b391aa51bd605f863c88cb2b9423288268de71bcc37b4397872e1bda1b7c3970de90c9e193836e86430c8469242b18562349a37bc8410ded210e4208efa86ef0a1c7458ea486eb0dd43d183771c391eae1ba8e188e7f0dd470b4287850e210a1cacea90729089e39f822715ad1cfe56d873f15bd14663d585189147058c45146fd80421bf2486cad7020a132406d484782c6211a47fc8770b1123ae0b1890c906f21c447f426f8ef609ba418c83115c51fee05e87fa8e1f05dc41b43a7874e1f8a2e6c68b0b2e1732153c2a70e1d0c961928ae48b1b13fc2c6429d801a0a723f9c1f315110ee615583b8887f0594475442380aa1fca14fc3bf053d1076447843e87773c5478b841d084504b61dd812c906b20d456e47738ee62b923adc75b15c523ce34486070c7e17fa3abc75715c9198e35786628e0f1c1c56b46858d0a23ca496c7ed0fd609622f8ca990be124ae238846d15f124a653985ee924f2a742f749238d1a17aa48fc3c504b5244e3c28ae487730ee43f049119d4e0e52212caef12ee1092237cad7006e036a207c46f081e0f8a3f4caef10e229cc34387e8921721c4485490f8c1617fa486c15f10de1ea445145fd950217f2485c29911fd24061ee83e3026211dc30b48ff94e623f6343817291f723ac12c43b387660ed412b48f38b2e1722475c16102ba1a0c3fe40bf817e2b5a07ecad901fa2c4c07f48e98de61bd2458c7d915c91fce05e816d0fe5223644688b115f122e645c85bb15d1017e02f8adc91bf2b6407e8b150985233674788cb90863a8c14348bb85421ecc2d141d79a2e075c68c46978d2e1a5412c420b841609ca45cce8506d63a1a45bc74515b122d653e85fc916710645c0863c8f2b39f43ca8394916338d418c8e369147150c449c77b0c8d223671b8e35062a2b9a18cc31915cd1a463488390902f3bdc40b487d95d6221c311487b8fd60a3a28bc7db0a2d21a62ed85d90a0d07ce0f98ade829310540a48404907320e456b482181e209b23e7cd530b7e35746b9435b95ae31ac1ad478f8d4221043c747b392362b923acc2990fd6191a37ec3d50f65185620080b708111776440888504b1172644285b30b2515f62be857e8b6f35a46b585b70dfa2bea14fc33104be0a7c3f0459d806e0b2a022c107021201141ea453795d6175429b458f88be1f3a2c3cd790b3a354c6ae453795d6220c49d85d28a232bac1c588830ba510ce57588771041108e2118af8885b3c5478b842d0865113e57282cf167a0b32102c2050dbe113c46b41db87da224a0ecc1d903b62be2098c1310c2a2b6a264c0bb017a095a23fce931e423a9c78683950897210477c441189120b1a0a0c733142e17f203ec485080100ae242840880532b5c03e80290a26145425884c9097e133c26681410056104220fc5db0bb20962208c12d15b90f5e5748269114d08be07b8b2101f108662dc88d2825b05dc3ac412786fe246c1aa40a195c6176c434402b95ca296c52c8a4f04fe2bac5718079082217742ea85db0bb209641f68219025a112c48d852b07162b8c56f812915b61cc40938ad900f201ec0098add090a11fc20483d3078e104c20f802f0056074429b83d701fe08a411780a10135112e45383cd080a2b9a208cae515d62b8c208837f12360d54223812c88232bac3ec8630828707443c0412d95be04a40968adb0e6217ca0a0c07d14b6293c0148aeb0a26145425884c9097e13340a0807900f62b8c56e81430bba17542ed85d915b20fb42428127025204b423f840907a62b7c56d841f08220f1c0e8802f0e622be42f9837b088e036a0a1c14312e2228c574826b1169050e56e807900f62b8c24284090802026405b826d007a050c3ad823d10fa16120a1c07b15c62b6c389846915be1cd443d4141828205dc56e41418992133c2c7407d899a12fc575802915c609fc03e85c90bb6176412c84c90962050457381430fd6191a0a1c57d02850a4e34c8173953a29a20a1c48301a1050657585db04fe176412c8ad704e2229c3bd877704de049c5738ae508c20a841cd8587052501f656b88b1005212c426681410896050c03e851115be2b8c346807b04fe2bac239812702522b6c39886150eb608f444685f315d2111c134835504da0dfc0b986308a231324267858f02ee2b720b9c7ef0f55)))) (q (q (ReplayFast.packedGroup 6 0x27fc73443218642285a158c2b1142d0d066c783409423348c50849018b9a240253bca7715dd2a6e4368aea8b231644571403f807e2b922cec59d15c90fbe573838b12760fbc17d48a382be228a1e5c3cb15ad1bf600f86fc908f057c42342af8c3a0aba114c22704511c661da871887bf25741ef400f817a003a4e8c0bf13a11c3e3878adc952f1a544ae861f09e504de0988136863f0a0418f4a9580762a4608281c5009e1892547c42f08620f523eec5070fb92a3605b83d494472b644298a2315f114ce56c81050a651e963d28f1684ef09dc12d4a8987aa0baa543c2270c792a160b6816b04ad23ae475828e950335fc1934a7d9ae619aa53dce711cf10b8e42182e288ff39c423f4a7789da0e7c4f44a758f3e196a341c61f0d061b7248ac93b12291f763ee89c904b114162828664948b246c3ec863286f70dec21641ab948a28ea0d4c1ab161a06a215ac2b5142128767208a1c948b281c325864d0fba291229dc53b0be9299e11e85f48b3f112c2cf4a598f022962532c3c3074a248a530c10914c1298e2ec892c94c30e942b5843894bf16fc6b94a5d95ba34143e1836c94b315ac2e64a57878e17361f18b2707b916be2d785cc8f73192c14787dd0f71174628385d094a70a14070471982d61c62528c23701ed16463a28590834f070c0d343df8d06289a1ecc3df16a60f62525ce0b15ca2b9c71085c11395292656e8d050f8615624e3ccf115b62b7468287c3138d291e7148a3892932bac20f8948948b150c4fd4a4395d6246c3ec8630834b2b6c02081a487233a4c73289111cf20e5c4668390948336341a04a3f9a42284251dc9f5174627c2169c30505a528e671f8a1c946722a416549c78b4214123f7c38b0a5518763f78aea8c2318744e386110c571b9c315447f8df239f423f4a318a0a3522517c5050ccd173e34e84af8b9e12ba4f3c6670ce10c4671a83111c6d205e40b8a1c8947128c53445619a92279a23fc47f0ac128ae2258f571455279e6a987cf1aba279a193cd89064d28ae7868f21101f1a8440847c592ae203a2b4c7c51439158e2b18568834f088c0d34a278c3e243a512c055017a0a9a511c23505d5180e301861b13291c660ee8718801f00dc0074a1f883e18c24fbc73115bd245648d87d91229275e5408a7b15f516c62d885cc8ceb19d41b6867b13ab170470449cd92d62a642c449cb8ce619ea4e4c777107908be1178ad892472bbc53989228aa72b7c5418552935b35a43768d6a927b2b8c322868d0c7920ae473882a90532b8c322863c9037255c1d847c59c422b9c5728e0b0b821f1240cc56f1021205e7108ae71c2a38a440c47df850609ca27cc4f90fbd1ebe01989f68f4b272c4e68afa8a4313a429047a395de139427b84e08d4f1a9c257456b89ca13a457c439193ae210c3d742e393ae205a143c9d5139226b414341b793aa26b44e4893d07221e8c0db82e30ad63a7a3c5c9d713aa206a3c4c9c9135a20a22cfc9d70f5d15864eb8788875327544e489ad127a1e2c17187a507521e8c0db859f0ac115964ea89c9135a24f42b2467b93aa19ea191c9c9135a24f419146d393aa1b4a25ec9d5097909d64d68274871f27544d689c9127a0e3a33ac9ad139219d2334c9ad139219a22acc9ad139215622abc9d5139226b449e85568cc326b43304563935a27242b14373935a27241b9432f935a0cba14bc9ad052d14164e4850489e327244d684f08d672724359400b9392002c69d8d50892b275c24a44af93ae12ba50ec9d51ca9285e4e48d389423272469b49ff93aa395a4fbc04b0c4d27a657784e1166e13623bec6e70ef918b6094862c826b0f6c09a83de86db27244ea89ad1c420db2408c9d70d5a20424f3cd751a7e199a4f2ca090c8a27ca4f0c9c9135a198428287ad06e519ae335832693bb2b6c02089dc93bf2d1416449dd95b604a40d2c4750349276e503895f13e520863a286810e9d012603a80491041276657284750591275e7b48aa91ed527567258aeb110e39324e9cd630b0d22b64568ae693a308f4320472989da2bbc0f98729175217ba4e7c17115b91c660948718939334b43478d2e861b38d41868e36933b2bbc4ce84d6889f0e0c5724047808e09b201fc03f0616113a4e2c44b1e1916761be859c85ab0df416a49c384d6065a338c6710ad1270613584ed07c50b5601e82d4937f2b5c047837d107126f6389812f035126ee4d68ad918fa201419749b591ae2e7446a49b184b2177432349af95ce122415082f686b70d6c4d6cc55017e315a347c68f15c526ae39f8e2c91232204448478f92221e3a3eec7d70fba09624cecb5309b9266e344868b04b12666574891b0a05265e48188ba932b192c2ff499384da09a421c498995ae04144c14987864e35cc6c446c582520f6a038c35100e20d62143c93d050e0b8c3d181b70ad63a92193c93d064d15a649e8568868324f41a04693927a1b12173c93d05cd19d649e867486db24f41b64593888e164c3498ade89d70ebc230845889cf139c275892e930b13ac290498395ae00ec3844173910605ca4c0ce2f103d10365778877081925fe577897b910617da4bcc963121d1efe6bb85870b7e1efa4b2c37f06fa18c443b8ae892b3345c33b8d188417067c105862081c338d471b80e10fa11cde3248b630c4104c60988ade8e5f1cbc39b8afa92ab) (q (ReplayFast.packedGroup 6 0x32c56c8afd00b62b7c56b891b0e621a0437a85f5047a091622a87d90fde13aa066c86d15be1cc434083990bea196c3a386c10dd61afc2bb83eb11b1032e575893b0baa174a032cad70912091459f84591afe098457b827915d609ac72d85c10c8a34f435984f519de21141588d4b0d6a16ec7388adf0e6209c41278e0b13fe032c03280631d360d6c15f873b15b231f46a3805b100a358c2c38a410e7e1b3c25e86d5068e28244f18eed11d231ac3c48665064e384c4c08a171cfa3a4c488844b019a0a9c11b84db028a08bc083810907120d34098834a868f2b7c3988aeb091219141228b3f08b2098457b827901960afc56c880500b634f427a8cef06b61cec6a38c7d1d36018c032824f1c1609ac72d85c104e20d1c153823709b60514117810702120e240ef81310c260d2a1a3ce710b7634f43598cef108a0ac46a586b51afe27fc6b1858714821cfc36784bd0daa191456f87310f9e0c9c6828e1318d627844c089e7142e15b473e8a391d2639944888e79072e3a3c465884303be184c3038eed068d0d3656f86810bea1b0c32d434b8bc220d42b5873c83bf067c18a40cb9a7a1acc27a8cef108a0ac46a586b50912091459f84591afe2bac130824f1c1627fc57b827902ee09ac72d85c10c8a16ec7388adf0e6209c40ef8a0913c63bb474d835b057e1cec56c8c7d18d6351c02d880509921e246b185870cca2904193873f1c261b3c4c084bd142e1b5473e88e91d26244422580cb0199077e69e86b309ea33bc42282b11a961ad42448245167e11646bf8aeb04c2093c70589ff15ee09e40bb826b1cb6170432285bb1ce22b7c39882711d360d6c39d8d471ac6161c520873f0d9e12f436a82bf15b231f402d88050992077c30986071dda23a463587890cca0c9c7098981142e39f474989110896032c1a341df95b213d40cf8314819b191456f8731068e1a0430389950cb61af42fa40cb812e077c11b84db0c5208bc27c81070212032c06680c9071214842324347925a35fc43685bb1ce22b7c39889e70d022c342b680a1083e28e44858e651eae39e474788cb1dea3c3c38087cd067b20442b7832510d220f2192cf01082e1f2a18ac86d15be1a0455e865b0bea238c35f86c1136a2364140838b0d0d0afe49d85d515e60304344892c849f21b424482bf07de2c82122c24515d508862ea8220848b12245728a0f123621b456f8271122a1f641928ad90f6a183c31b805b0cbe2b5c26081310c261834303824506960cf41a38269069a18c429580bf0bb2107c1c583ef01b61f74583831b062a041c08183d514de1a4c1e387a309f6093a260cadf0fb21224398891b10da2b7c29583ef10c22af2127c58f07c1091626083e50c75088634087450a4d083e4368621048a2b7c54181e70a96082c127820f0442140449c83eb07d217f257bc17915ed2cce041809d07a518d631a8ae4965b054c1634b2b8e622b7a594c7310be92c9611e875e8cdb19b42bb4b2195d6246c5904b2395b2214c57c823511bd2c7e20d8b1e96431f642954b1f8842288a58ec73b0f5a28fa18ccad900b60c6418a8a2296331d042fa4b09952e176428b8b08962b051c2034b13828e00aa588c147161f073c41a4b0d8c8a22ca585c51d0a811b6e36d86dd17012c264368a9707191d4e2ed85d90ea52c1e14082f68abf017c02d855e960b0a041484b038e62266c31e4b0188d20caa39dc6630e76284216cc74505b12a261f6883c89d72b640d98a888607246c28b87ee81632b640588a88854f2b6411b805b054e0a84244826709d60f5404b88de818b0a0446940b18162031418146b995b2040c35c4aff8162031417c4a6f828e1054202461b8d321c3453746018c36180257ec0b1018a0c02275c26109d62bde0bb825695eb1a343988af28ccb34f46a3866515bd17be2f78ba90bd52bce31e8b6b0be92bc66b983408ba30a3c2e849bb95ae31ac4dd4aed8036006400e81ac95c3390c3694ad58ce216fc56f4ad395be19a42df86709227244c3074ad1800a1df2567c0e105061e42566cd470f9d291e5738e210b82291a4f3cd5313cd0dc61b8832c95971f644fa49158baa24524b9c3d5098525c654c88ff0c6225cc4b8841e959319ac2df4ac786820dd2562ce8f07292b0e3d58e2c95833a441ca4a5394a61e42043c1df010d261611289848edb239c3b646e396d21b8a3a9c75306ba096255fce2115ce38545558e291c12170451c4abd8d021df432d46658cca297a1c6c5db0bb2107c3a9877b10790d261a4838c94df29bc0b94abb84461c2255cc7cf064d2ade5aa84d8956b0a5c2d046959c86285a30cce710cf90e464468e2d1c861b4c36a83908c0b258c34a86050c322652559c395072d0e467148a17147239f41c849e795be34f42df89e68f17396c3c54ab19dee3c2479186a109360dc419684af0d3a3c7420b4aaf9c122aaa2e3c0dd01ae1c2422385c6955b39fc7494aab8ada2874552ce210ce50dde13f841e85c71a441bb82e294c3040c083810514c118ee5b3863a9547088c3c04aa1953a1fe24b7c04505d524ce14f83a104ad203e4218f0d082e3c84380880e9083004c00a89328eb31f540b288408d27057c0b187588c0725bc344860286eb1a4c1ba42e785ce0dd2363c6930d8d27fe17386c686e312541b84349892a0d22369c9ff0da52a7e4ff8e6a942f) (ReplayFast.packedGroup 6 0x82c56c805b019a0194244816f0a7e17d41c88209047a16e40838109062a22b417b80b305020f54142800909ca15ac2c7812b02420f6403f8834862b042408385b90a7e05bc277873105ee02cc14083d5050a002429f816f075a0f9c09883148cbf19141c8820901ca165e08185188aa70bec1ee80850a0701fc0df4009801214541948a0f155213044da44f395d60e2c4368b2087cf0eb41a6873108ee077a1a6c90707b507ae31e863f01c607aa18ac3db07ba10c42c740b3816622b217dc09d010606fa153c3ed129508ce1138208841f1f041f9420b95d6175456f87311051082656c805b14ce0baa101c2fb016702cc17b40cd8c8a03320f5caeb12361d6c31885d3047a145c1c5834d02061462066c06509122b7c39886f50bea2bac579863d014208f456c85d915ae016c101848915be1cc45798ad900b617d4066878b15d618f42ec80a10a8607aa101cae508c2162c5048543060a0a9c10141eb95d6176427980e30f6a107a066c0cd15be1cc45798aeb0c2605bc4be819f15b20c520f3c6dd043e1df2066c1e7087a05bc56f873115d62b5c31e861300ca07ac066820390da2b9454186130e62067c30b86210cbe1654165837d04121dec3c1841f11e6080c1f3827284132a0c4cf876d0a06238c10541eb82de2b7c57587311506184c3c28a1b133e083a0f3cadf0c2612241d68a090e6213d430b8a8315d607ac5758adf006202842ec854315d60eb45048adf0c261cc427a819f1506079c10482730f06083c4cf41eb88b2118457287851236156c3ec86370aa608cc105859b0d7607ac54d88bc8aa7267c2a185970aa51ed6575891b0a2e0d743f787b385020bda3c5c23d16590b8e33e82e2815b03dc17b8063015a2bda3b7c0bd0c4d1b9637283d484730514587420f95be2a0c0f3820b0472083a3b5c5d51041117622e83090b151d961c580c08dcb2c7c372473d82de1c4c0df46cf82ea095a19ec7310c2618820d7cae512362b7c498834b15be1a043988ae50c861ddc0d7860f067a18da361c76b15c91ace11b85e28d0b2bac30e82a10f6614aa31dc76515c9130647284c08bdf2a9c415420995be183431082090cb517863068abc8b57187c47940a5829a1c3c05281b880cb01945778aeb10ee2b7c5398520881b2bbc346840c8b0f2bbc3468a730bdd149e3c084068a432bbc34c892689f3073c13644d980a60bea260c8e107ca1574585446595de1a34494444183962be210ec21d04e50e6611e88de8723299c07b433d8ca2196c55e82bf90be1e7a032c06515d60a84572891b0c3a21b4295833d00ca2bac1508ae512361874436852b12762b6402d838b09122b5c15f8237045e169c2f185e6857f12240328aeb10da0a84572891b0c3a14ac1c5893b15b2016c57f8adf15ae1cc4340839108a21bd415f85f4872312240328aeb10da0a84572891b0c3a14ac1c5893b15b2016c57f80ab049d0cf649c893115ca2b7c3988681067a194c5108a1514e90cf656f868104e22b9448d86350e621ed430786510732196c55e86eb10be17f41f542bf847a13aa127c2a11c122b7c2df8d3d15d62b9448d861d10da14ac49d8c7d052e1abc1588d4b1aa635846bb8ad715b220146358275163a351c3e783410e7e1acc35a86c71c4238b436488bb0bb602fc1a5868100b60e2c2dd8e711d361cc42448d7f0bea0c9c682823d1c26207c4f0822f05d601a427586d313ce04141ea844110762bdc36a8abf00c6018454f8e7d1d2624441cb824f12e22c247ab84b50f15093e57582a115ca246c30e886d0a5624ec56c805b071638842dd8e71075a12241278a6f028e0f1c30d84ab036a02141f0424f845e3d5c56c83ad1d361c3c2f384c900c6018417584b5133a1e8c26c81071cb613ec2748390848b105c78e4065875a19140328adf04e2093c1358b3f04c2099c72d8ad7048a1a0428a8adf0e621bd42fa8af3047a2b6451282bf1a7a2bac56f8c6b06b61abc1588d4b0e622bcc63e8ad9100a09d458e8d471ac6161c35986b51afe29041ba805b0c7a17642fa823d01421bd42e0886d1d3616ec73884891aa61f3c2df83271a0a0a9c3d589e119de1b3c4f384bd1c2a1b544c08a171cfa3a4c4888397067a263430386571dda096468c844b064628e47328e791d1e232c77a8f0f0f9a1c04485892d13c63d5c41e8346867b2b7c57587310bea1d1c3a08af315b2016c31e85d9047a1bd443684890cb61bac35e833d13c623ca19ec4550f2624b427589170fdd091656f8065049e091419e8680886f08dc21b434d8ede1d6c2dc85aa86971764342434790220c942b740cd9432284c066433d84ce098459f851515be1cc437a85f515e608f456c8a25057f2b6402d8adf0e6212241a685e30262184c12b809711be041c08483d5028a0d2a122c24f04d6396c13385c100ca2bac4368d7f1d3616ec7388d3d0d662b7c39882710912354c2df868106b6164435b86f50bea028431e86af1a0a2b6463e823d18d617641588d0d00b620146a58b1d13c2358433289e70f7e0d0419383750f5638543678981097a285c36a8e7d1d2624441cb82bf15d621b448d8244857f382c2b68a391cca39e474788cb10860a9c0ef86130c0e3bb412c8ef51e1e1f34380890b125a3d5c19e42a795b205bc2a881b307e60f5413681950986019c2b8424f89120194575886d15ca))) (q (q (ReplayFast.packedGroup 6 0x12c423183db02622b8c57585d515b22b5c05f8ae70d1a1334267805103b22bac4848ae30baa2b642ec85db097e2d5c2dc8a9d012e234c1408215083e2514214871b053225320ecc8410c521e5c574844714e60eac32a87a500061df2028c46315c62b9c26684b1097e133c289851516ae1fbc0ec805109122b720ecc5cd08c60f6c04c8aeb0baa2b6456b80bf0f2e1e940228862835f2b8c57585d515b22b5c05f8ae7099a12c42678b570c3a10ec150852b0fde2b940d78ae315d618743f78ae7055a112421d85d90bb61ddc26684b1097e144c28a8b5700a2095c01486570c361b120d7c1af0bb2176c346827f083e1b1442388cf0e1906be2f388410c521e5c574844714e614c43d287bd10c501462dc852b15d6175456c8ad70bb202fc2ed868d01262a742d3805d03b22bac2ea8ad915ae176405f85db0d1a25c430d83db081e1e940988a61000620fc02882eb044e08f455e88e3035d076657488a706a20de438685cd07b6043c09c809904da00ec41f805103b2088c57c812107aa1892386ca710e1a29a22aac68d0e62155201acad7017a00d457c885315751e9623184388eef13345ab87770f491ed611e87228f4b005c00a8ae70bce1f823d0ca710f411dde3bb8ae904c50c76573851106391e8644188948f072b8c39687410c810d1e56e816f09120d1a3bbc7770f06098229dc3d50a751e0e5718aeb15ca21dc3bb80cb15b22b9457580ab015221dc56e868707162c823bfc48915b91dde26683b915cd0bee17d8aee8d672b74244805b0d651dce1138731126e2b6a3aacb4505f111765d389f285bb117442e82dc8d772bac3ec862f15ae023c093465f8d5e2b746828d0d163919766a38d630f7d196e5228aea8caf019c03683528c77053431645ef95b62b5c572804100de16922f2c35b0d5e343451f8d4909e2297c56f41a7834e2b6a2cbca0913e515ce30587a08ab3156456445458f4a3c5229ecad9012e29420d4c1a915b5140e134871289f32b6463e88050cc10bfe57382f916920bfa279cae910f21d52277cd171a322b743e484f881ef16e42f280f689d32bbc34c885889cb01fc04283d2895b1a642fb44a995de220c2a2447384121a62219c68d0e62028423c823d0f1614641fb847310950f9e0ea8540807300e45724347838a014c284431b9e023bdc7848f23068d0afe780880e849f247445a41af953a10a446b815305021002032caeb15be001c1e183b70819002632986510c1d001e00482a115ca2bac43680cb15b2016c48d861d0c6202fc342893912620e2c0328adf09de2b5c3988681154e0f9c22e865b0c1a181c0d7841f072208243bb87a90b72042c2f788d710b6285432b85770e82001a032caeb15be093c43b8a730a4200241508ae50c3a093c21980bf15d62b7c56b88770d0a0e2c2ea8ad900b612242ed85d90d1a13bc39880650c3624c449c83e708ba196c09881af04121ef40818315078e29bc25583dc835f24e432981ae849f2b7c00482ab05422b94575891b0c3a2bbc18d8631017e2b5c342838b0cba077c340873109de24c449c83e708ba196c098824f0d021cc4572861315061e1450d863b157a152c15f8634849f01942298645088615cc127445d8f3e217c16e43e78d021cc4572891b0c6a1ddc3bf841f0c0e2af432d855d0f3e28543b9431b90da2baa079c3d501e602de05b82f8862b040c1ea808304f60be20efcad900b612240a880fb0a6608dc2c684ff0c2a040c11781df04d90bee27f844c84b72b6403482eb020a0f54105c3c7019b09ec205400980122bbc56f8a73019a14820efc09715ee0bea066c00910e22bba004c00915be1a02056cad905d602cc1ea408386361f42031c91b0a2e1972004cad715be1cc400480bf10510026322806300122b7c398820b15b2016c06683ad00ca1224041806315be1cc41058ad900b602b4004853d07162c82056c391041203942cb408395ca11842c58459060a0c1c18585150a2612b42fa894f07c608f41ea826d11be0f9c3c0406380122b7c398820b15b2016c03284890a7e17d411e808315ca1174230858b060e02b425684a909ca13a412d808315ca11841d68009015a13a427284a900ca162c183845d15be00c429f816f0e62082c56c8aeb07120b6c591806315ee000420f860703be278c4a6425b8652288a056c0cd041605bc5758ad901062b9403284610b160c2c182853f15be1cc42fa823d00620eb44a7819703d604c457b800103be107c32d86bd13c623ca041cadf001214f4244820b0a7e1cc42fa823d15b2016c056838b1641002656f8731001202fc414400980122b9403284610b160c2c1828489075a191422e8adf0e62082c56c805b019a0c540048ae500ca11842c58307060a12241d6864508ba2b7c398820b15b2016c06685f5047a13cc183830b060a118456c805b075a12241c482db04b62bdc0f5894f0ad6072c04181b489e70bac08383d5129e15ac28a84fb06510c5622c85150a2617d411e84f30aa60c541ea825b05b60822279c30715b2016c272856b1646214c1f3839b05f6072c28183d887cf019c4248570862b2b64512805b0912154c0cb81eb0b0a095a041c08300fe0f620f5cad907aa09b404988de80132b7c398820b15b2016c5758009017e00c405081ea80132b7c398820b15b2016c279865f09e62b7c2778aeb0e62) (ReplayFast.packedGroup 6 0x2b5c12f8265099209b41ea811080ff12c400b89c305de2b8c56f802d8d1a00b200bcad70b0201fc5ab8aeb097e12c4266803515b6100456f8ae30d1a10c428785ef04da0f5400b8029099204dc09d822d0e62144c0538111011a186a053c03515b62d5c26784bf096213341778017080210c4272858100fe2bac56f8ae30d1a143c2f7826d00060f5401484c9026e04ec11685130a2a2b9456e861b009e09e4420808b153a16e404b80a7005e056411480d908a611543ec8432814f2b7402784c915be2b6c5718709121a08a41bc815702aa08d40538a23106a212c0a988f30a2d056656e815702b2055411a8a23106a0e2c0a981e68c372b7412b8af700aa00cc3848849045117be13488a7016a043c20587a107c610ec0fb45a785b618922c0c50f006a2b6c00b84010862139456b84cf097e00d456d82ef099a12c45ab8add15c62b7c398868d15ce016c2c084c913a216122c0cae715ba016c0818ae315be1cc434681af15ee2a744148add15c61cc43468aeb014216041c58903121203f417584730cae07d431f827101a116065758ae30e62160411e88308b03130c16385b90cae054c46983cd11e6229420f4579846e1ae2287c48515b913965718adf0e621a3457585d5105110c601a8adb15c62b7c398868d15d62b642ea882880ff00d456d8ae315be1cc4575850f006a2b6c56f8ae715ba021403f8ae30e621a34218805b09ca06d429f823d0be9143e56c85d50a1d14be135894e8863122456e40d195d618c42ec841f01a226c2215c07f010a20d2214cae700b608bc56b440f888e226456f4401806a2b6c5718add00ca2b9a00bc263099a2d5c00b8ae68757010c2fd43558e622b7a00bc017002a179c3f042ef91062baa12dc26307b500d601a8ade83ef2bf445380f1016a0c020efcadd0e2609b40a383d2806b00d457340e7811e20e201ac03515b90176441889a80a30de43c0403580ba2b8c3468aeb1106077c5ab85150a26133c258877700a22b5c02e84bf006a05bc57180e715c614dc572826a81cf18ec56c805b15d6220c24481f715d6220c12d84c9042a039c59e884b0fb22b9212dcad90a6e2b9413541f78992085454e88410b72234c1408951100e102c0fa896e83bf2ba45398a9d15d629a44f5897512ee107c311403595d6220c1388ae3006a2bac441853703be2b9201acad9006a2bac3468463110609fc09481f715d6220c2e987d90bb61764544841e83ef2b942bc879a806b13240ef8ae50fb214ac1bf891b15d209a401a80e7042900d6264805b15c61a3454c8883091225ac01a8a690b7207dc3f5883c806b132407e810915c61a343d08463153225ac1ea88ff025e2ba41f08841085610c401a40e781162104073883883bf27342c04035806a095a02ec48915ae01441388ae30d1a1ddc2678aeb0716220c49d8ad900b62bfc02e8a9904b62bac02e8463127624e4498838b15ae014413884cd0962144c28a8b5704fe00a4094896b15322b6402d888315c61a341e888ff0af22ba4572808f0fb220f420f8783115215ec1aa828900da0d7c1b381df045d096e264896b11fe29a4574826b15ca1f6441e81f70b72210410ac5e70d9d07de56c8ae30d1a07dc11e8237102a1b7c30f86a9083e19020fbc16f09d5077e11a8af880bb01445758489071624ec56c805b15fe05bc56b8777097e133c5ab81df00a22bac1c5893b15b2016c0b78ad715c61a343bb821503ee2bac267805115ae12241c5893b15b2016c57f8b57097e13340b787770a26145412d8aeb12762b64441838b091205bc3bb84cd096212fc289851516ae22ec2d18ae906fe0174014814d011e1024093813906be24bc1e9405d95b2016c24485e70992022c02e883884b705d412d816f099e2d5c31d425b84ae13240d7871300ba2b6457180fd05d607d41e941f795ca11a4150846b10660af411387310bde277426441df83be132431d41df95b2016c244827115c61a340ef8173153a20dc5748a6f04b609ac1ea823d15ca03f42dc81f5102a1b7c20086a9050219042fa889103ee107a10ac5db0bb20a6202ec1090dc901465738051042a2ba402e8ad6842b2bac028837f15ce1ddc26684b115c62b5c02e835100e2022c01485e704ae220c051817501962b6202ecaeb10ee25544cb868480a32bac4418aeb00a214bc02e893b15b102664bc892c80bb01442978aeb15ae24ec10a8aeb00a2168c02e86310a5e1ddc264827f14e22b8c3468aeb0fb21fe449680a311a2026210acaeb00a2168c297838b0c622b9c571868d15ba05bc244805b016613ac11e89ef068902661778ae880bb01442978aeb042a2d5c5758ae700a218c42d18ad70962118c362852f0eee133426783ab099e13343bb8b570962118c36284c915ce05d412b81af0b9a0f6c04c8ae30d1a2bac2898515153a017449c89310f0627ac53488ff0af62ba4453835105120de4087813904da21d457c43ab82ea132412b8ae30d1a21043148ae9088e29cc31c89eb118e29a210ac93b15b106be049879680a32b9c3bb84b115c62bac5ab85d515ae2b640d7817500a2095c0ec8ae315d62b5c2ea8ad915ce06bc0ba877700a2095c13f841f0bb2176c346870d042a2bac3bd892d0d26233c295421595d62ba40518517108e233c29541d988c61b12028cae315d617642ed868d00a21c3454e405196ae)) (q (ReplayFast.packedGroup 6 0x9840cb4009806a2b6c26684b115c62d5c0048ae50232293c52d8ad706fa00541358351000e2b9a00ac4470d62029c098854f1385002656b82ef002e174c1c58ae3006a2b6c4558009002a004c26684b1099e2bac04584c9035e1a6438f8ae70912016c014803115bd00a628c84eb01de168a00bcadf15c600242668aeb15ae022c0438699099e02fc14e85b9153a17542ed827905de00d456d84b1097e144c28a8b570e620fc4386805115c62bac0048279026200a400b4051805202c414988ff0c0e1aac535851704b21b7c36e871b0e82054c028838b12060fac1448ae7091211cc068810704e20312028c3f511a60a0403e40298bb60a62004c03515b600240148aeb15c617642ed805102620a6400b4051899e04b2014c8ab15ce016c3874009806a2b6c5718b570012001c573400995ae2d5c28a85130962133401a82ef02b2002403f8a4f14b600a45718adb014e04dc0288ae70bce122402d81f700ba2bac2ed85d90531017645584290a32017403ac2630cad014621e845115ee14fc131835306a20f8c08a813915ce22b402d812114460d5437a402995d62b8c56d813712d2259c20f88ab090a2b5c014845115ee2b9c13e831c8053121457385e7063a07dc13e805c801300d456d80090c262b7a004c05102620564177803515b613342588aeb0a2614545ab80291386055452d8137010207b4098815515c61ac456b808f15be028400480750002098c20f8259114e0f741ed8593021e10d42dc8b33111608ba040c08100220442040c25700aa04dc5758ae70bce12240598ad715c62cac004805c80eb055412b84c900aa0bac0648627087611241ed826900b900260f68ae3047a22ac2fa89031212107c109800880a304c40ac82ef006a2b6c26684b1097e2b8c57585130a2a2d5c2e985db017e17542ec8ad703ce00a44e18155149e296c52a81ed07da107c28b8001042e084c295848504ae015421b80ed010208f402884470d6208042fa85c30ca2194c2fd880d055a2b9a028c12701de014410c807500da03f210cc26d078e2c4a0f3c03515b6184c56f4159806a2b6c5718b5702b2079c574821912ee056210cc0b10c1200a20f3c00715cd05665718aeb05de0e2c2e9841f12ea2bac57182ef0716174c2ec830315d200d456d80b10052184c56f408195ae175405f83f30366055c08487bd07aa040c04080b507ad055e10c84c281db08d40838219098500a6014811915ca02c4098803515b613342588ae30a2614545ab815515ce179c08880ed0d1a2b7a076cadf006a2b6c177811915ca04dc5718029016213342588aeb0e6203b411e847881db181c573805b09122b8c03281b302ae09a40f38ae70912016c163815303660564136851901da01320f3c4290a2202fc4b98ad682b316e404a88fd153a1aac36e415795c60d4c1a8815906fe1fbc44e851082232b8c57380650bce04c457582570002098c1ed83dd06a60d4429b845b0272045457c8adf046a181c0ac841f0a210176264825700aa13aa014c03515b62b8c2238ad715be02c404780290aaa022c09884b116ae2b9c2f38111023200d456d8ae315ca2bac56b82ef15be1a34047802901162b9c2f380a10162181c26684b1097e2d5c28880bf0bb2107c181800104ae2b740008ae715be1a34047808b02622bdc244804d03ee09b453781db00ba2ccc294411195ba016c0aa8519047a044209dce91119504660588131006a2b6c25889c30c262b7a058c03515b62b8c3228ae3006a2b6c03f8ad915ea2b7a03fcadd15ae02c4571803515b61ac456f868d081e0bbc03f8ae5026e111c2aa808f0052022c00b84cd096212fc5758b5702aa2b9c244805b0bce17bc5078111047a046428c80bf0a21046602d823d036613ac1f9826d0a22075438d862082232b8c56f868d0d6211e2062c3dd114e0d4409c8156816302c421a843b087a2bac57181e70bb202fc01a8adb05de01fc5728adf0d1a04dc258801715ae2cac0888add099a12fc289851516ae2b9c003805b0bde031420f851704520bdc27588ad050208d4323827102760f7409c81188453212c1a882710792229432340c595c618fc2ff878b0be902c657581e7017e00d456d82ef00fe2b945718adf0d1a04dc258801715ae2cac0888add16ae0f6c1f0826904c602c41bf8ae70912016c062863f0bfe17d40a9823d0f1606d457b809d0451031656e8ae700fe2b942588aeb0162079c1bf8ae3006a2b6c00b8ad7165604445ab83db04d209c42ec80bf15be1a3405084bf00ba29bc0628ae3006a2b6c50786450c2d08a63a481ea818b0f5402180da81632b8c258803515b6005c56b8b2b02222d5c1ed827107c22bac0f385d9017e0bbc03f8ae515be1a3409b8add0a261454573848900b608a431f85ff0bea054c11e878b036a114404e80b1018908a657385d9017e2b9420f85170c8e1fbc31a828105fe064c18c41e795be00d456d8ae30d1a2cac322863c82b32b74573842900b601b428c415786f22be20aac43d04b62bda09dc27104de229a062cae30d320bbc01a8adb097e2bac5ab838b0fde1f5428b8ae70c8617fc4a685f50d9a1b2c062413795c62bac2ea85d30bd21d6a088c2ef15be29c4088405195ae095c0198137121a01441f041378066012c21e843b0edd01fe177807f149a04465718292814f111c35885f2811b) (ReplayFast.packedGroup 6 0x192656d813113ee192234bcae30d2e16422adc05b0939057e0b78023003e006c24281de82b72b6c0af815b1436156c2f742d584d611841d1834d08720e6c16a47cb945228044fe47c995d625dc4ba89eb143d1dd671087748f8b1edc2428a3a88cb2bbc43884648f7b080416347bb9c422b9c36486d113aa1cfa3bac7ab0ee91ece40b8e648eeb38b440f45f7955212fc2fb44dd846e1dd2226c4dd16ae1132208c16f082105160a28adc8f4b0a3c4f847998f5226c2207c40f060503b60768e848f2f02bc05588a08f2709ec20983548f1b2bac42588388d931b247108e2c8ef734f432e45a180b6122417b43cd86b616821e4c3c9079a06a2092cadd02a2049232aca810e4e19523bbcd7f14811dd63e78a808ebb1d1c3cf475b8042008c00e84ed0be51d6654c887114d11d3657187450c811cee3ec892d15ce2b9413f8739853e095a38fc7990eea26c2388cd611aed07b650381ec8d0b1d0439544a592b21a1213bcaeb0fb2129431741c193ca2a5c49641bb8fb21f120a2c145038206ea0f6c1ed08ee09dc572470380a607140df469d9c421eac71686c9103e12f450b8e7d0de223a437c8e931222112c7868f210d42126c1a484af0d3a3c747848ef511963a3c3818e788d0f2b9c13e86868c5318a456e470d95ba016c384cadd029a18a624782c684ef277c384425d84ba09da26ccae70736123c26c86288927124c19442d1860a0b42384c47703da0b2a383cae71c42038436847039c261c0a318c62f173a18c2382c7d9140e08621efc64b07bd14a62948aee8e07291c73240ed81da3a1a04eca0f01391b960e88af889431e4c25041138226023c06946e395ca0df402087108cdb1184244845885df2b740e282ee88b70fb422d466b8f1234f4333835b0e76199456f866b1359100e201866c88432b742c0864515b5106e73885bb1cf23a4c74782bf9222232c1cb82be808b011420d842110a500fe5728469054200fa1d7c85515ca118401b808f075d1b861ad89c685a30994168443795ba05e402a84368db339945298a388d9f2b8c3ad85d515d51b2e5778409155225ea361c5250c7e1ac601080e6890702fc31141a58262181c0d243018042008c57382a1073609ec24183008d530e943c083e08c571834315436386c62b9a323c96d0a9d02763ec869a808f027402341bd8c8e2baa0ddcadd03762c5c0de469b8c8a0862349c96d0fd627ea2ebc681165116d656c85b512761d142ea85d68d0b19bc3ef84ee8cb72a3c429465595be34f456643b18a860ec2294c95f0a51194e56b8103137d19462f680030605191e436865a8a5329c4294463f8a4a0c62290c1f309da148231dcaa90e950cae2f3832a8c73187c4a586ab0dc114e6131853885f72bbc27683a505f5052627f83a5029118a6411826c8c4f01942c08ada875f0ebc43f445b9532116c5bf85f68c370df442b461981ee1b72304c6191d2117fe11e82288bf32bbc55b84dc8be70e9418c45f18c4618cc05f837f01cd0c6613683c70631031e0a981510db1030e06180c706a117be56d86430c2d17ae14c81368bd3019456d45e5846e016c0df45c388c61492073cad707aa039c13645b195b604bc0e081a88ab318f43208add047a016c163853f02e22b6a190c3211a2e0ac44228cf119de2cd468c42f395ae010c1794293882a0a4a260c4c115b50c5618a8ae681c721ec071438d8ab22b7a1b9c86d07190a9e0ae82a680130dcc004406380c62baa052c0a515b9168e3618ada82c7058c544459f91062a8221bc43715b915e62bc8ad8819b256c066459395ea2b8a11cc23915b90b6616c8ad88b030a845804555870226122a7c86f1391153643889cc89af1edc51a44b795de12dc26b452995de17e45cf85ea845308a457140878666021a28bc6e30dc103de11e80f68a1f0e2c3d944e591662b8a258caf315c505d61568174895b21cc2d844a382be1d6222ec88f0d250c0e1818e8488b717c45774451803a006427740e38c9a0a3c32580e311251126514875c88773bb42cf4091846e024439c44358af6128a044cad70206022441c41a383462b6a219caa90a9910c62568aee88532b8c3228b0288332c0c571440f850a17b2200ca9911b90f9e13885cc86ab102c597840685272b5c20983d5052608945514327800e0eb427a431d8cee150218cc2690b990c0e74388b90f190bfe0b78ada85df014c1f9429393061c1c1e3426f8086185a12fc199032a0352124c3a30f0211ea122c1030e0d08b60e283e6841b098c1ee410d846a0434124407780ee01b4106422988322df41a2421988ba27d2105c78b04032cc40da41ed9412281c56d804115c9079e573848f00b61d5434341af95de220c2908ba51059056648f8256810f022c043415584f6250a09cc79f0d021d3209bc6450f75048673f86f111d21be435183710d4e1a847908f0d0896244408cca7b1d29044626182eb0b720e2c54e888311a503b647788f715f5034678088431e1a0c6a066c779107900d61ea80450199001e01a8adb15c62bac0038ad90baa2b7c398893c818b003c12b40b195ca2b9c57e83050b1502061c78691036e16ec72e4007800e2b7203fc20b04d901f621d84350601017613682670871014634d87048053297c56f40098bca0c9a003c03515b62b8c5ab800915d2001c5734017895e1c0c122869c802b))))) (q (q (q (ReplayFast.packedGroup 6 0x107c0ae87a908ba09c4000896b14d207cc56d8ad9115e2b7c1d285cd018a2b6c56c805b02c2212c1c4838705250586247810f15b22ccc27583d5046e03f43e985b90f9e235a062c8a7099a131408a80c515b62b6442583870525031626a896b14d207cc56d82710b9a2b7c56c848f16661d6c4b58a6914da29ac56c805b09d60f5411b80fd0b7207d41fa862d018a2b920aecae90a9a2b7a08ac23b0712124a016c96b153203cc014819b090e00b456f40f381e625ac54c8aeb110600b456f40f392d6011c014815d14521edc0888add001a2a6405f80f30052298c57540f393e62bac20f80010f52117456f8ad915b611dc08a888312d61a34534825114d603cc1da83b308460a8c57288010a5610d2079c27111062b6402d86c50b9a0d3412b842305462b94400852b07160fac39680f308e504564b58865027104460888645005225ac2cb8a6315d50446322802912d6044423b89f314c62baa088c1110d1a2b7a088c96b005219140ae8a99027225ac0068111076a0ecc0998aeb013a0454574854d15bd04463db86450052011c56c8add00b625ac00681110c3a04dc5728aeb0546107c3d4845d04e20f6c2c28adf047a1c2a088c029008e2b7457587b70c8a2b6402d80bf0bb2176c496841f013a058c3d480b104e20d341ea8111047a17d43988ade82bb27c45318aea827307cc4a0875915d104ce30e82a3026e2b92014c04715b22b7463e896b001a05740b0827f0d3e192c09989f308ee00a42a68ade80532ba472e8aeb18d613b456f87a10c0604e413f8aeb0c963ca41518e9b15ca382404e8d3d04b63bb414b86af0562197c6a688051a0a27846a489d315b61f0c67884f100520d041c68775142e002c35a86c70f7612f47388e7d0de223a47108e131c52292401385b1159e194451c8e931cca244473c844b1d1e232c77a8f0f0e02005c348867d0cf619cc6bf8ad4827304e413f842304b504e656d85eb0272045458d808f076621fa12dc2570766096c14dc131129504e657485eb0b0604541cf41338c3a2bac3ec81330a9a2b7a099c69f02ca05840ae8ae90dc62b6c56f87fc822b2b94135859c808f1754575400d801a2baa009cad900b614f2006c00d15d221c454c82790bb60fb42c48ade801b12e456f83c9099e2bac5738a991106021c34c84ed12d60f442ed8683072e04e413c80bf0f420eb4023838b15d6021c1d6896b11060f445368a6b0a9a2b9c276808b001a004c1cf87a902c609c41a88353070204541be8ae5026625ac44183d114da29ac34c87a115ce0e2c21a864515ba2b6c244816f0c3504ce14e84e30b7204cc41088d715ba0a243e5829b0912016c0bd8a23047613aa023c28f083e187c15380470d5623b225ccad90baa2baa21ac7cb07d61cb43a085f48793021c00680130d060e5c09c896b01160e7c13c8a99017e10d42dc884109a612e456f854d15d6176c44183d1101a2b9c023841f02c609c41e48350886b2bac04382791532209c147869912d6220c20f83d10c3e0a9c36e86ab15bd0f261bf852a808f1a644b5864b054e10fc31c813115b608f423188df15ba0f6c1f0810302de09a402383c8872f25ac045800d00260e7c13c8a9915d6220c3ec892d15ca1a7c1be8a6910ae2b7a09cc8230d0604e42a68ade8273021c34c896b01160034009839f04f22a6405f8aeb0bb6220c1e88435001a004c1cf896b01162a6457580870d32220c276858319e22b6c1e885db04f202fc138835106fe212c1be852b15ca112430c8e5d15ba1f0c63e8d0518d620140068d7f0012021c1ad865f0d5e0ac46a68d531ac21efc4f0856106821eac3348ad51c2a260450b800b0d6a0dd436486d31ce239f43788013073e2a6434c888309da09c40458351102e399408c8e9b12220e5c1be8ae502720df47048aa4827324c449c8e211c120d4c4b583d10bb63ca413c87791dda112c09c82510fee16dc71b867b0c1219f44658ef51e1e1c0400b8691036e3a1c69f88c9048e0fd209cc087110613b44b583d1017e1a4c28587b70e36273c30d829d15be16e453681388c330a3c12c82a713b627cc098847704a20f6c269829d15be16e453583f4886b058c14782590f4a0a9c4f98a2d14520aa41288adf0c7218643a0838b109610d4295885712322b92411cad90baa2baa341c5d515d5186630f86390d56186230dcadd09a601842e680fd1666043c1ea458395d204dc572837d0b050fa657583e907d614aa267c00712d613342678279153202fc56f868d0a9a2ba414e808b15d616e42ea85db11062b64534808714d629b41fa861b15c90fd657587d90892208429583f51232096414786390eba1a0a410c93912620fac40fc7410271140e56d812902d61b1428181a8802f3bb477a87cd0d42126c00b8370902308d411d858e901f2b942fd85c504e22282406cadf0d321e8237bc67f0ded153e30e82a10bce2b9413f854f04b1014602884ae80972b6413683d5009603ea403cadd03aa1ec22c9c6450b25080656e848f02a21f7411b805b04011ec656e82370f61058e0b2848702c51a1602180410c2d11be56b84c907aa023c23746099cba19fc30445cb8d021cb4342459b8b361ba447385ca8ff31f0c56e47e1922210ea245ca1d1c4219ca194c38909160ca23efc41507351f7656e805b091e04923e8c27d12851f3e28680030ed1) (q (ReplayFast.packedGroup 6 0x10d47328f01024112e621a84b39c4238a204bcad9012e016c1ea80bb09a10c162c783da83372b94182819a859f2b9441282ce84cf2b941828267059d128e36f878b0db5049629f812486b70d6c5088d0507990176291805c89271ef456e4487890e2b7a246ca2f14f9121e4c385be863b157418e4231945e1eb41e441cf8e2609b40e780b2845708ac11885fa88bf156445b8640867b0cf456d445d851623d4478827287c30f8459f83dc88b727041a6885088b33574578444f82a216343654297852e28446828ab4889b0ebc51887f919dd10ee2f88aea84eb07cc13a44359c8a285a211ce45153d108672286d2883b390c54f44118f561b22200c7ab1c5d0fd639f86c886430c846a5400b8642002a158c2b11a950fb61588d4c87a30ac400543c98f12199a1d7c7891a910d6e1ad8662872f0d6c3574297852e198a16ac2a105a90e3638f825886ef05ec2fa435388b62bba1a0c2a10cd90bfe2eb8ae285ef118c458412f825e1922173c41115b90b962ad8adc85a70b4c5724245848a2b5a0a0ca7f028106060c08aee81b3036457142a98b262b8a153c5ad0b35057e0af8adc853b113457742118c622baa0f1c7d70c8d065e63581630d02084439886450961058e6bf835b0d5e0ac432f819705ce29040b181e284b7177406540cd8faa220406641639a0a2b7456c8c7d100a27820accd7f1a0a0c846a9815906b60b9c32f816282bb096c6c08d05064205741738d3d1482352c32e835b0cbd096e56e81611c160d6c32f825b1a0a14dc56c8c7d100a31ac4f0425b9a0a0c840cb81e30cca2b1a128caeb0fb2147a108cd0506420ad40cb8d7f05ce290437081e28417283c105416382c62902105c7d913e508162128975083d07ce14b86ae83c735346a489d283b731f414b865e83b3354c2df87108337099c2c541978016353435a418192d613a20b1cd4d1ac21efa0b0c35b0d5e0ac40058d3d1a961ad4363865f0cb9057600586b51a7a352a0accd5300161adc35a85bf1a7e352a0abc06505fd046e49781a882233bb436b88e90f2a10ea06cc731127902ce39b8ada808f2b5c2b8844f01b100de0c0817f01b900360068ad680532b7411e81530415003600685d515d50036006802915ce00dc0238add15d617642ed83ed01661a7c1938adb0c8a0a9c014800d15ce00dc0238add064e2b6c57585d90bb60fb4059860715bd03ce29c8214808f011c57540c58bb2107c496883c8167176c20f87990bb224b2023c5db0c3a179c0b18376806f2bac1388ad900520eb4573800d153217642ed888307da00dc02380b300021ea43ea8827083a128c2dc8ae909da04e456d815715b22b7457383ad15ee09c457484ed0272122409883dd07b62ccc062868d15bd031622f811b15b62b745738489017e110c5738ad900b6220c32281110712196c07980c482af2b7c39880570a562004322861681672b9c0148add0bb2176c006841f091a09fc2f3832715b61914153860715bd015e3f888030a55011e01b85d90bb60fb4441827115b200a41d68ae7001a015c0ab88c50456011c2a785e705562ba413f84ed0ea604e456d8883118a232448489030bb2176c1f68ad900522b9c54c8add0d6605dc34c83d1048e02cc3228931127208f42fa82050e5e157450a88670b8902ce56c8add00b61c22023c15700ae2424481893112720e2c01b85d90bb60fb4441827115b200a41d68ae7000e003405f8add064e016c2448047096602cc56d8ae90c8a283c276815d0002078c20f848d114e18040ac415d95ba12243228ad900b62bdc3e584eb047a0f4441882470e5d056647c850d0a6a15742e241578716176c56c802915ce003454c80bf02ae0e2c01b85d90bb60fb413880010f5210742518ae90052003457383ad15b213b409c8adb11062a6446b85b9017e191456f8add0d1a1cc402d839082af107c246827f0bce055c140815915b9055e573827f0bce0e2c4418ad9075a001c46b877f0b7205742dc8ae704fe179c1c58ad915ba0c9c02d817b15b6055c1c8415d88b2192c2318adb0552055c1c841598b422b9a0abc73115bd04e60ec821482232b6407f8a8d05ed015e01483ad15ce001c00681110002015c56e411180520eb45738007084217642ed83ed110609c454c841f091a076c09c898f032e04c4153405785422bdc33640378bb2176c1f6888304e22b6401483ad15ce001c0068a99017e2b9423082a10842162c1858305006e0e2c0b081db027205744c78197129e04c41ea811115b200043d488d70b7203fc02b82e504ae01ec22c4111883e0a9a01bc19b15ce2b941388029054211842c5830b075a001c2108883001a0dfc48182cb006e0564138876115b62b9423082cb075a225c57480f309da04444c8815682b3100414087a9083e09fc0ac419b95ce2b941388029054211842c5830b075a001c21088830bb617640068a990336057424682110a55066e54c888315ca17642ed83ed04e210043d4841f091a076c09c898f032e04c415341618d1a2b7a0aecae508c20fb413883ad03b604e444f898f15d20df4088415984ae078c0ac415793161a12088cae915ca253c4e083af0ed20d3a079c73115bd0316533802c808f13d42f4402980522b9a016c2eb0716055a014caeb005a00a4079819b090e044456d89cf0e361c7456e8047001a2a6405f85d910f6) (ReplayFast.packedGroup 6 0x38e57580390d02167c7ab8f291d360ffa068c6eb0515026639880a10bea150c01480990b2d028e01f8ae70cc90236247805b02d605b4572804115d20df414f86d30992022c1d08773121a06142fa808d047a051c249403f95d600e456d86450e621a0431e803f0bb221a40e0403f95b61cc450486130c8a067c19e884f0d02028431e85f505e617643a385670a86125c2eb89f8807314a47058ae502c200e41108ae70b0235fc0b783730fba354c2df83970f8634146868a3f07da1c4452083f506ae1c74575868108d20a84242864519e226ec5188ab91c2610042108c7d0082069c4f680071eae144c28a805b100a3a6c6358ad30ada291c21180d102be016c57282a108d201040b7803f053e169405189d10e121322068cae91cb616ec1a580e31cca1b5c52582811cfe39c429e84e90cfa0a4474988cb072a1a44183884301a20eec37d43579c162b940b0803904422b9c2c08d7f02de0dcc3ee8d530b7e0e5c3e18d051a1a28fc1f6871114820fd40af8681000e3d5c2e08aeb100a3a6c2c88c7d18d6198455c8e13080210841ab8ae5054211a4020816f007e16942f880a286af2ba472d85bb00ca1a5467886d70d562b4c7328e7f1d2624443798a4b1ce213a433e88cb0d22210c06884170df5028e572837d0cf6028a046cae500822ba41be8653073e022c073808d059203c41ab422186e62b6c1108ae70c8a2b6c5728a090aaa0194574829f0d021cc451282ff0dea15f412b868115b61cc42fa823d0c8114fe73e83fe84431a0456d873115ca0dcc575853f02ee08841bb823d15ce0194574829f15ee1324504864195ca2b6c0328ae906fa016c15086130e621a1419e82d1162207ac1ea830b0b05117e35f86c111a50ffe5748e5b1cca106a1b9caeb15b2175438e82290e8900e65728aeb0c322bbc57389570e5e00e40b783df06e61a045728aeb02de11a4020805b0542122401f837d053e028c2d282d104e21a0c06284e508be19040af81df13de19340a6823d07aa023c2ee84c90f1a0baa1b9cae906e60d2c333892d04521d941ff40c58bb61774062403995ce2b6c0328ae915ca0a8430987310c8a282434280388e5f2bac56c85d50e3a08a43a245a58e62089c572837d0ee6023c2d2471f92761754256892d01810dce53183728e3b2bac2ea893b0c9627bc32685dd0c450b6656c85d505b10a9622d835884cf2b9456d847504ce0a9222ccd530b7e11622f2ca850bc90ef632583bd0f711c6e57885be8c77264c31d807e854b26f413640a995ca02ec26482a501520b2a102c923040a0362367cad9100a31f427c82308aab1a042aa45938b262ae22aac7450d9d119e23385548bfb24942fe470b8d021d1439146ab9afe28e42b68c6b15a5121e6788c7d052e34f46a38d7f1376121a337c66f12b21aaa317caeb126a246431740cf95b62b9423a819b0b62010436e839b035a033c3ab448d891a15a2197c32f046112ce25984228def19b40ef43158f0e0c52372c30b152917863228a0d0431063e3988167031e1782370c4750ca618fa36ec39b00a609b2369c00f0e711b2e77b88431e1e2ac2364c72d16311b161368ad10db9008e011802101c11abe0c3818f099d19b600c801b01c116be11e883080c7192c57585d50b5e018c43d8ae50cda188a294caef0d1a14a22c4c5891c291aae4a984ee8d3f16fc6a98a311aba29f469e8a2e8d331a3c05f88288d271f6432288290bb217aa0a0c92102811a0e2ea874c8cf70994073467387da1dec3bb465b95b22b5c275865b01cd044e0898ad6801f05b4007424f8e662814127466194623414330466d95ce0e2c3aa88128ccf21ec475466595ca01041be826b0dc62d144ec4581876e1602331c62309ea17722d5caa70b661e7c26944a58bba015a245c6810b5a1ba4251435d8e861d8a12dc25b15d50c462d5835c861b28e4245830d06221294569447f9eae11fa32fc0a10851196e3da89888c93017c3db8492890f14142434647954e1d7a31cc79f0a2d07fe0b8822883f307e40ff82e68c63021c10a434182ae0d02316c6890c9617d22c4c5890ce1186e10782728c331a343d04603821e1732300c4c903d517c605f863c8bd7281c2a189f2832329bc03f41838322060c27e45e99a7a19722cfca710b3d03de07b84d28baf090c26b45c584d613b403845b795d20df404585608b432b0c21a459b9c2612e21ffcae70e8a2b642bf83ff03cd0fe61fc83fd058d164e2528a308b173a14743840f06d20d843724323947234f419144b9880212e22c4cd3d145d160e0ea862483e307c414e435995d209ac27683588ae32574487456195d209ac27683508ab71d1c3a089d68aa302fc414454f86fe18ca29ece710b7639e47498e8f156510d634a881d086914e609880b28a6f13ec27b8af88a6b385471088171c5239942118e7f0de20dbc2dd8e928a47221c575404b95b202f4025451f95b6118c2d8404795ae15c406e80470086244a27ac64b13e513c630e838b0c45014e0e280530c490d7612c85dd0f520d721a0c3ad06810e1612c828f1295037e0208385044a037a02ac0550e4d13a637b860889c7399473389cb1cba246c70542d185a22b920bdc17b15b9134e36f80290db913466bf8a40899f1e4457285c115cd03860708ae6884312cc21044cd95ba15440e2823d0f8e0f4a090c56d1556))) (q (q (ReplayFast.packedGroup 6 0x3d5c3ec8a0702be3c04573848902de016c2df8d531d36162421080230fb205d434081af0e62028432288290bea17c42ec823d005215f42a182e507ee06540cc85dd083e24cc2e380010ef20854045825f0706212c18a8634804733c40318817096603ac541886d0b7606f452186d7071639c405f8e7d1d2624443798d3d0cea399c73c8e8f1196210c78687010636020471b8023159e0c5404780470fcd02060408e090542194c26c40eb99e231ac0af8e21100a16fc6a98d050f8639747328e7f02321bc448886f302c238243728d3d0cea03aa0b0ce5d02be3c04244816f1c4220142df8d531a0a1f0c0b0866d05de07144e5823d07a618240a988cb0a2e210c3738f0d0ca21c0418d86911a7a155a0b0c15f1c420c0c7388f01100a34143e18e791d1e232c4218f0d0e020c6c348867d1a7a19d20adcaeb0fb2281c340814115d213cc541878510da06f42988999148624c449c88c5118e23242ed88a30946150c14785730f3e27f411f899e808f089c023411789f608ec194410195d61c742c840eb8c12232c4218f011e1a1c0418d8e5d06061a44738867c81c72204147859081a735fc55c408d95b61cc430980390c8a2bac3ec815b01d62b6c3228731109e2bac01c87d90c26056c50d814101a6255c066881b0f96266c51680e315d62b6c398808d0072184c0ad80d3019a266c04886450be202cc573806515d2122442780430a52021c02d86b301a20f142f3823904ae0e7c12e811704b6177420f80ad0ba5038e56c893b0baa032c3178211110a200c1ae80e281d717ac34585d91051038e4ab827715f629e44cf40d395b600e4398861302b619140468ae700ca2ba4294809915b2038c12d408d95b61cc430980390c8a2bac3ec815b02821a043b58ad915ce016c0e08489011a255c1ef80cd154e0c443e585dd083e16cc2e980310e5624c43ae84a2811b2b6c39886450d0217d4573848f15b62bac3b58ad900b61cc432286810be200e450d8613033e02cc3ec815b028208f43a087471622034c56d8aeb0ed62b64573805b047a1cc430980390c8a02cc58887470e82123c34085f10fb2056c0a08457006217641d88243015a03ac30285dd0c66246404640eb95b61cc430980390c8a02cc575876b15b22b9c02d823d0d0205040ad87d90a52286c0cf848f109e010c06883b700ca2ba43a087470e1e115422b80310bb2150c1d882430be22c44080816112f21af4366816509ae28dc51e82df0a9203ac0c38499063e26d2075c2f501d505861cf85dd04b20e343a8877d04e6143c2a5849908662362069c49d041e1e2c33c810112f2034c2ee816083832bac39886810d25058657d83eb123218ca056c38b0159045e02d82390be212242b88153100e12c42bc826c822706e41f98153047a2052071c6890961034e549893e81a3016c0bc82ad0edd026621b86b3010e00fa046c6810c261cc43cf8afb14f2152a031cad9100a31f469e8562807f0f043e8825680730234325803f02e22b94020868115d614a401c861d10f6298c13c834b0b9216cc5738ae9088e123c1be82d101462b642da893b0e8a1c2c089855f01a61e1c08b4039811a192c575864d0bba026401c808d0c8a33c442282b507da00fc3e18d0518d60f3451889d30c962bac32685dd02e21a042cf8f570b7e3ca47058ae502c23a6c40280d10b760d2c333828f15ce388445185c1091e1f7402d86d11ce20a046a9845900c6079c6ae89ab18fa0e2c57086690a561b5453e8d7f1c2615a45698e290846138c73e841a81a300fc574866515cd028e36989370afa1c8a04ccad912762132046c68115d6028c57580d1069616ec6358397007e1f0c6828d0d147e0fb401c86810b3e3d5c7948e0b15ca058474d8805011a396c07187ed125a150c7388ae71c42182c4a585c100b6123c10086d11aa6076425e86d51afe164404c8a4118fa33c44d58ad300121a5440b853e81c731ac1cb803f0f8634146868a3f07da03440468e5b15d600e43e28ae7040207646a9805b15ca1704402834b0b761a042cf8f571e52382c0b08e9b1afe164404c8a4118fa33c41fa8ad3001212f4709859b0d561b5c7328e7f1d2624443798a4b1ce213a417140a38b222b62046c08d15ca00fc020868106fa028c0e0861d15ce016c24782d10f0e038a0e0cae515d600e4340803f01460df4068834b10da023402087c515ce016c3c3839b1522077c13282d104f607b417c89f309e2176c2a140e387aa1b72068c68115d603445728ae906fa023401f80410d022bac01c852901462b9c02d848f053e003c3c3839b1522077c16882650c3a07b44f9896112c6107c2ff8a870e1a132449940d18b222b62011c0230ded028e04786530ee617c2046cc6b072e00fc3e18d051a1a28fc1f68aeb00721a042cf8f570a523ca47058ae502c23a6c6bf859115b231f427c88051462274c52083f515ce170402d848f0402354c55c8e130802108404685bb0696028c72d859b0dae026467886ab1cca39fc06887ed125a150c513841a81a32b9401c868115d600fc2c88ad915ce016c2478529011a0d2c0518e0b02c235fc63583970f8634146868a3f07da13e451889d314820fd41008ab91c26100421085bb1cb6166c36b88051aa6170463e809919e21aac7328e7f049e21b454186c91476038c55389a9145228b42bb80d107d1) (ReplayFast.packedGroup 6 0x40c06a849e804b2ba457784ed074a17e42408aeb0e6219143ec8a0f09222b64573805b0d0215444f982b7004a0e2c1048391020a0394030809b013e0acc024827d07f60abc01382c6804b008c5748aef09da0e943fa8aeb0e6219143ec8a0f09222b64573805b0d023884738855113e60adc7048c6b18fa07cc4028f291d3639742e986330bb6176449081a115d22bbc27685f91c42354c63e81f30b7e097c39886810aa231ac50786450fb227cc20b8f0115b220147948e5d1dda085c12c827f0c0e079413484ef01d60fb42f487770d8e1eec25e80251cba2ba422383430c9e3a143748328804b127c197869f137633bc055802483cb38843408c7d03e62b644028ae915de13b43988e5d06a2111c05385bd0c9e092c3f986e9151619bc529839301d6044418f817d0bd9068646981e50b7219bc529831b072203ac08883c706060ba458a40d580da0e642fa4049878e0be4203814704da01241eb4025874a13b432a802501aa24340d086c2865f166c70982771c5223a437c8255069208e43508f21138a24443ce82651d0e39e447c86d88653294c08843219d0e230474385ed11861b9c36d42b795d6008c3988aef0c8a2b641d28a0f056e1f642488ae906fa0d640d7832907de158422385b700b61a042de855105220a0419683211552056c41485f500061764360850d0c9e086c280432195d61f642488ad900b6008c1d2832905220a0434083ef04d613b415d888506410cb634080a0865309ac276830b0586116a15dcad900b6008c31982bb10160a0448087df05210c86340826b15d61f641d28ad909da0aec44085dd043609fc32786d305fa17d428686bf13690aee01186331016240418d83c6856f2ba4276837d04d60d640d782b9056e0aec1b2845b026204140278a950c4a0754310431d8ade08e208cc3a509da1d6c08c431b805a0c5611e85f48623000c2ae83c712010bd656d84c10c1a100c05942f3855a28aa171c2550f3a0dc43c7823885bf3bb414f87cd0d4208e41a482d98936105c15642d18d2a10d43578592857f06ac13942b59d0a3a1c181836906c21102143c5571d220a1a13ac27514210ab622586fa853f112c78742799cfe3a5213bce7d0ddd099673e8e9484bf0f4435b425b87a21ad212acf570d45093e7ab86ac84733d5c3534233871608f42d4400b87520c844228d0d079a28446a389d3148226ac34a8e7d1d2624442258f0d1aba261c7098e291472399473c8e8f11963bd47848f230ade12bc00586b50d8e0fd425e86d511d21bfc24d832d092a3e02008c01108dd088612a881e83db1e6412c41d78a0e0e12089c509022507263168ae28267179c09941c196222b720ddc6810d9106be2e28ae883570c7456d41998a26119a0c7c18f15bd059e2d08ae6825f0d6c1d7410195b6103c2ae8adb07463a1474388b9081e0c0c47783c702ce04042a0812f08ee11ea0cacaef10e211945328aa902b5064651f8d051a19062e32883030dce13320c3ca0f0e6217f2088cf570b7e354c1e886b707da076436386d1097a044434a89ab08b234f46a3402d95b20414027802c82cb35fc2df8d530ce234f40a0416198d60eba0afc6ed09a5056e2478190828331ac19741218c060f5a01ac023082e0e946bf85bf18fa07cc1e88d530d6e27fc3408f2915b2201472e8eed15b633bc3988645052e082468283ed006a041c0848ab503b212fc29b8a411eae0fd425e81d714622ae47098401024231ac569411983be062c31f41019d0a3a1c2f688f70a3903ae13a8a3e808b0d2c4964035808a123c01a81470809035e11980d6819b0efc3e8408d8e5a1ccc076405f8e6220a201cc6810c71008e046803915d6008c0668ad90baa032c440888501d6033456c8aeb0baa017c11e871d045103ae3ec828f03560544075823d045103ae56c893b0c920b6202fcaeb019a0234011815115ce122456c893b0926017c16c40cd804602341008ae6802712241088633017e0e2c00985e70159011e2ea80bf0d71008e01c868101d62b9c046803900b6008c066803900462bac3ec8681008e2a0c3c2886d123606f41a5876d14860e2c2ed85eb0a86192c1de8717071a0a043f381e70ece09ca023ce5d0072008c6358397011a1f0c6828d0d147e0fb40ec8aeb0d02167c7ab8f291c42201457385bf1aa63a6c6bf815914821eec25e804719e20f345188ab90b42038c63e8ad3102e399473f81190de20afc3048d3d0ce903ae0718ad8819b2bac3ec8a070d0205040dd8705019a255c3db8a29145a19344a3828f0b5624c433140e395d6032c4428aeb01c6032a023c73101421a4a011cae700b61a0457581af011a00e40b78489004614b430c80cd154e122c02384cf0fb20f7c0ad841f0422246c63583970f8634146868a3f07da076472e8aeb06fe388440286810b7e354c74d8d7f02b2040432f8a410da231f467884bd15a6002440b85a109c639fc08c86f112221bcc0408e090dca12240b7815f0602077c073808f0176028a040ccf11cba38844e586091196210c37d8f571c42201468287c302be1944738867d0d223bdc7878f2110323c7469e8564808f05bc3088647039200a611e82e480470234573848902de016c01c815b007231ac1cb808d0f8634146868a3f07da07646bf8a411c422014340810118fa198455c8ac302b21eec27c8aeb0b3e)) (q (ReplayFast.packedGroup 6 0xf1c4f982b71c12354c63e81f30b7e097c635880509de03ac1f685e90d8e0dfc10885d90bb639c420b8f011e523a6c72e8eed067e173469e82fd1a8e103c22c812a81df3a140958d7f1481035614b87ad01d5029e57587d9004a0dfc10885d90bb61cc4340855115b22b9c02d8a0f0c8a27cc053810504120b5c4258a951102086c2f780b30086160a053caeb0fb200941bf82110bb2176c57483790702008c3988aef0c8a283c2488ad915ce1a047388d5318fa07cc2df825f0aa227cc15b8e0918d60e9420b8f01100a3ca474d84ed1cba3bb40ad83c7155213dc27d808505d2212c203888102a6051c13683030632001467782fd0efa0a5c09786db07da17a422c85ad0d8e19bc095408582b62b6402d82090722288c02480e504f60fec2ef826c804b008c575873115de19143ec8a0f09222b6457386811ce215444f982b7100a31f474d8ae909da02ac01281f7010a03bc5758085173a191450787d913e62b9c15b8e091aa631f40f985bf04be008c6358ad9100a1cc4340855101562bbc2488ae909da00940fb84ef01d60fb42f486c71c4239c420b8f011e523a6c72e8eed088e34f42de8d4708b235743dd89ab097a03546a988bf1d0e341436a86cf014d035606a80030cda17b40f240d59ce2105c7808f291cba3bb409f8aef074a056c554864501aa2ba209fce850daa23a437c825506e208e43508f21138a24443ce859b1afe2ae2077c35104e209d45748aef093e38246a981f30b7e097c63584ef01d60fb42f486c70c8a1f645078491082e3c047948e5d1dda04fc0778e86827f04ac22c8d3d1a8d04ae07587bb097a1b5447486f904aa0dc411c86a11e422714488879d0cc2166c6bf8ab882331b540d040a791d229f437c859b05c5021656c802315d61cc457786450fb2283c2488ae700b61a0457484ed0aa202ac01281f7074e27cc15b83a502322bac3228a0f0fb227cc57382b71c12354c63e81f30b7e097c0118c6b15b2201439886810aa202ac577849100b62ba4276802503ee13bc07583ed0bd21b1c73883a51e523a6c72e8eed088e34f42de8d4708b235743dd84bd010a31ac50786450fb227cc7948e9b042e143c2e98633083e248430380a6810b0acc1c583ef04120e440848107020a0f542dc80e502b60f1c0a38aa909ee13ec46b82af1a0a06d474286cf0256021436a8a7d144611ec474859b027e2bbc2768f5709c21e8c27d8e710b1e39f47948e930fc1046624f811900b62bac32287d9141e12443988281042e143c2e9841f04fe181c125411982320e2c1048391020a16e40ad8aa901de235a08cc7310d02154450786450ba6140418880ef8c8a283c3ec84ed0e6209b4142850d0aba203c0f081190a8102ae56c8ae9011e040c24f803580da0c5446f402595d600945ce80230e622bbc32287d9141e124456c8ae70d0239c42a889f3056e382474d8ae909da00d4055849f06a209c4134827515b2016c1d2815b078e09b45548285028e101c1748209072216e407288d50a1a04640774275820a036c0218829120a183a077c1ab036902ae57580230e622bbc32287d9141e2b6457386811c4239c46a98c7d03e616fc12f89f3056e382463584171e0220147948e9b1cba3bb42238d3d0b7a0ac40ec86c70156000c00d84510cda17b438380eb097a351c36a845911d203ba055cae901162bac4428b9d00461cc432287d9141e124456c805b0d0215441d284ed02b60f1c55480d5114e0f5c055826d065a051c2ee821b080e09fc0e782e904ae08241c8802701ca06fa077c9ab0df21a5417140d5878e111c39886810b7a0e942768343055e0f7446a81310c9e1afc17f40359aa631f40f985bf04be2b646358023082e3c044028f291cba3bb445f8e871a0a13e413a844d07da17a422c8d5d0d8e1eec25e86d511d21be412a837104721a8479089c512221e742cd8a7d1a7a1b3a012c7310d0215445738ad90c8a2ba4012808f0206035424f4025804a008c575873115de19143ec8a0f09222b64573805b0d0215444f982b71c120e9474d8ae909da03bc1c5820907220414072815b078e012427d827b07f60f5408c81b5010a00d409f847a81df0c6c575873115de19143ec8a0f09222b64573805b0d0215441d28ae909da0a04077838b0412041402440ef95d6283c32287d913e6085c14080230e622bbc2488ad915ce39c415b8e0918d60e947948e9b15d213b42e98633083e248413f8607014e03bc3cb824a8637008c575873115de19143ec8a0f09222b6457386810aa227cc15b8e0918d60e947948e9b15d213b42e986330a020acc24f80ef06222b6402d815b078e09b4554814711a6101c2dc82e907210c4600181050796143406d8043040d0ace2808e711aa631f40f985bf04be2bbc1d284171e022b644028ae909da397477684470b7a34f415881d90d8e0abc74283d709de03ac6a384590f7612f436a88e90df209541b882390d423c844e289110f3a166c6bf8ab8855f0d0c188850c849705f41e38b1504d905f61e5826f1219029e7108d5318fa07cc2df825f0d02105c7808ad9100a1cc472e8eed088e029c2de864f1a7a092c3f986e905622a2c3378a5303b20e4c07586c7063e351c368817d08b212f42f689ab03cb1b5434a81a191d2027e3ce809b8df2244451540258e621a042a88ae715b219145748025011e) (ReplayFast.packedGroup 6 0x2bdc2bf85f480972b6402d82090722042408380e50b1e10ac23d403d95d20df42b04027931206741ed402595d61dac5758ae915de13b43988ad9004a0274572837d04d6009c0478103069e01b4573805b0d0200d63228551062a130a013c02315d22bac012809d0c8a2bbc340843f004e0ccc573803508ee08643f58a630cbd00d657480230cca2b6402d87310d021544572826b06fa1914276803510fe0d941a68b45054604c4164829500f201ec01e845b04da0d3c00284470192193c104877d05da19dc0dc4027887e1a04574809d15ca09ac1be864509da15841ac85b7088e2b9c013821908ee00d422d803d06160b2201acae504d60f0c1da83b302661672013ca630b9224b2012cad90c8a2ba457784ed0e620094198802702a213fc11b8055004e19143988035010a012a01acad915de009c27f8151074a2bac32287d9141e124430a858d082a0f540128887078e013c01a86450e6202fc272403581f6212c0118aeb15d21cc45778ad9004a009c57383a50c8a1f6450784910b1a0f1c027841501c213fc0a8861509de31f40f9880518d603541f6825b07aa109c7388887082e3c047948e9b1cba3bb407d838b07120e1c16d85d30c660a4c71080a719de26ec09789d3006a0dd43dd84bd0daa23a437c825506e208e43508f21138a24443ce86951356382401e880b045a189202acae506fa09ac077808f020602541a780850986015403b40ef81de02fc27240ef95d22b94135837d15de13fc1d28ae7091e05244a1807f105e0ba42994085817e1392025c57915cd00d638d8d3d0a09009e0128ad90c8a3ca474d8ae915de13b439886810aa22b9c01a8ae715d61cc4340855115d22bbc012888715b219142768a0f0fb204dc0138283011e040c104878d0716212c43e80db0086185c10385410c0e107c10b82130a020dac1a782c50bf608ac2a3402795d619143ec8ad915ce016c24780230e621a042a88025110e2bbc1d28ae909da012c1c083790672212c1048391020e04142dc80e502b60f1c21c8aa90a6e0f7408f811d0b0a044c2358027073d012e63e81f315b2201463580d507da076457587d9141e2b9c6a985bf04be008c39886810aa22ba457780251ce2221c1d284171e0219147948e9b09da39747768e21009638243638085003619b40828707041212f41c5887d014e1b5447486f904aa0dc411c86a11e422714488879d0d2a26ac22c8d3d1a8d021663e81f315b2201463580d507da07646a985bf04be2ba4398802315de13b43228aeb074a009444386810aa22b9c50787d9009638243638e211ce2105c7808f291d363974776815b097613441fa89ab097a021419a82691d0a13bc36a88e908fe10d46bf8661157102160118e9b1e523c040128d530b7e31ac63e8ad9100a0354574873115de13b43228aeb074a221c340855115ce283c3ec804b1c120f1c0ad84bb03e60fb40ec84d11cba097c36383f5097a03bc5748aef1ce20e9420b8ad9100a31f42768e5d1dda0cec19b8d3d0b9a3a146a38cef0daa35741e488e914fa0212077ce211ce2105c77685cd069e33bc197866a806b2b94332837d04d633bc4dd80ef011e040c01a40ef95de0e9457483330d022b941be826b023219947058e211cba065c2e086d1097a31f40f98cef052e0fb40ec802315d209ac3408aef1ce20e9420b8f0115b213b4776815b078e10e425d84f709f60f84236847108ee04c4429819f0c42082420783870daa24ac47481d308fe345c34a8a3101dd00d601a834e82332b9456c805b091e0c2c01e882f020a189416482a304120744238814d07120e1c174852681df11644d540a780061cc474285ed066e18341e5826f01b502162cd847e80972b6402d826b010a0c2c01e81050c4a0824116838b009502162478aeb0046056c21c8aa905860ae41f782ba8097202c319402595de0e94574802515ca0df413581af0b6e012c27f82fb03ba2b9c0ad82a3105d012e63e81f3004600945728d3d05622bbc574837d0ac2111c0cb8e0b082e3c047948e9b0e6239747768d5303b21a042df85bd1ce22b9c33285c119de26ec14b8d4708b235741fa84bd1c4226ac34a827711d21be412a837104721a8479089c512221e7413285ed1cf225642468e64804b2bbc1d28ad915d6191457484ed0e62283c3ec849115ce00940a882fb029208dc4f481550b1a033439386990d720f1c3ff804b0f62053c1c48387028500960118c7d03e62b644028c6b01aa0fb42f48aeb0c8a283c3ec89f315ce0adc70484171e023ca474d8e5d1dda354c2df825f1ce23884012802111721b1c6bf8a411a0a1eec4d584f9097a0b4408c402595d61f64012837f0422176c57480230e622bbc3228a0f09222b6457386811c4239c46a98c7d03e616fc12f855113e60adc7048c6b082e3c044028f291d3613b472e8eed014e07dc27780eb07da17a436380850006006c33681050e0e082425e884b0bba07f419086d511d21be412a837104721a8479089c512221e7434a89ab1afe2902042caeb0c8a283c3ec89f315ce0adc7048d5318fa07cc2df825f004631ac56c880515de124457484ed014e07dc27780eb07da17a43638e71082e3c047948e9b1cba3bb40778aeb004a1f64011873115d22bbc2768645074a283c2488ae70d02154456c838106f2056c27b84fb010a212c44080a703ee)))) (q (q (ReplayFast.packedGroup 6 0x12240ea80330d1e0a7440381fb09b608bc06185a6806705ec56c85f109b6201c0fd81f0806309b40478047114210643ed8210803b1cc4340801d047a19142fa401d95ce00cc1c58ad9003a016c34087310aa201a200ec6810e62007411e86450be900765748aef003a0ccc0118ad915ce016c0128489006600c41c58681075a13b439883630bce16142a8844309d609a41ed401d8d021cc400e823d0c8a17d200ec02315b22b9c02d8025091200cc018838b15de0eb457484ed0d022b643988551010a007427540318d022b64573805b004a12240028aef075a2ba4276873102f600c42f88aeb0d021cc41bb823d0046115c222843f10d202b41a68271018900ce029873115de0094573868100aa2b64081805b0912001457484ed15d6191421f803500da00cc2918881083e1aea02acad902062ba4276817902ee05ec1bb839f0be208f446f807502ee008400f801915b2180457b40538d021cc4029823d0c8a17d2029caeb00a6221c012800515ce2bbc5748333066213b456c8aeb15ee2bbc01183ad05ca174c2ec85db154e1a043988645141e1f6421f886911f606ec2fa852b0f9603143d4874708be24644908afb04e2015c2808247049a04e410381ab08b9014e340873100a608f432285f480a700143408ad915ce016c012848915d6014c050807d00aa1154012405585ca016455386810e622bac229843f0aa22c1402a407d804a2bbc0298ad915ce016c2448023075a2ba4276807d004a1154029407d836609b413483d7021e02d407883e300f9020e466807b9dea0a7c3e686a104720b641b84053800a1a0456c8ae700b600945748731096a137c029810507f22ba40bb817b0be2237c0308af70bce0e9a029cae715b2016c0118ae9004a122457783ad09da02140118aef004a020c7048ae715b22ba426f8e710d0212240028c7d03e620141d68e9b09da1cc472e8aeb02de05ec1bb80311afe02846778c6b0e8e17640ac8297025e19cc55c8411097a3884029883b088a141c21f81f7018a09b4138834c80a733bc0978ab91cba059c6828d531c2638a41868e651cf209e44888eed04ee23a402d8aef15d201ec16f828d1dea045c1fe88cd106a0c0c0e68052810b2ba40d9826d04d20f5c0fb810f08860f8a041c3ad15d213b41be846104d60a9203dce5d0b7e07cc6a9825f13fe0fd425e8cef0e622ba4776812f1572166c70982771c5223a41868e651cf209e448882df1dea0404466407983e60fb433089d280ab177401640058c8a0012029c58b00060ad2013c2ab0fc5001656c8aef004a2ba4002809915cd001656c8aef15d213b43988681004e0014047810315ce016c0298ae9004a2bbc198833315ee2bac4438681090a00ca029cae506fa09ac01a806d069d00ce56c805b02062ba4047828315de13b43988aeb0aa200d450787d9041216e4036838b0f1a212c07a834f01b6083c138826b008617ec2a081e104390016012802315d22bbc2768ae705aa2b9456c805b004e0cc41998af70d0212143988551000a0ce419d8269009e0f5413680350412036c3a480f5006606fc0a6839e800b00940118ae915de13b457382d515b22b94013833106660eb409c8a0f0d021cc42a8805b06620ccc57b8485075a13b42fa823d0afa0b942a9839f0bce06ac3d780048097354c6ae85bf15b2201463e8a7d1a7a08c201ec2771cf223a413c809a804f1a0456c802515d22bbc276873115d61544573805b004e023c08180ab007a082401a837f15ca0e2c049865700da283c3ec854f04e2098c35d88810c1e107c021827f01a2095a013cad915ce016c57580230d021cc42a8802515d22bbc27682d515ca283c3ec807906fe08442ed802704e209a431b860f0086014c1bc8381004613b416a8ae515b2016c3408485075a1cc4575801b14de170c0a3841509ee13ec203804b05b6212c2ee8607039e02cc23e8537046a0702029c3d504da020c10480530c4a212c0ea80770bb9009e1bc80230d021cc42a88ad915de0eb4276805500f6118c01385f280f72bac0118aef09da0b5457287d90e62283c1bf85a315b20de402a83b900b61a042a883ad0bea08f40028105041200d442585dd0c0e02cc0ea849d08aa2bdc03084b480f30094573802315d22bbc27682d51c12354c63e81f30b7e097c56c880515ca31ac06a83ed0bd21b1c5078aeb0e621a0402d8e710aa2105c7808e9b1cba3bb403c826304d213bc02783d504da082401a80f51afe20a4682870f00f6000c3988e850bda0d0c306817c80f7198455c8a410822384c2cd84bd04ee1e7447489110df22714790824f06e208e42b783251dea233473c8e65155e19c469e86ce80f30094573802315d22bbc27682d51c12354c63e81f30b7e097c56c880515ca31ac06a83ed0bd21b1c39886811ce2105c78083ad1d36397477688a706a20ee469e8447011604e46a385bd19de11646ae82af07920fd47438a7d097a1b54709859b11d21e7437c8911138a3c841278371047215bc1928ef5119a39e47328aaf1afe19c203bc6070c410016242815b04da264c5548005088a122c30d405580b612141d68a6f069a13dc22288110aa5013e5078ad900b6008c34087310aa212141d68a6f0b86051c20a84f709f6012c1c3804f0116015409886170086036c074842a80ab11ec22288110b1e072c0df404f828e) (q (ReplayFast.packedGroup 6 0x8c57784ed15ce123c017816f08c606640ba803100322a5401d81c50a060c4c18b81a7073e14dc01384df053a132410a851500c21e04039840a80632ba4011800115b62b645778ae70d0200bc23184ed0c7e023c73885c3060633c44228c7d052e0fb4402816f18d604bc4e985bf1d36105c7808e5d1dda35fc0b18a411c421eec25e86d511d21be401980bb017e028c4228c7d052e0fb456c880518d604bc4e98a411c1226ac4dd8e9b082e3c043e18eed1a0a00c411b816f028a0d1c3598aef02ea0e7c04383c50bce085412e826d011e016c17382e5091207e40f781e9096e0a7437e851506be139a018c0091aa610d42c48ad30f3a2abc01840339e02008c20b8aef00022b6c5738ad9005e3a6c7768ae91ce2170c1818e5d08c631ac0b18cf1108a31f414b83ed100a04bc4e98d7f14821eec25e86d511d21be4276863f13761f0c37085791c12012c2cd879d000a00c64888e65138a39e479088cd049e3bd41b88325063900be0008cf1108a31f414b83ed15b2201456d8ae900462b9c635812f13a63a6c794848f15de1f0c72e8eed1afe058c52080310dca071470483f5097a39c40178151019a021c2f24031800233c44228c7d052e0fb456c880515b6008c5738c6b025e274c6bf8a4102c63a6c7948aef0f86397477687bb097a39c401784ff019a1c640ad84c90af100be7108845052e0fb4635812f13a6290420b8f011572059c01e8e65000b04bc55c8d53102e3414569400180020aa4002401d8b9a14e41ee4001800a1a3457580010952003406c4001800a1cc42d78ad900462ba40008ae504d62bac002868d003a0e8c23088830a420f8c209834d07aa0df43988ae705aa191404785f1069e01b446f401d95d20004572826b000a0df43468aeb11061cc4322855108f200c411e802f15ce1ae400e83a510590076247844f0f26105400e83c6805f31f40f98ad9100a2bac002868d18d603541f680310e6211e406c8d7f000205747058e5d03b21d1c3a08173148234145368a6b07ea13e425e844d1572166c0118aeb1e52105c78080011cba2ba47768ae70ad219947328e7104ee39e413c836f0df200bc32287311d0a3a1c07688ef140612844f9824300ee298a017cac5138a3c84350849b06e2173c1928ef51d36233200ec097023100060028aeb00021a34050801d01b100963e082be803b220c2ec8032800300740028ae7004a010c3988ad915d61a341d1848900b6049404885f10d721e4c0a8873d014215642ec8001005e2bda021c7dd15b100060a8800104fa09641aa8607078e201c059402f95d61a3424483a30f26025c20a8031089d00960178005003a2b9c3988ae900920094002801d15d6010c57440498b5e283c0478ad900b6122424e8ad902062a7402d868d15d6220c39886450fb2154401a84730b720e2c3c684a3043e06ac3be402f800a1cc42d78aeb000a00745748ae715b2016c54e802500861a341d1870f093a012401780d1073e00c44bf4049953a1a340ad84c5006225fa021ca9d0d1a05e40bb839f006225fa012c0050e6216bc56c8aeb000a00745738ae900460e8c01388830a42016c244870f099200941c582eb00d2041402483c704f613ac1ea842b088a11ea012cad915d2007457580050d1a0e8c573802700b61c3c26488830e62009432287d90a9e02aa012caeb0fb2388456c8aeb000a007457388830746016c3878e71153a12242a7852b1232009400e8aeb000a220c574852115ce0e8c0138af701160d441388af701162bac346873106ee1d1c0bd81bb1106008c29082d5153a12241d18ad9141e00c4222897f14d227f4027857b0c7609041d5890c804b1274314848b141e06cc012815314a6008c20b8eed1e023a6c6bf8ad9100a31f4575800518d6035468284f9089a2ae472e81f307da076422c8167003a220c574852115ce0b547048e131c5228e47328e7904f224444e28f2102b2104425e827711d21be454e85bf1aa60fc434687310c8a11e401881bb0e8e25fc53489fd14d615ec28d823f0c5619444668ef5064a15bc24d837100a21a4433e89cb00c633bc3ad8712806700341a940318d1a028406c85d905310096575800511062ba42908a9d1a2e114433784ef078e122c1eb80b50362101a00ec00515d61914507820b0a1625dc20f80d8800b2bac3b58aef004600941d68ae909da1cc456c8ae700b600c456c8ae700b600942448aef15d213b4575801d010e08dc002808f012a15e4023822f017a0e2c2e98523110a220432184190fb608442f187a711410016002868080632b941be846104d614bc15082d310fe0f54047834f00da00d4340400580660094577803115ce122456c8ae9003a021c02d82370bc6179c50782c702a60b940d98aeb0e6213b405080050c8a154441480ad03ee21a413683f7018a1294116403395de2ba419880310046009456c8ae7003a021c11b805b09120eb427685e303660e7c2f384c90c620344026804304da09a450782e500b61cc432285410c2e240428c81d3026210bc1c48387060900c60118aeb15d22bbc0128ad915ce00740438237075a13b40bc817702f62bdc1cf8a770bce0004131843d04ba0d34018802502f61cc40b7802315d22bbc56c801d010e2bdc13183ad09da05e40bb8a77087a0f6c09880b3069a2b9c1cf85e704ba0f54392823700b6) (ReplayFast.packedGroup 6 0x202013cae9011e1224231816f00b6127c013835f042a04a438680a504760922016c009154e1a040008adb15d609b43898003007621ac0eb88810f521dc40168b2504e500ae574808f15b6118c0b78ad900b601c424f826300da0d9c1af8215025206a44978389047608ba014cadb02de147c0d6871300521c8a00bc02315d22bbc0008adb0eb6000456c8adb15d2008c573866500122bac00b8aef09da1f6401785d9005602fc02d83d50062221c01b8019011e01243c6838106f20ce417585cd047608d43c0403795d22bbc7388e5d000233c44228c7d052e0fb40ec8ad9100a2b6c0118ae70cca31ac09784591aa616fc12f83751aba1f0c0048aeb002e34143348a7d082212f427687d9005e17640158e9b1e523bb413680e10dca38246bf8d3d1c26166c191836d04ee399433f867d11d209e409d891100f500c656c802315d600040048ae915de13b456d8ae70cca1f6401780170bb200ac1ea8869017e176c02d8681006200cc56d8665003201241bc8381011e1f641c4878d11021774147829b05ee064c08d403195b2008c575800100122ba457784ed15b62b9c33287d9005e005c2ec802b10d2176c02d826d035a1c4c54a822704460894189831715de13f411e823b039200c452c403390d202fc55382eb01fe08f42dc8657102a09c430f80c4806309c40f64017805e000456d8ae900462b9c577801700022b6c573802f15b2016c01840178eb62b640008adb15d2008c3328aeb0fb208441bf8cf1108a31f414b83ed03b2354c2df825f100a31ac097845906ea357474d8f2915de016c0048aa70d021f0c72e8eed1a0a19a453e8411097a005c198887d1ce238841c5816704ee059447488171cca39e413c848f1222196c0c584c9119a05340918ef509960b7a00bcd5315b220140008cf118fa2b6c57480230cca31ac0978d5d0b7e1f0c682866914fa0f5457587d90422248448c8e9b1e522bbc02d80090d023974019864b0c9a177431189391afe1e0c0b28545102e399401b8845052e0fb40ec880518d604bc22c8e5d1aa635742df866914fa38840b3825f06ea104425e837f15d213b43328eed1172023c0d786d7155a049c7048e7111d224440368e79055a08cc46686471a7a3bd456781b7053e005a01bc1ad0e261c8c11e84fc8067000456c8adb15d22bac1bf8aef09da1a042ff8a8715da06b40738071017602f4131870d04ad00ae2d8847704321934283802a8063123c3c3402f80022b6456d8ae900462b9c3328aeb0fb22bbc2768681001205c40b6816b04320e7c23b801b005e02fc434852507aa00c400c808f009200dc1ed827104c60cfc0628a850c3e07ac049823d01721bb428b403195b20f5456d817104da260c54a8227044608940bf8313041211ec1c48780805f39740008cf1108a31f414b83ed03b22b644028adb15d2008c573866518d604bc22c8d530b7e097c1ba8d7f1572104425e800915d6059470a84b90fb205c410c8a01141606ec74d8f290d023bb40ff82110c7a1d1c48c8809011a151455786d71cca23a45568911055a09541b882390d423c8414f8ef5119a39c473c402b95b616c423b89fb09ea1edc0f68b3307cd006e5748269024100260048ae700022b6c3408ae901c61992004caeb00120f0c1d28aef110620b2004c00115b62ba4017868d15ce123c332802b00760714004816f08c61cd40198a9d007605bc0e284630e6a2b6454a8aeb110600c41c5851105ae09442ed83270085002672e802b0cda0004678884518fa0a5c1f68ad9100a31ac09789d315ce35fc5208adb0dca38240118e2113561a5400d801904b61b1c38384bd1d363ca420b8f010f863bb473885bf04ee341410088e90012354c37c8ad3102e272c69e8e650cfe19f40db8279050e2b043654043853210c2019c9d105dd00c656c8105038a016c07e84730b72273c54e811280572b64575802f15d2008c573848f00022b6c02184630d1a220c2e1863b02de19943ec8031071600ac05f88a9009a13240a68129024606a40e1803315d2023c231800703321354263811504920d7c24f40338afe0d1454e87e480572ba40008adb15b22bac017888300462b9c247804308c61a342e1863b0cca1f64018838b0206016c019806901fa0e041bc837f046a08ec0fa80930f9209243c0802b0bee04a4195404395d6000456d8ae900462b9c33287d915b200bc346888319e2211463e829707da201472e8eed18d604bc4e980431afe120c74d816314821eec25e8e21108a0a5c1f6812f13a62904794805b091e105c78087c31ce22a7468282010012354c0b38ad304ee205c4748e650df239e413c8911138a3c84350849b06e2173c1928ef5119a3a1c18188c902be05a2021caeb00022b6c5748ae70cca1f64017888300660e041bc88a90a9e212c2ed85d9126224e414c882d15d600bc011868d15d22b64573805b00022b6c332848f0eb6013c3ec868d02e227cc50081bb0085013e0ef81030af201a407e8235047616e40fa8a9d02e61e04269840914da1e7c1448536809b2ba41318687153a02bc3a5807114ad010e2bd817280672b9c017868d15d6220c56c800115b62ba4011804902b62aa43a580330085012600f86b08087016c2478787063100ce3618b27030a06241228599078e022c1068a848063007c010843a805f2b640008adb15d2))) (q (q (ReplayFast.packedGroup 6 0x9541b882390d423c8414f8ef5119a39e4732856914fa3414367401d8696078c1478681047a007401285d103ae26e435285168037000c56c8aeb000221b4532801b046e054427f8ae7091e03340a4815500fe025c5428702803731f40f9801b19e20a5c1f6825b0002008c575886d082e3c0400187c315b2201479485bb1dda07641a5802915ca38243638ae71c42016c74d81bd14860e2c2ed80bf18d6242c097845907ea26ac015866d020a2b8417584dd1afe384c714800508461b5c47486f904aa0dc411c86a11e4227144888e710f3900ae0148e091c4231f40f9801b19e20a5c1f681d915b220145728c6b025e11644d5825b0d8e0fd40008aeb069621b452185db121602fc0de838b1d362b9c340802314ca105c78080030f863ca42dd8eed02b639c455484fb005613746bf8e13084238a436a800511d2108c04f402b878e2b9c2478ad900b608bc17585b9020e042426986ed02d209b413d8aff05f21734187856a805316fc63e81f3003633c414b83ed03b2354c000802315d621b453284171e02000c56c88051e523bb40cb84751a7a351c22c8ae71c421eec3728e7102b60f1c01484ab1382034c72d8d7f02823a6c25e81670ce21ecc01e401d8bb619342ff401b80022bac4368a6500062b64573848f003603340a4815502a21c4c04b85e48037008c575873115b22b9c02d8003000221b45328681091e191401285f1003a008c575873115b22b9c02d8003000221b45328681091e39c432280250be231f40f98f290b76170423a86e502b60f1c4e08e5b1c423a6c01581bd0716006a015ce0b005212ac25381db02210076572891b141e1f640c38acb037a0e2c4988939045e0bac2dc8105020e04240ad83c7155213ec269879f05ba0a2412186370ad609c400e402988ea0172012c23d0be9006e23a8ad90926060c17581470aea0f3a001caeb15b61914012800312121fac3f6841880072b9c00d800115b62bac001802515b2016c11b838b045e1a6c50185e10b7224e43228aa7087e00ac20f87a9005226d2015c69b1406178449c89310f3e2a9c340864510da1d3c2e5855b07d615dc14588d7134226944444029837615da012cadb15d6000c0008025004f1fb43f5834b11f5009656d8aeb0006000443680c10a5621a4444886910da26cc4db89b911ba23cc44b80c4801303042ec843f0011006e0018ad915ce016c56d86450e622bac000868106962a9c21f85f1008a178434d8a0300120e2c498893907221e7c2dc86db0dbe08842ad83eb0aee0a2c4d389a31111002643680c10a56176c434841f03da1ea444b850080072b9c56d8ad915d600044368a650012250c0a48155050209b41ea800315b2016c322873115d6000443686810be2082401a838b0b72236c0c783e480132b9c000802315d621b453284171e022b6463e81f319de0a5c1f68adb0c8a1cc479485bb1dda354c0ec86810b7e26ec2f88e711c423a6c0048ae51c16065c2e086d100360e2c10481e7020a041c084827b02b60f1c27784f709f628c449584591aba27044d58d3d1cb62b84517869514fa15a434e8e65097e00f200dcae700462bac56c800915ca170471081970da2382c74d8e7100020d2c2df8c7d03e633bc14b83ed03b2354c20b8f01100a3ca42dd8eed001a1fb44858c6b025e11646ae89ab15c21b5447486f904aa0dc411c86a11e422714488879d083a15a453e8d3d0791003657285c11c42065c3688e0b1d3639c40008aeb069616fc63e81f3052e0fb40ec8d530046105c7808ad9100a3ca42dd8eed018231ac2ed812f121611646ae89ab15c21b5447486f904aa0dc411c86a11e422714488879d083a15a453e8d3d079100265758adb0c8a1cc434085f1091e00044368a6515b2016c0de838b04120e44082810b0b7203940ad83c7054e2aa43408adb0c8a1cc4436891b141e1f640c38acb001224e417a88d70502079c20385a302a6051c3624009843e236401282f5036a094c06340018002002457583a5002d0006575800d0baa000456d8ae915ce1994065888511020a3c1148744801b000456d8ad915ce0804006401795de1a34254400d801a1a04574800115b62b9c0718664801b009c0008adb15d62b9c57480230cca118c3ec8ad902ea002400b868111061ca40c0800d064e066400d802911520aac00c804901761324015812909aa04b2013c00915d22bac00b86811106000456d8ae70cca1f640c0896b0f3600342248a6d14d61a04311878307d5005e0008ae715b22b6c0118aef002e118c0ba802700372ba42768adb0042006c281839e804f2bbc011800115b62b9c00b8ae90cca05bc575848908c61f640048aa715b2016c24581990a3e13b434083d5004e176c2ec80bf10d200b400c8049005e2b6c332816f08c61f6400c804906f2023c1c4878d110217740eb827f026203cc23d81a907b6024c497833f027a02e2017c0ff0066024c19883390271009e0008ad915ce005c340802915de008c0008adb15ce005c74d8eed02de147c56c8009154e1a04244818b1cba33c44228c7d052e0fb40ec880515d2199457584630fb231ac09784591aa616fc12f83751376012c20884bd0f860064108837f009235fc2c484b90dae23a40b280bb011e06640ba805b082e028c7048aaf1cca2ab44888027073e04a438680a50afa064c11d8647111a) (ReplayFast.packedGroup 6 0x2fc521800d0d021fac3f689ef125a075c54381a4801b120c3b28a3307de26bc15e8309060e02a42b581290d5100260018aeb000a005c0008ae700460eb431385150a26001c56d846302de01040d382a115b21b9402d84890b622a9c00480b104ce0f540068ad90046000c5758001000a001c56d846302de16c457382a10912002405883d5002e0eb431385150082069c372834b0d021fac3f689ef125a075c13f8131034a21ac11381c7041200941c381eb0ad6005410a400d801a0e2c1f780fd104a16e40338113107203740c682bd02690036231886d0c4614ac43482f10b2a1fec0448271042a09fc062400b95ca1f640f181bd1486107c4a3838b126224e405f88690c3e252c3e5813100160f5410487330e2a00e2005caff0cb202dc1ec400995ce000c150800115d6001456c805b0912001c56d846302de16c4340886d12361f640f181bd14861fbc4a380ad07de080c11e82c10a75001e0328ae6800b0014001800915b6118c0b785b1090a0004575886d14ca2b643f4858d0e32104c5738175012e00fa002cc7d03e60024678829707da096c0118adb0f860004575886d082e3c0456c88050b763bb40ec834b1d3638840028e2115ce3a6c00087e90b7e31f40f9800919e20a5c1f681d91aa6008c0018adb08c605bc2d884171e022bac56c88050b7621b4776819706020d042e086e51ce234f400386d11a8e05046bf84591aba29f43388ac31c2a205c57084b30daa1e7447489110df22714790824f06e208e42b783251dea233473c8e651cce396c525837d01ce02fc521400595ca382452186c70bb631ac4dd890b1afe19840258a411586384c1fa8421000a12cc36b88e90df2003469e8d7f0015003601184171e0200042dd8eed1cce2ab448889c51e42093c1b882390ade0c9477a88cd1ce239e2005c5bf1aa62972004c00300020194573400395d60004001893b0baa03043f587ed095a21ec34b400395d600044368ad90006007c0108ae700b600242bc8095046e025c05f80bd045e290c3b2839d09e22b943f587ed05e2266c2148adb08ea010416582cd04c20b8412b8a8502962774113855880133a6c56c8ae700b626b463e81f3100a2bac79480010b76008c7768d530d0200343e1800b0a9a00745728e0b0cca065c2e08e5b001202fc6bf805f03223884678848707da1b444dd81611a7a15a470981d9097a28bc22c8e65080219c40b38aad149614d4488867f010500260068aeb00022b64573805b001600745728041004611d4007834b0fd21a0400181030042007c00c8009003618743f587ed125a21ec0eb827f0262068c1138223044a009410481eb07120ecc12b82610021006e575800115b20034573805b001600745728003020634f43328e5b0b821f0c00d800115d621b456c800d15ce016c005801d15ca000c69e86651cb601042e087c307120e1c4258e7100de00a411182250859006e07e82eb1ce2019c11d82350052037c1bd8838802304d416740098d021cc4322802704120e2c004400b801a1f0c3408d531d362b9c4d68ad9100a31f457580010b7621b40118eed1e02004405f8d7f1486017c7108ae51c16199467884871a0a170472d8d3d0ad239c46358e6500160e3c73c803106490046000802315d621b400687c306961a0474d8ad915ce016c0018103100a31f479485bb1dda39c4710802b00462bac000800315ce003471087e91ce20d2c3408e9b18fa07cc79485bb1dda065c2e086d1002233c414b8d3d07da351c32e8459003618743ec87ed0dc6382c4858e5b135612f4016401b9aa6008c0018ae70d0200043f48aeb069600340088d3d18fa33c414b8d471aba07cc1f6865d08b2065c71085c10da201047388e9b15b2040c4d688051e5216ec7768c6b137e0f2472d8a7d097a059c36a879d11d2244400d890b0bb619343b2896501ad00ae5728e09037a290c1c585db18d60bac48580d51afe058c03c8661005613745208cf108222b0c70984210daa0014017403182763bd2017c8e909661e5400d402d8d2a1b543ce88e91222006a008cad9001e008c5758001091e21b4532805b02061cc432280350412024c035806707120e1c3c680df0c3a24b413f825704fa0984148830914b2088c0e1810c801b1a045738ad90006040c575800115b61cc4322855104120e2c006802700110036573800115d62b6c3988ad90006040c01186810aa21914104838b037a2b942e081971c1631f40f98cef052e0fb40ec805b006a39c4049834b0fd23a6c010801f100a3ca42dd8eed1c42003436887ed125a242c13f8c6b025e11644d58ae10daa23a400d89110f3a1a5472d837d00221cea015c7310c8a009200dceed1e02105c179400395b22bac000886d00062bbc2068587084a25d4573819512922b94372820515b5000e001801b15ce080456c401d954e0d2c340886d0fb2078c0de8a43051e0e2c4988939017e21a420f821913e21f2c30f8a0b0f6e1e7c07b80388037006c00187c315b2105c573805b00562a9c0008aeb069621b43ec81e3037a290c00e828f071624c449c8869083e08bc10c87cb0c3e16e4505879f0db500ae57286650b82396c7388d3d005331f40f982b103b23a6c0118eed032e388436884bd000216ec36a88e91c1616fc6a9854d15b220147948c6b01d6351c22c8d5d13561a543ce8911055a)) (q (ReplayFast.packedGroup 2 0x16c11b886d12361f64009400995ca0a8402080cf0336040c04a8047012e03e439085950739001e001802315d6001400b83ad15b200044368681000e2b6c0b784630b622b9c244805b00162b64573805b000612240118aeb000200140038adb08c605bc1a58017075a21b402086270542069c28985150012) (ReplayFast.packedGroup 1 0x2b7c56b8add15c6000c0008aeb000a1c7c38e86890b21001656c800300022bac0028017000e08dc573815700ca016c28f8adb08c61c640ba800915b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800008040000080400010000000000000a0044000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800008040000080400010000000000000a0044000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800008040000080400010000000000000a0044000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 86, 90, 101, 103, 156, 174, 183, 206, 215, 235, 250] 0x4000800008040000080400010000000000000a0044000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
