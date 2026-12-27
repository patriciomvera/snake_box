import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023f4788ed)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xd214424845) (leaf 0x132834)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xdd5b324a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13466127c)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xc4d82302)) (leaf 0x13a26c4581b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11de34466)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf25dd3b8)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x14b866)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xba56d2d8)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x111e1c268)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe75c7250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x148e8a288)) (leaf 0x2023f47d8dd)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xd2d9e244)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x129e4c276)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xfc5f125c)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x17def42a6)) (leaf 0x1c628c31823))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 2 7 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 9 7 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb4561234)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10c611266)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12789e)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x10316d) (leaf 0x13be704de)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x121892)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13a8c4)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xf7de825a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x14f8ee)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xbed7623a)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x116e2626c)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xecdd23a2)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10c177) (leaf 0x153ea028e)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd7da8248)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13d8ca)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x102dfe260)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x15226444809) (leaf 0x18c711620)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 1 2 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(bitC h 53 0 1 (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 4 2 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb155b2b4)) (leaf 0x19e2444780f)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x109e0c416)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xdf5b736c)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x137e6827e)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x120890)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x139842)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf4de23c2)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x14d8ea)) (leaf 0x790da1ac35061092))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0xbc571238)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11462126a)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xe9dcc252)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14685c)) (leaf 0x2023f46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd4da2342)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12c6514a0)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xfedf625e)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1857032aa)) (leaf 0xc216428849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 0 3 (by decide))⟩,(up h 71 [72, 103, 7] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 3 4 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [128, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x11b886)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10e615266)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1288a0)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x10116f) (leaf 0x142e7e284)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x122894)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13b846)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12e8ac)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x176ee62a2)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xc1d7c23c)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11a62d26e)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf05d9256)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x157ea8290)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdb5af24a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13165b27a)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x105e04262)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x15626c4788b) (leaf 0x2bd)) (leaf 0x1b23244c889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 5 1 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 69 [71, 77, 85] (by decide)),(start h 6 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x119802)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1921a424809) (leaf 0x108e0a412)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xde5b524c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13f84e)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xc758730c)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11f637270)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf3de03be)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x104a07) (leaf 0x14c8e8)) (leaf 0x7f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xbb56f238)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0x109151) (leaf 0x11361f26a)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x129822)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1458da)) (leaf 0x2023f47a8ed)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd3da0246)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13c848)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x12f82e)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x181efc2a8)) (leaf 0x820fc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 0 0 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(prev h 25 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 13 2 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 19 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 3 2 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [128, 122, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 10 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [27, 28, 31, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xb5d642c6)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x10914b) (leaf 0x10d613266)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe35bf24e)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x142854)) (leaf 0x1fe3f47d8eb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xce595242)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x125643274)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf8dea25a)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x150870)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc0d7a2f2)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x118e2a26c)) (leaf 0x3b03e0700d91ac35064058))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xeedd63aa)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1488e0)) (leaf 0x2023e4788e1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xd9dac248)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13065927a)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x1318b2)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x2b5)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 1 5 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(bitC h 36 0 4 (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 14 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 8 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 4 6 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 29 7 (by decide))⟩,(low h 108 [107, 106, 112, 100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb355f2bc)) (leaf 0x1a22444788d)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x10ae0e41a)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xe05b9370)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13a66d280)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xcad8e240)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12263d272)) (leaf 0x10d1df))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12d8aa)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14e8ec)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbdd742e6)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0xba15429815) (leaf 0x11562326a)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12a824)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x150e9a28c)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd65a5246)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12d6534a4)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1308b0)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x188f0a612)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 0 7 (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 7 5 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 32 5 (by decide))⟩,(bitC h 46 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xb85692d0)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10fe18268)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xe65c5250)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x145e84286)) (leaf 0x1fe3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xd1d9c244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128e4a276)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfb5ef25c)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x3043085109211421842083) (leaf 0x17a6ed2a4)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a812) (leaf 0xc3d8023c)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x11c63126e)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf15db256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x14a864)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xdc5b124a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x10a169) (leaf 0x13365f27c)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x106e06262)) (leaf 0x1d636c668cb)) (.fork (leaf 0x13a24446885) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 2 3 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 34 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 21 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 26, 42, 74] (by decide)),(inc h 5 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023f47c8f5)) (leaf 0x19a2b446885)) (.fork (.fork (leaf 0xd214424809) (leaf 0x108609264)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x12681c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x134e6227c)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xc6585308)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11ee36270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xf35df258)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x102a03) (leaf 0x161ebc296)) (leaf 0xf3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x11c888)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x1358ba)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe7dc8250)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x149e8c288)) (leaf 0x1fa3ec7687d)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x123816)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x12a64d276)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0xfcdf225c)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1548f8)) (leaf 0x7e0ec1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 25 2 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 37 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 6 3 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 50 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb4d622c2)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x10ce12266)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe25bd24e)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x10a16d) (leaf 0x13ee764ea)) (leaf 0x2023e47b879)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xcd593242)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x124e42274)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xf85e925a)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x1706d929e)) (leaf 0x6a0940a805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xbfd7823a)) (leaf 0x3605c0a013225844018)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x117e2826c)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xeddd4254)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x1546a128e)) (leaf 0x2023f4788e1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0xd8daa248)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12fe5827a)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x103e00260)) (leaf 0x1b232462849)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x18ff182b0)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 1 3 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 14 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(prev h 40 6 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 8 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 4 4 (by decide))⟩,(low h 76 [75, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb255d2b8)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xdfdb836e)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x140850)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc9d8c240)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12163b272)) (leaf 0x1fe37c4f85f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xf5de4258)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x1696cb29a)) (leaf 0x790ea1cc390610a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xbcd722e2)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0xb215429815) (leaf 0x114e2226a)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xeadce252)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x14fe9828c)) (leaf 0x1fa3b46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xd5da4246)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12ce524a2)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xffdf825e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x1887092ac)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 0 5 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 7 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(inc h 52 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0xb7d68236)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1348b8)) (leaf 0x1e234464891))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xe5dc4250)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1438d6)) (leaf 0x1fa3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xd0d9a244)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x128649276)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x152874)) (leaf 0x3a06c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xc2d7e23c)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11b62f26e)) (leaf 0x1f636c6989b))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf0dda256)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x15aeae55a)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdbdb024a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x104169) (leaf 0x13e84c)) (leaf 0x1e23bc738af))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x106605262)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x63e)) (leaf 0x1da3345688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(inc h 2 2 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(finish h)⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xb0559232)) (leaf 0x3182b04e09011a2284200c)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10960b414)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xdedb636a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x136e6627e)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xc8589310)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x11fe38270)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf45e13c0)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x165ec4298)) (leaf 0x670ae13c24045086))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xbbd70238)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x113e2026a)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe8dca252)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14ce9228a)) (leaf 0x2023f47a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd45a1340)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12be50278)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x1821041c821) (leaf 0xfddf425e)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x1558fa)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 0 1 (by decide))⟩,(low h 70 [69, 72, 66, 78, 86, 6] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 51 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 3 3 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 6 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 10 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xb6d662ca)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10de14266)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe45c124e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x141e7c284)) (leaf 0x1fe3f47d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xcf597242)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x126645274)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xf95eb3d4)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x173ee02a0)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x11e80c)) (leaf 0x2e05009912c25044018)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1378be)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12b8a6)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1576a7290)) (leaf 0x4c018)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x12589a)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x130e5a27a)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x105603262)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x2b9)) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 1 7 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 14 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(start h 4 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11a884)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1338b6)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xe0dba372)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x13b66f280)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xcbd90240)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12363f272)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x16ced229c)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x11d88a)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13683c)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xec5d1254)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x105177) (leaf 0x1478de)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x124818)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xda19431825) (leaf 0x12de544a6)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x101dfc260)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x19226448889) (leaf 0x1578fe)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(inc h 39 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 7 7 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 32 7 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 17 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(prev h 35 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 68 [72, 76, 100] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xb956b2d4)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xc214427849) (leaf 0x110e1a268)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe6dc6250)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x144858)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xd259d244)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12964b276)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xfbdf025c)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x153876)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0xc458123c)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11d633270)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x15e6b5294)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdcdb224a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x133e6027c)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0xd214424847) (leaf 0x107607262)) (leaf 0x1b63346584b)) (.fork (leaf 0x19a2744888d) (leaf 0x2023c4708d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 2 5 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(inc h 9 6 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(inc h 5 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023fc788ef)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x1921a424845) (leaf 0x1328b4)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xdd5b3364)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x1346614c0)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xc5d84306)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11e635270)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x12c828)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x14b8e6)) (leaf 0x73))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x11c808)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xc214424811) (leaf 0x13583a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe75c738c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14968b288)) (leaf 0x1fa3ec7a87d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xd2d9e33a)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xc216428821) (leaf 0x129e4c496)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0xfc5f13e0)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x17e6f52a6)) (leaf 0x15a2ac1682b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 37 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 6 2 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 50 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xb45612c0)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x10c611420)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe1dbc24e)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x10716d) (leaf 0x13e6754e8)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xccd92242)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x124641274)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf7de83ce)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x16fed829e)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xbf57723a)) (leaf 0x3605c0a013225044018)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11762726c)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xed5d3254)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xf21dc2c839) (leaf 0x153ea053e)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd85a9248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12f65727a)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x1035ff260)) (leaf 0x1b2324638c5)) (.fork (.fork (leaf 0x19226444809) (leaf 0x158880)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 1 2 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 26 3 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 14 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 8 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 33 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 20 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 4 3 (by decide))⟩,(low h 76 [74, 80, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 60 [59, 44, 28] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 11 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 36 3 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xb1d5c2b6)) (leaf 0x19e23c4580f)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xdfdb824c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13866927e)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xc958b240)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x120e3a272)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf55e3258)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x168eca29a)) (leaf 0x3906a0cc19021022))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xbc5712e0)) (leaf 0x1ae2644b817)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x114621440)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xea5cd252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1468dc)) (leaf 0x1fa3d46e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd55a3344)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12ce52278)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xff5f725e)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15226444887) (leaf 0x15687c)) (leaf 0xf21a42c849))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 71 [69, 103, 7] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 7 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 7 2 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 52 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 3 4 (by decide))⟩,(up h 75 [76, 107, 11] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xb7567236)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10e615428)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0xe55c3250)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x143856)) (leaf 0x1fa3ec758bb)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd0599244)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13b8c6)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xfa5ed25c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1776e72a2)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xc257d23c)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x11ae2e26e)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf05d93b0)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x157ea854e)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdb5af35c)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x13165b4b4)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x105e04406)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x19626c4788b) (leaf 0x2bf)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 2 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 15 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 9 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 21 2 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 5 2 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 18 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(prev h 36 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 69 [71, 77, 101] (by decide)),(start h 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119882)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10960b264)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xdedb624c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13f8ce)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xc7d8830e)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11f63746c)) (leaf 0x1fa3746685d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xf45e1258)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10817b) (leaf 0x1656c3298)) (leaf 0x2702e03c04005006))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbb56f2dc)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x11361f43c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1298a2)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14c69128a)) (leaf 0x2023f47a8dd)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd45a1246)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x13c8c8)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x12f8ae)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x15587a)) (leaf 0xa213424845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 0 1 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 13 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 19 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(inc h 51 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 3 2 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0xb65652c8)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xda14426845) (leaf 0x10d613424)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xe3dc024e)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x1428d4)) (leaf 0x1fe3f47d8db)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xced96242)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x125e44274)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf8dea3d2)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1736df2a0)) (leaf 0xda1341680d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc157b2f4)) (leaf 0x3605009912c25044018)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13783e)) (leaf 0x1141d9))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x12b826)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x156ea6290)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x12581a)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1306594b0)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x104e02262)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x2b7)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(prev h 1 6 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 14 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 8 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 4 7 (by decide))⟩,(low h 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 30 0 (by decide))⟩,(bitC h 43 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11a804)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x133836)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xe0dba24c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x13ae6e280)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xcb58f240)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x122e3e272)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf6de625a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x16c6d129c)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x11d80a)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xea15429815) (leaf 0x115623444)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x14785e)) (leaf 0x2023fc7e8f1)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xd65a5348)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12de54278)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x1015fb260)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x15226448889) (leaf 0x15787e)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 39 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 7 6 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 35 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 23 2 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xb8d6a2d2)) (leaf 0x13a2644a815)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x110619268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe65c5388)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x146685286)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xd1d9c336)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x128e4a492)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xfb5ef3dc)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x113183) (leaf 0x17aeee2a4)) (leaf 0x16e25c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xc3d802fe)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1388c0)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf15db3b4)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14a8e4)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xdc5b1360)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13365f4bc)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0xd212423845) (leaf 0x106e0640a)) (leaf 0x1b63346588b)) (.fork (leaf 0x15a2744888d) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 2 4 (by decide))⟩,(up h 74 [76, 78, 10] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 34 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(bitC h 0 1 3 (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(prev h 5 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 52] (by decide)),(prev h 24 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023fc7e8fb)) (leaf 0x15a2344280d)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x108e0a264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x12689c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x134e624c2)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xc6d8630a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11ee3646a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf3de0258)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x10317b) (leaf 0x1626bd296)) (leaf 0x7c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xbad6e238)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x112e1e26a)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xe7dc838e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x10a175) (leaf 0x14585a)) (leaf 0x1fa3ec6e87d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x123896)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x12a64d498)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xfcdf23e2)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x1816fb2a8)) (leaf 0xf21d41c835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 37 7 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 6 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(inc h 50 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 3 1 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 28 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb55632c4)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x10ce12422)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe2dbe24e)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13f6774ec)) (leaf 0x2023e46c879)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xcdd94242)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x124e42482)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xf85e93d0)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x1706d95b0)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc057923a)) (leaf 0x3605c09912c25044018)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11862926c)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee5d5254)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1546a1540)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xd95ab248)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12fe584ae)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x131832)) (leaf 0x1b234464849)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x2b3)) (leaf 0xf21d434865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 1 4 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 14 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 40 7 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 8 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 33 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 4 5 (by decide))⟩,(low h 76 [75, 74, 68, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 36 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 100 [104, 108, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(start h 1 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb2d5e2ba)) (leaf 0x1422444788d)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xe05b924c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1408d0)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xca58d240)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x121e3c272)) (leaf 0x3bc3f8700df1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12d82a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x14e86c)) (leaf 0x2a04c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbd5732e4)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x114e22442)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xeb5cf252)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x15069928c)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd5da4346)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12d653278)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1005f925e)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x15226444885) (leaf 0x188f0a2ac)) (leaf 0xc21742884d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 0 6 (by decide))⟩,(up h 72 [71, 70, 80] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 7 4 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0xb8569236)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10f617268)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0xe5dc4386)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x145683286)) (leaf 0x1fa3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xd159b244)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x128649490)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xfadee3da)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x11621441803) (leaf 0x1528f4)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xc357f2fc)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11be3026e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf0dda3b2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x15b6af55c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xdbdb035e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x105169) (leaf 0x13e8cc)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x106605408)) (leaf 0x19e3346584b)) (.fork (leaf 0x19a2744688b) (leaf 0x1422744c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 27 2 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(prev h 15 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 34 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 21 3 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(prev h 5 4 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(bitC h 51 0 2 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 24 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xb0d5a2b2)) (leaf 0x11318d)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x109e0c264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xdf5b724c)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13766727e)) (leaf 0x1fa3d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x120810)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11fe3846e)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xf4de2258)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x14d86a)) (leaf 0x3905a0ac15021012))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xbbd702de)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x113e2043e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xe95cb252)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14d69328a)) (leaf 0x2023f47687d)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd4da2246)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12c651278)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xfe5f525e)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x184f022aa)) (leaf 0x19231c24847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 5 1 3 (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 38 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [128, 118, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 22 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11b806)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14426)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x128820)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x14267d284)) (leaf 0x1fe3f47d87b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x122814)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x126e46274)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x151872)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11e88c)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x119e2c26e)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xefdd8256)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1576a754c)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdadae24a)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x130e5a4b2)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x105603404)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x2bb)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 18 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 36 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(start h 5 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb3d60234)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10be10266)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12781e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x10216d) (leaf 0x13be70280)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x121812)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13a844)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf75e73cc)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x14f86e)) (leaf 0x3a05406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xbe57523a)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11662526c)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xecdd2254)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x106a0b) (leaf 0x15369f28e)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xd75a7248)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13d84a)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x1025fd260)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x18c7112ae)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 1 1 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 26 2 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 39 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 4 1 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 11 2 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xb9d6c2d6)) (leaf 0x13225442815)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11161b268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe6dc638a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1448d8)) (leaf 0x2023f47d8f5)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xd259d338)) (leaf 0x340380600a113c27048020)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12964b494)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xfbdf03de)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1538f6)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0xc4581300)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11de34270)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xf1ddc3b6)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x15eeb6294)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xdcdb2362)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x133e604be)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x10760740c)) (leaf 0x1d63346588b)) (.fork (leaf 0x15a27446885) (leaf 0x2023f4708dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 2 6 (by decide))⟩,(up h 74 [76, 66, 10] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 9 6 (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(prev h 5 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 37 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24c446e8d8311ce235446b88c7117222c422a876c9b0735ec6c38d791afa2ffc6c08d77128a23744a3892b1b16245c47e8d8310ea221c6c48897114e22ea6c5c931125e24143df89069b1335e46be8bff1aee24c449788fd11fe23ac47688e511a6360c43a8887112e229c45b88af11620284246876e9b0723b44758931125e21b443780a3091e1dba6c3cd7b1b0e24b26bdc91f1a9e24826c3cd871b02361448d891d120a241c6bd88b911ae2ff447e8d7f91d61ef44764bfd91ba239a6bdc907120a22bc3dc88b09b0b36046c288be9b0336046bb88a89b0336045ff88989b0335f46c088889b0f35e46c34d7d9af235f443b4d799af2352c4314d799af235246ba884d109e210c42288351042206c3ce881c9b0f361c6be8d811b0a35dc5ff890311ba239c48088ed11d621dc4448899115222fc46b88b9117622bc45888a7112e221c43a886d10de029424a876e9b0b36146bb88aa9b0b36145ff889a9b0b36046c2888a9b0335f46c0887a9afb35f46a588649afb35e46be88529af335246bc88369a9320bc6a488309b0f361c46e88e89b0f361c6c08d851aee2ffc6a58d7911b2236c46288c71af6219443d888b113622ac45e88bf116222a444c888910ee218c5fe8837109a211422b876c97fb20bc5fe88309af735f46bc885110a6211441b8c991061361e6c38d7717fe36146c08d4b1afa35e46ba88c1118622bc455889b111621e443d886d10ca214442988431072006c40d88209b03352c6c088669a97216c6a5885c9b0f35dc6c388ac9aef227c6aa88a09b0f2ffc6c3889c97ff223c6a688909b0f36146c3888c9b0b36146c0887d10fe21b4433885b17fe21726c3cd871b0a22026c3cd871aee21aa6c3cd871af621626c3cd871afe21026c3cd871b0620b26c3cbf317e220626c2cd771b0221a26bbcd7b1aee215a6bdcd7f1af620fa6bfcd831afe20aa6c1cbf117de205a6c0cd771afa21526bbcd7b1aee20f26bdcd7f1af620a26bfcbef17da20526becd771af220ea6bbcd7b1aee209a6bdcbed17d6204a6bccd771aea20926bbcbeb17d220426bacbe917ce203a6b8cd71176535ce5d88d718f062eba6b2cd65153935be6b28a9a9adb359454c4d6b9aca2a5a6b4cd651529359e5498d658ef62a426b1c0090fca002a6b0c0090fc6002a6afc0090fc2002a6aec0050fbe001a6adc0050fba001a6acc0050fb6001a6abc0090f82002a6aac0050f6e001a6a9c0010f66000a6a8c0010f62000a6a7c0010f5e000a6a6c0010f5a000a6a5c0010f52000a6a4c0010f4e000a6a3c7850efa1e526a2c7830ef61e4a6a1c77d0f0a1e426a0c77b0f061e3a69fc6c7001534f6362800a9a771b0c0054d398d82002a69bc6bf001534d635e800a9a671ae40054d318d6e002a697c6b5001534b6359800a9a571abc0054d298d5a002a693c00b0d560022692c00b0d520022691c00b0d4e0022690c00b0d4a002268fc00b0d46002268ec675000d346e33980069a3319c40034d178cde001a68ac66d000d344e32b80069a2319540034d0f8ca6001a686c651000d342e32780069a1319340034d078c92001a682c647000d340e32280069a03001c321800499ff001c320800499fb001c31f800499f7001c31e800499f3001c31d800499ef001c31c800499eb18940014cf38c46000a678c621000533be30f800299db18740014ceb8c36000a674c6190005339e30b800299cb14dc0014ce38a6a000a670c5330005337e267800a99bb13340054cdb8996002a66cc4c90015335e263800a99ab13140054cd38962000a668c4af0005333e2568002999b10ac0034ccb8852001a664c427000d331e2128006998b108c0034cc38842001a660c41f000d32fe20e8006997b10640014cbb882e000a65cc415000532de0018413000132d60018411000132ce1f9800299630fc40014caf87de000a656c3ed000532ae1f5800299530fa40014ca787ce000a652c3e50005328e1e7800299430f340014c9f8796000a64ec3c90005326e1e3800299330f140014c978616002264ac3090011324e183800899230c140044c8f86060022646c3010011322e17f800899130bf40044c8785f60022642c2ed0011320e175800899030ba40044c7f85ce002263ec2e5001131ee171800898f30b7c0044c7785ba002263ac2db001131ce16c800898e30b5c0044c6f85aa0022636c00905a6002a635c00905a2002a634c28d0009319e145800498cb0a240024c63850e0012630c2850009317e141800498bb0a040024c5b84fe001262cc27d0009315e134800498ab099c0024c5384ca0012628c2630009313e1308004989b097c0024c4b84b60012624c2590009311e12b8004988b09540024c43800a094c0034c41800a09440034c3f800a093c0034c3d800a09340034c3b800a092c0034c398476000261bc239000130d60958000986704a40004c3181aa0022617c0d3001130b606880089857033c0044c29819a0022613c0cb0011309606480089847031c0044c21816e000260fc0b5000130760338004983701940024c1980c6001260bc0610009305602f8004982701740024c1180b60012607c0590009303602b8004981701540004c0980a60002603c05100013016000804f0005300e01e8000980300ec0004bff807200025fec02f00012fee016800097f300ac0004bf78052) (q (ReplayFast.packedGroup 6 0x3d1e09387ab02493d1603b825c9e8725ac27d896c9e8313dc3c64f098ee23c240924f3f830a1e1a79ec7810c261fec3084f3b852a0a746a04f398f1a13dc1e9850c9e6f0efc3b54f3584ee1e1a6fdc20d0f3637ea799cd4b1b193cc658d8aab1bea2af457e8ad315d13c5e3b780411e2d3cbe13b82c49e5b0f5c1df4f2b953e17345504f2995622acc0f681f70f153c9e6088d409e4b3c84149829b1e0a3504791c26b058d3c8616482c504e23c1278acf151e213c7e03580751e093c76223844f1a853c6e1bf8d409e3336240258f109e2f01bc7524f158f021fb430a4f138a4203fc3bb4f118c261e02787cea51e1b01bc3b54ef188ca1db277acef51de13c2e3c082310f4608d2784c7710f42048a783c07700da3c1615382ab1a813c0e2be87749e0305943b94e8989c23a2277fc3df0a093bf604680931a813bee3bb81991836067277cc7730272059277bc5f50bfe1e3277ac1b50b4e1dda779c1b103721de4778c5a90ee93bbe32c865d1a853bb614882a705993bae04d8e531a813ba611987cd04613b5676a87210ee93b9e3ba814902f13b963678d469dc708b43c04ee181de351276fc4ab0edd3b763b683df0cca118a76dc72f07021e2276cc22f0f013b5e769879b1b593b5670e83570f0d3b4e3b58c0f1832007a768c0b10edd3b3e236876c9d9b303c60c8daf0ed93b2e6248c5f1d93303c6a04ec78eea3afc2a281490eed3b161558e029d830aac1638ec11d8718c43c04ec184820b1a75fc1770ee93af61b587e706d13aee1b487869d731dd46088c0d02ed3ade26c85289d6b14e429f8eb383361dda758c0dd01c21dac757c3d70a093ab63c0823f1d5707641164ea98f1206a41a68e029d4f1dbc25487eb094d3a96054876e9d471dd429c85b10af93a86105877e9d3f1dbc25487f309553a7637886e91a8d3a6e0ba87749d3311c423e878c9d2f06940ea4e1f89e2387a74ac3f507f61e32749c77108123a4637385289d1f06940e94e8d8dee1bbc6a34e8b8362069472f85390eed3a2622185589c031dd4700857c9d0f110c270855e9d0b05cc3ba4e8389ea142a740c0210ed539de73b8b369ceb39d45c24e7f9cee2ce273ece77167539ee73a8b869cf3120c2534e779666356c59a4e75970235845c14e5d9cba350c29e855e9c77146471d4e678eea06a47334e73854e0a4c1654e7183521dd40d481a503621ddc737c5390af539167228b4a9cdb39145a64e6b9c8a2d3a734cb5b05662d72733c34d02e539960ae87729cc71dbc72e8d4308f21292730cd5f05c1397e2ce87769cbb10cc2228d429cb705ec3ba4e598ee214a42978d351c75395e3b9833902b93956108877e9ca7121404f87769ca31dc4294852f1a6a1b946a34e4f841e1dfa6d9c7770eea15246d94e4d89f603b43ba4e4b81fa0c440904e498cf21a046a14e478ee6060409c8db09c8b2d1c6ae8b489c870d04720c7130ee5382e28f8e0a9c7f0bc41704c8f8756323c1d74e3d8cfa1a146a14e3b8a26351a71cc7730a72157271bcd91087a10dc71ac0a91c6701043b54e318a721572715cd5f0dae38aa717cc831a8938b6200860e9c57172c3584e29818212ec3b74e2785961f5c1634cbf997e350a712cd0f1a85388e3ba865f0cb638866a1853d088e15ea700ce011c3f13e46a34e1d8e3a1c5c3ba83590f11386e1ef85049c330a8c14f876f08121e0270bc4eb09ae351a70ac4dd09a2351a709c0f501fa3512708c7770e6a122c2ce4e0f80961e02706c3b10f11382e29080f91a8e35846a24e0984e609b46a04e0782c61dca702c43d08c5380e1d787889c031dd4278853b0af937fe3b984e1087a15626fec0bf0ef137ee109877e9bf32f945fa4d8f9b1e2c4a6fbcd8f162137d66c78b0e9be7363c5864bfd97fa275a6f8cbfd13a937be5fe89d29bdb2ff44e84deb97fa273a6f4cbfd1399361e6c389689b07360c4aa4de79b06254a6f2cd8312a1378e6c1894e9bc3360c4a64d7b9af624aa6efcd7b125137766bd89269bb735ec4924dd99af6248a6c2cd851231375e6c289169b03360447d4dd59b0223e26becd7d11a1374e6be88ce9b27364c45a4dd19b2622ca6bbcd771149373e6bb88a297ff2ffc44a4dcd97fe224a6bccd79110936366c688729b9736344384d4b9a9621826e4cd4b10bd35266a488349b8f35244194d759aea208a6e2cd751041370e5f3880c9b831df42e74dbf8efa0ee26dec783070536ee3c1835a9b731e0c1a24db78ef6089a6dac77b03cd36ce3c1814c9b63059c3b94daf87ae0f846d6c0270ed536ae29c8da7069a1dd26d4c77706ee03d40a5819c9b4f14e42a28da582f21dd26d1c77309b215626d0c773035206943ba87770a72156a6cfc0bf0eda1dbc1ef843708c536760d181789b37074c3bc4c4d858a31341644d998f020a4410c82349b2f13cc27e8d469b2b1dfc0ec823f0415363e5848d5316152ff64e48d51139536166c088ff1b0a2ff26c0cd7d1b02363a6c2cd811b0a235a6becd931afa22da6c0cd7d1b0222ea6c9c8af116236466c8876f08761db26c8c0730ed610fc3b64d8f91a623744724d7d9afa35dc4534d7d9afa2ffc44b4d7d9af235f44434d799b1a35e443a4d8d90da21bc6c4cd890ede100c205876b00921dc26c4c045009a1dac20387709b0f360c6c389569b0725246ab894a9b0f361c6c28d81128a) (ReplayFast.packedGroup 6 0x429e1d58788a14b16843bb50a38a5a1dc2850c52b0ee1427e2cb8776a13b16643bb509b8b361dda84cc1210ee1425e1b38786a12b1d643c4509389521dba848c0230ed5423e00f876aa11b15dc3ba508b8b3e1dda844c57f0ee9421e2be8774a10b15e43ba50838aba1dca840c55b0ee541fe252876e9b7738746dd507d9aba19da83dc6110f0141e66b186c8a0ef355421650759ac21aea839c5ed0efd353e6a780b8a0e30eb43c4506f832e1dda836c3b30f1141ae30a8780a0d317c43bf50679abe1ac2832c1610ee5418e0938770a0c3047c3b8505f83aa1de282ec36f0f0d416e1b68786a0b3073c3bc505783a61de282ac52f0ee1414e253876ea0a3128c3b7504f87861daa826c0ab0edd412e231876ca09311ac3b650478ab21dca822c0ad0edd410e1188780a083356412e503f846a1e0281ec2330f0140ee234876ca07300943b55037803a1daa6a6cd4d083540d62f5877ea06717bc3bf50318bd21dfa697cd3b1a5d382e0818e0aa05f04fc2a48774a05b037408f4fbd8ee23ef408f80fd01ea40ae6398d4499c7338c379878ca053183c3c050279ab2192a812c1a303521ddc39687889f6b1e1c1a68fd49a5f34bc7da4ed59c3e142a70ece1d1da93ee62518edf1a0634547dc4da38ee610dc6d150239aa204b26a4cd49109540866a48848a03f27644ed501d93b2277280dc9d913bd406651a8a38a02f28d451d5015946a28da809ca5d14c1404652e8a62a01f297452f4f8d9f1a29c2806cf8d14e5402e7c68a6e9f173e2c5964f899f122d527c3cf8716f940265c48b8a9f0b3e145c94f639ec62ee27accf591781390e7218bcea00f27644f0500593b2278a801ca351479400651a8a3e9fff28d45204ffd94ba29927fdca5d14cd3fe652e8a689fef3e3453a4ff59f1a29da7f9cf8b165d3fc67c58b309fdf3e245ab4fed9f122d627f5cf8716fd3fa65c48b8c9fcf3e145ca4fe593b227927f1cf8d14f13f867218bd09b07360c4b34fdf9ec62eea7eecf591785361e6c389809fb7147428a8d469c3b0d3c70e87869fb30c9c1958d449faf1dcc05680ab1b221e7c2af84e10ed53f561b587869fa7141c66a85049fa3199c3b64c2f8ec230ba787c76f1b1210147874fcf8ee6364421a8f9d02b93efe6c88fbe9f9b13847574fcb8cfe3c727e4c3db07a61e327e3c76d0a0e15bc2364fc59b12010425387f709493f0e70f8d4709aa14227e0cd890096128a7dfc55301ce05726cecd9d0ee93ef609187709f770d441b84fb99996350a7dbc17f034607527daccdb1a8d30be3b28c2e9f671c3c2ac4fad8906397a7d7cfa10ed530be3c38c2f0eda06143b9827b03061dd47d7876f086e1d347d64faf8ee60e4c05f82c5047e1e0436d8faf0e9a3eb27d8c53b0abd3ebe6c884371c6e3a943b88d891d6d3eb63b9855b0eb614e43c48fab86ee1dda7b7c7730a7a3dba661ccc31cbd3ea66628cc71cbd3e9e3ba8547088e15ea6ebc77109b60ffc6c24fa58a72157a7d1c4790906350a617c78704f60e341b382f105de0dac1c883930e9a1d943ad87510e9e1d9c3c48375073a0dcc1bb839b069a0d2c0e98d450eee0b343ba80bf018a091411f820504021dbc3b687050f0230bc20484a31b2211847ca8504985f1e043b78d570ee230bc69c8fa31f4a375c3b58e2b89ce38aa7d2c43709c614e42b04c2f8ee23c4478a8d890ed603640908c2f00453e8e3b78e1f1a8e141c37986f507a60f6c2308e9909513e863c080471d593e7e27184d31d39395e0a08e569f3b03743b54cbd8eda1dbc25484a3194e333c65e878d07a611b465085069caf035c7804dd78ee603746eb8e5700ee35027cdc3c10ed53e666c483ff08123ab43b54f97835616dc3ba4f9589be13647324f93842a086c3c54c5d98ba31a40574f918ee638e4285870f1c3d3e3e1ba83ae9deb1dac00e87970045375e06e806d1cad361629487709b8b1db423384651b2238a43fb8ea49bfb1d9c6fe4d758ee2144c2964d8b88723c726a5c0971a81363670f857c9af723744714d879b0e360e6c18d7b1afa364c6bb8bff1af236346a58d491092211442183e10ed935ee6bd8d8111ba238a6bdcd7b1286377c4a08d8b122535266a48d751b86202c4048dc510361e6440e4d7b9af636146ea88ed11d6375c48287bd120d3e367c687771dea1de453681a714d53e367c6878914da16d45354ef594da3bd45354f8d94da3bcc5354f8b965235645954f899f121dbc5a982a516a13e265a9868d16a13e1e5bc8d5f16f53e165c78d631721390e5e58bcd1c863e0e39b87769c872f3476d8bca9ec72ed47b187871c862eda7b1cbb50e122eda7accbbd177e3d6476aced50f113d667ac8f630f0d3e0609c8162993b05040af4cad995a32743c64f7f8ede02ac05487b5058a0b246268c4518ca35027bec0230f3e00827bdca9f0b822a827bccab1156617742eb878c9eef004c006878a9eeb13642824f7381ba04827b8c779018a07427b7c4310ab53db62bd87749ed713642944f6983a21de27b3cd5d1a853d9629f81490ee93d8e5de834f177d3d8624784911e213d7e2af87729ebb2f745ef4f5b9d161dd27accbbd1c3a2efa7abc19d0eed3d5660d8d409ea7119c3b64f5183e61e2a7a7c4a1093e3c4271ac55b0aba36443f78e349d8709047614f4d862a35127a5c13d1a813d264628451118d))) (q (q (ReplayFast.packedGroup 6 0x318c6a05117988a350288acae10bfa2b7a887cac3157e431488751138c4e3c42888c06900e24402887cad715a62bb4574910da03a406c58e8b1b2192373c5b68dd09c1f1dbc761862b1c1e3dfa885cd890a4e4262884c52720c1441e70e8fd4a20b01a40388d40a2070d547ea51019e0a382416550ff8ea21d348134cf18f021c148359029195633c487ec3fd0f1943ee2738eaea1f32b3457350f7959a2b8a80acaa51569359e5528aba9fc73f8c6b3500ba016359a80bca07202d39b67369014a1eb281c80a4e759cea27b280fd01f13d943ce73a89f2a01340244ce4d79930e2672866d00913453e164c389a29bc3257c4b84de592be25da6eccdd91bc93d667ac8de09b9b37646f05005a00a37347c6cf8d1fc73f8c722ce451cdb39b4735ce6b1ceb39d473dce7b20133fa48044e359c6a1dba7f4cfe91f0a3d8e7b18f599af63d627dbcfb70ef135266a490cca04340846bc4dd3a042374a6bed0211af943c681090cca00b40848024dcda04237327c6d0211f193f8e8108fe29c8b40847224e6da04239b2735d0211cd539d68108e749cf7408473d5009a04240227f4d0211fd13e168108f849ec740847b14f59a0423d62799d0211e6535ee8108d7aa19f408486750ef8dfe1742876c6ff081d43ae37f83baa1d307041b050e785720922872c2b90451438e15c807ea1c30ae401b50df866607a286ec3330645436e1af835ca1b30d7c17b50d787120e1a86ac38900f9434e1c48320a1a31cf434c4d81870a0cc26becd7d1b0143366be88f4a19f35f48674dd39ba64332799cf3311e135e66bc88f0a19f3ccc47b50cd9af223da6bdcd791af53f867f08bd8a1973f845eb4d71974e35c25ffcba51ae13fae7f58b9c9ba337445ce4ff19fe22ffa6c9cd9317fd43267f88b64a18f364c5b24d8f95e6363a6f4caf31bd143165788de8a1872b1c56d50c1958a2b6a7fccac715b935966b28aae9fcb3f945574fff9ffe3fe273bce771ff140367ff900ca17f39dc8064f8393fe285a7efc9fd142d377e4fe8a1897fb26b45fe4f89935a3e226c3cd87132937566ea8dde9b0336047ef4dc39baa3f7a799cf3311c135e66bc88e09b932f6c5ef4dc79036371a6e5c81d1b8d3f7640d8fdc9aef20747ee4f879f0e2e6a7f9cff31aed2ffe7f98b669b9f3fcc5b04f8b9f162d7a6bbcf8b16c535e66bc88ca9afb35e46be4f339af23cca7f0cbc91fc1390e5e38e429ae32eb46b84d73975635ca7f5cb731fd537465b88fea9fe32c847f84d93963e3fc26c7cb071b1d37a65828d8e9bef2c0c6fb501d960237da6facaff1be9406e57e8df49be72bec6f9500795f237ca802d005156d37366e68aa6a00b37345514d65951e35927f2ca8d1ac935be5458d6ea01f2a246b74d6d950e35b26b4ca851ad935ae5418d6a9f1b3e346b44d6794fe35a26e6cdcd1acd3e366e68a809ff3296c7fc500d94b23fe27fdca571ff53fde52a8ffa9ffb294c7fe4ff594a23ff2808ca4f2021404e52690109fc73f8c809500b9492404a6e6cdcd20153f8e6e68a4a9fff28cc7ff4e7794623ffa800ca2f200139fe5169000a00728ac8014e7d9452400a80bca27202d406651290169c8b391480c5015944240626e6cdcd202939165118dcd9b9a2812736ca091b9b37344f54e6b9b9a27ba5fec9c517f93e264e38bfc9be3270c6f84fef938237c26f7c9bf1bdd3fb64de8dee9bdb26ec6f64deb937237b273ace751bd5407e4da8dea9b9b373480f4e75936e37366e6899a9cf7267c6e6cdcd130940264c48dcd9b9a25ba7f4c9731b9b37344ae4f859b9a25826f3c93f1bcd3f9e49e8de69bcb24ec6f24de3927237927b1cf631bc5378649a8de29b9b37346f04f639b9a24da6efc9151bbd3f7e4898dde9bbb24446ee4ddb921e37727accf591bb537664858dda9b9b37346ec4f59921a37366e688ee9af737344794d7d9afa35ea6e9cdd31af5373646f8dcd11913cce6e688cc9a9335247995021a0423cca6fccbe31bf1371e4048dc69fbb202c6e34d719ae23f726b9cd731eb135c66b88fde9ae735cc7b14feb9fd63f9a7c3cf871f093fae7f58fe89f0f3e1c8044feb9fd639ea7c3cf871ce93fae5bb8fea9f0f2dd47c34ff19fe23fb27f9cff31fdd3e2e7c58f889fe33fc47354ff39fe639b27c5cf8b1c893fc67f88b449fe73fcc5a14f8b9f162d027f8cff11cf93fce7f98e7e9f173e2c73b4ff1964e3fc27f9cb251fe53e2e5918f8a9acf29f46b34ff99ff23f8a7fdcffb1fe93ff67fe8ff6a02340448065013a0263e32805d00b148e403a80aca1f20292ff65fe8fe49be337c48024def9bde401a6f6cded203537ae6f5901ca03f407c4d98de89bc324cc6f04dd9921237626bccd791b2537366e68dd09af335e46bb4dcd9b9a373a6bccd7917fd37366e688831b96211c6e44dc79b8e370c40f4edb9db63e0a85ec2791fa21dfa85dcbe117c637e271ace350ee53f5e7eb876e9ed73dac3b84e5d9cba1dca6cfc0c51b3d40b681687709e8b35647a24f0f88123c3a7e7c4371f9d42e61ef876c9d133a243b94e879d0e1dca85bce970ef138fe6af8e3e9c97392c3b84e319c621dca85acd9100f542ce6c4840ca163364403c4f7d9efa1daa656cce11959317662e876e9dd33ba43c04ebd9d7a1e1a857ce8f0ef1323e6478788a15b357414750ab833e1dda854c1990eed) (ReplayFast.packedGroup 6 0x35ee8d78d7aa19f46bc86750cda35e48348664de5a41a37927acd1af1eb13f9e6be8fe6a1e346bc8784d93a422364a7f8d2111fe13fae9078fea9bc348346f04dd1a41e37427c3d20f1f0d431e90890c69b9f48446e74f8ba4223e2a804d1af241a4022736d20d235e39b27f1d1af241a3f8a73ad1af241a39d2921d20d12c5490690689649b07360c4bf523f9b0625f28fdd1fb0ee548f66168d44a47718cc8c6523980661412786cf0d09b21dca8c6c6370c5646341624cc5998a34546a152378ee614e474352358dba1b7c83052338e120d043c3523180261e2a917cd9100de424c25c876ca3df1dfc2df91eea45b3bcc75190891cbe344c7d1522b886e4202914c76f1f46424a913c23f1d8640c2912c75b0f11435e86b81baa447145c287878ca44340bc72f521f8bf617cc3c6521d86ea0e62717cc931c5d486e3729066a4331db421a83d72095485e0f085c10efd4856570860115bd38163b683d71c0947c68f885390ee5484e2dd90269bab401c6f990f7a36a43da6bfc17f1df140be0a2902f0eed361e6c189831b0d35f68d78d7d120e24146bf8dd4a36b2bd48da8af6a4232cf485e8b3ea41f2e6436f8b969b07360c906c959234e256a8d7c76d108a0f844214dd5a1e237528acd159235e1dfa905c3df209548261eb84db0a0946fe8ab91bf0eed481e3e9905aa40b3e6c3bf4e0f8c66383a901c8c5226a231a786c4db1e1a3e52900ca9f03c22a827becf7d03c2409a8ffca45032a290a7eecfdd076e371a8fecd79203d47ee0378e64a3ef012c1eb8f9d07be1dfc1eb91f6a19f237486751f998263afa8fbc76b00de47d61f083d723e71dac0ec9036a253035c8944ed99db21f2c8214f9b847e0a841624cdf99be3e6a666c8ed091223aa664ccc9199a397a8f8d02f0a7236c27cbc7771c76422a779cef31f2d47be1ec9030a3db076c3bf51eb87fe13a46c251cf8ed636448e751e981b636c28f3c771008e40b28f2c1151cc9478e3b783ff08864142682cd051a1a3e8a8f0cc9320e1477e29c8e00a21b0bbc886512781ae449a8eec2ef06923aea8edce8b0f11464614c9190a36f1a248db8780a3b303f47ab51d783be38fa8eac10f136145a67519168a3a72acc3e78ab0a3a32a7c0f28aa0a39f037473251cd8ef2472e0d49056a393068c82b51c789a63d7a8e2c8ed090a23aa8afd0131342457c80c51c393e2282a8e0c96d1b2e25aa8afd15f141546fe4cc8e0b132d46f61788ea09c97426472580f51a8946de11f91b6a3772d6c5ae82b7056a35028dcce65234e14128dbd18f0d060b128dacae10faa2b7a8d9c2f11a8946c63b5804720c146be54f85c7154146b65708adf0442085c3c551ab956607c455851a9a04a468c70f877498bf1dc48c18d851d263b4462f8f0ea34f451c26f8770a34b3a943de80b298bf317c7aa51a38e661ca48b551a1834a1e228cfd025035645ba8cec4e309a6351a8cdc1e1206d4666315918ca32f3624828519595c2087c56f518b9416462a8c9cd571fb146262439188a3230a446a0518f8d1a1a2c3b7918d85421e026cbcd971ac644ca8c5d019202635aa8c4ceeb08f6461e6ad8d42a30b322c81e51839b1204646c251818a1634bc851517f9dd63aca8bec13d1b6145ee70f8719210d3e5e7cb8788a2e714048b951799c3e45928bbcae1043a2b7a712cc511d7d331e6638d0d1a85432655f8ad315de407458e90c91ba22db46e78b1b20362ba45758ae115be2b3c10e8ab91a822acc0fc8ab09a2f345c712517596b62d7415482ad1a8145ce27f8d46a2e304fc09c909ca2df04fc09c8e5e99233244821516d97423f645cf516b8f1245a60d28776a2cf121c23d8d42a2cb142c3f48506a2c71ddc0a080f51ead458636586d51c3d45562379154a2bf37ac4f8515d97fe432a8adc47308fe1e328acca9f03b62a828abc99901fe265a8aac4770f19454e0ec8047206d45467799056a29f1dcc29d84d321053d0627a8f40a29b13d427b8e989dcf369c77387769c6f38dc21b876ea2971dd478e8d430a8e42228a4c5210a3e351a8a3c4e501c21dca6fdcdfb0efd45163b783ff228710d4828514193323f6c4cb513f886e10f4719876ea27b279c7b289e8a09f2b8456f904f0bee1e3289dcba11d1a2e7a89cc2af047a0b327a8c1eb1ea144de81d9135810602046a051339c9a3b82898c781008e3aaa88fd0a31aea447a897c8ed012a23aa827cae10c062b7a66bcab303ea2ac2755ceab0f01336666c8cd7211538966628e24a1af435c6de4c7f98fe39527cdc76b1f361fb4827512d9c3e141a895c7710da614648504c29985238ba884cd89221144a609d8db0a24f04ec780510d86a63aea879cc0d1a8139ae3668d469f072d6c88d8b5c9b87362402580411b853a462028e909b873cdc2df87809cb736440379046a2371a4c88d4c5798ae396a7b1cba10df22e7a6a4cfe91a92376c6f189631ec637944c58f851bd6370c7f3896512f226446c18d8712fe264c5fe89a91fde3e0c73589a51fda27ec4fb90f31426283c505900d2002400c80b8fe51fee3fd480990c1201e35a46b58aad15562aa45608abd15722b5c5698acf1bd22bbc575910ca24b350470482ad0595448e16587d1059144863158780a1af435c0de511f8a32351a88ec1dd1a81446e3488d4298033004007878aa2331ddc705908a98c7)) (q (ReplayFast.packedGroup 6 0x2fde07c8d449b5b1dac6d68bf72461304e6098eb29a7b34f485253058d0a3e8a981c7751b4a44cc28553019b5a1e6c84752919eae3acc71783b518a731946299290a5ff4b2426c8db097fb36240258bfd20a141ce839877ea5fb110490952fb810e02ec6a752f98286350297bc59121414bd63b884db1d214bce20490509db31e246e48f6322b932363c08c8d192e3b62978c2770efe0f7c3b650db874e30846dd81bb21b606fa87ec3f721f94bbe3b68ef11e3a10e481350958f12200c84a52ed98a2318a975c67f24514ba62288774a5cf11342258e94a5cb38f482852e19b124b82971c14302d138b671687ab0f0138b636d862b0d123f048288e2d1c654b8634680a720a14b7e70c82a320a131a67ab8c6921554b7656591d315914b6e3bb8d250e663e5a96cc62920694b5e71485b9258b3bcc82b4ce38a2e488c6718e018c521c127d6c7770e6a3eb2923c7330e5a491c7005233a466155438392c4a2071e1c1369102a5ab1de40c29058a58b1e1c96281850ece1de2962c7671c521e1c3bc9057258a1dfc13b876d1faa3874282845b1ce21d6c3c452c5a58a1412969c2c718a23cea968c169235301dc8d44e299c521db2967c7811dee1c0c3758f1107ee1e32966c17f23954b2e6339042a4834af43c451f5a3ea1dfa921c3190f0135c63b6865b089e40ea7c3cf871ae1360e6c18992a47f48fc4c94dd99bb2490a6becd7d24813f9e7f39240a59313bc3b580e709da1dca714c4bd1c521de2725ce4b0ee1379e6f38772a23f447c3b84fb99f721dba963cfa50ee54a9e9538788a55b4ab43b74e8f9d1e1de2915d22b0ee544a68948772a58b0f7c3b65127a24e1dca72bce570ee54b0e1eb876ca3d747ac3b851dda3ba1e1a748ce910ee149862719260a4bb1cc492e4d7f9afe1dca885d147221544268a39108a56f1dac21a92b6a5830de41cc52bf9eca3d5a95ec777034a0ddc7ab52bb8ace143295bc3d7256d4ae63188704a56f1dac2008f36a56b200c3824c23984632046a24e6b8dae39aa959cdcb002a35da952cacf15a24a9456552b18db618ac7165033a066342c81851dfa3be1dd2957c7071c823f52905c76d086e3bbc90552a783664a9a930c6e30b7a4982956c443255710048284f7ba3a23dec3c04e41a4663902954ce1d20d949663b683df24b1464e8c98e8c997f279c81789e89a27344c65f9088a54f0d3470652a59592474c80a52a395c2483a950c2af0f15495e92b8f3b058a0b241538e089a9f0ac46a7529f8eea3c748425073a0e61fec81a51f9983647e2661ce1f0a0d33066608cc2a41b48345ff529d9bee48ec58d929ba03637d48da8ae49c2f1ccc70b52999b0a1f0c29852979e3a423288dc2ad0552446c94acd551a814a4e3bb872d211538966298e249c5b1e042df8e2ca523304c6a04cd59a5233546a34d13a10e344c8444c998eda10e481d8c9920954a3e3ae8788a51b38740b89084a517305481c4ff1a18a2bb480e8b1d15d2406c58d8ff115ca401c58c8ff31fd64a265b78e691f154a1e19f82730532078c7a2528591da23ac8e28eeb0eed47f68099011148a43d493c91fca50723b472988eaa5032dac7c38ba29e632bb480c901d1ffa48ec6b48f30a4ff1dac6e580171aed378e6f19242a4fb07943b5527ba32a46b40748d44a4f3266428d8996a4772c747f88dcf247549de21c8d42a4eb0ea416352739a663852938c6650ed949be14882a7059149b67d18776a2b304ec6d251d1a3a245643b551a980da350291dcb6d1ba145ce4b6917312d5385e3b98e171a8d44f64f389e9227a15143bb4e0f9332265c7e8c51b020e1dda70bce170a82420a626cf0b208640fc6c48f370b8e1daa778c76d1de21fdc7a9518da4ca1d843c381850eda1d9c76183df0c6618ac8cc8781017e463482b8c4d1fa209cc7798e0f086e412c249923b09b21384271854d0ee21dac025806f0a0e02cc77e91a91cbd48ee70d876ca4cb49943b08786a4cb02fc9328fd1247549ae5b68d7116d63e1a933c7811e8237141fb8f3ca4d314247bfc5671ebd371627a84f71dee387a932c6a1017e1db43b987671d860f7c93284d909c2138c3b8876b008246648c68dc51efe141c6268e372096124c93492670ee949a63b98e1f0ade159c84087111e3a35743988e09220a397c04680b2a4cf060c8e6875b0f11499670d876ca4c71c4478e52618e1e419a92fcab30bb22ac292ec67b0bf241f292dc7750a724222675cceb212949663b684370972412a890c31922413d9e2248f669c1f1dbc761862b23321e047078f7f0ee2362402186dd0ed6136c6c24dc380821dac2708dc2a4af09b415582c6a4ab113c3ba52538f0e09b41a58ebaa4a31d5c292908aa49f3c1c166524d88f2120c77751a79b22469c2a98e649ecf114c7b39134a4971a7416252499b2210dc7035247869a1e227a6c30f1e9949162a98db097fb10d43b74de78eea04ec6d88c231b4933168288cc51dbd352671e90529c5f309c71751af8c6e18cc162510f854e0b2a908cec30c5a0b128fdc77301ba47ea907d20f2422443a864d211241e4322906d20d242246bc9078d489fe748447f95005a41a46bc8024f8da41a46bc7c64e45a41a46bc7224e7ba35e483473d4fe9a41a46bc7f44d7d9afa379a6c3cd8717f93e266c38f88a04346bc8104dd3a35e374a799d1af1e65) (ReplayFast.packedGroup 6 0x40647fe8d6915562b0c7fc87891cd2197432c8b69238a3e8c810907f1b9a37846bc901f21ea40446b58aa9195732ac38286eb264e1e347778ca520ed32ae83a86290c56179c3c68af7159232ac951509d8eee3e8c83f909d1a5e32a438286291e814c8e99181a524d93e7e99481850ee61db499087711afa49641ef8d6d086e3b3c7148ef1217a4994025849310020a84165870f1c821414270854b1f3e1dac3c485070e0a1cfc88782ab1a5e441484e80b320823bf2991c70f0eea3bcc9918e1f23461d6c8ed4d7d830a1dbc93287730eda4c849948d6d1afa20046834d7d9c361db2683c7710ede012c3b683df017e13842a8876b1ea63e7c85e86610f120a846835329a0ea060c0c28773140235b43a5913d13061dd47a1923f0eda4c844d88d871fbe1dc446e8f491ba60f7c6fc8a1b1ef61e0457a862b0e0e1c3c36d8bc526521dbc48380bf1bb624bc6be8de312f225d44c7898b1356269c7f78fed13f227d45098a0f1cfe39f47ff8ffb1aca386c7e98507228e152c2a8913b1c3e3d4c6e1866116d23c4c78c81cb17523e7c3828a7b0e9a1e247ae8d2f1a72403c5e98e6921962664570906b155a2ffc4d085e50bc637ac5648ab313e2430c5608a0b218a2b5c7984f198ece3da2789c1850ee61db4990877103863bcc8d190631e26422c0d292249d0f3bcc3ad87891d1606948c3c08f1c22461c79d53298eda35b40c28773086e1d2c0c1870f0eea1db41ef87810c563b3c25a84b30f021b6c283870509ea13dc9678e1e9f3f3e7c3824d6d8e9606146b6876f24ca4ca40c187750eda112c227877326421dc4387871122c2387c78e8dfd1d0e1e042fc8f151e3241ac79e85c11fae32ec3b3875b0eca1e2425f84c3098243b486890b3196e329c92e82b30d2d3f5e3b5876d07be1dbc9328dfd0ee61c3c70f87111e3a35748b093210ee215bc2b38fd70eb649a482585510a0949a63b5876f0ade159c27884f90ee6116493491472462441479d8ed31da148c63c4834b05561c149188e8d034a429a7ebcd5d0ede1db41ef87731c6e3f5c752904b1c22025403880690cc2449492e4e879ada1dbc0c287730eda4c843b8804b03061dd43888f1d1aba0f7c743845524d213843b582a10eb61d9475291110f113a1e6b6876f030a1dcc3b693210ee2012c1ef8e1b1f9a15443b5875b0eca412c3c482a1217a341e75282cb00e201a47824d6da0ea060c3ba93290ade159c27884f909ea1db4226844b030a1dcc89e8a0113063d0c91f93211362361c7ef877111ba3d246e983df1bf2286c7bd843724b235b40e481cb1c362ea44978a7b09c633547f3913b12f2263c4d58fef13f2284c73f8fff1fca341c3888f1d1d0e32d425a86351a9a3b7482590fd178a42f43c08af722c24c3c398874d0eb61c148ab8bd30f123d7469c89a521962b847f68bff13ea283c73e8ffb201e2ab483c8d05090e126c52288eb120a3fd48108ddb1b9a37646b48de11bca2aac6bc898b1586407c4d08ff921ea37ac80589f1141640648098d6b15522afc6b38ad915aa4a947f85079a12641f415082b305953a1e3b681830eea06143b9844b089a4ca427a84f909e235b40e48e1b09c6496468387111e3a33540e1843722c21cc474387810eb64c9c382862924ca456c3c6907f0c0e32a483c53278f123a343758d3922b641f415990a706c6389a743c7310c561c143ad8d2f1d1a1bac96787891d0e456c83f925d05420acc85383630595341e683867f1e3935b60c2876d2652060c3ba8d6d096e1dcc2b78567261e3dc40d2875b0f1135b60c2877303061dd43b68447241619fc387818503061dd450d93291ada387c3b9876d088e482c21b90930e621d9c3ad91db264d3a1e2fc932521f935b63b683df0ee610dc825856726421dc468287771ada03fc74392690ed6451c78490631b1238b26b6c76d07be1dcc21b904b1a0a2914500913d264226c43b8877722ae260c7a1893111ba3d246e984472416121c47590211bba378c4ba898b134237ac4f88a0b2032404c68e856f0ae6197468b9095034a2d7468d84f12276387c27a844d0896386c3b390751ef644f491f89311fce25e44c789ab1fde27e45098d871fbe39fc7ff8ff71aca26947f689f5141e39f47fa8d6f155a35b45558ac31ff22b843b684371dba2f1492c8b691bf229ec9938d6b120a2aa46e68abf1bc22b646bc8aed203e363c87a900b1ace2b549528ae915ca37dc6fa8b1b2476414488486df264a41e487e8f9f0f023d7418c8bd317524572994c76d07be141a993c0bf1ed14c963759078a4b31db43309258a2d71cd4395916aa64714242a59088a643136470d531f888e3bba98ccd91263149f62e3927ca5e71dbc34492f2a0eb2c5c7618b14a22f3ae488b51a1a3423da2674cce920e94c762858cdd1ebd419e3859066a637076481e504183c64102939c50524e6141a98cc4371cc94c5e1868d44a593036c6a252438802490c3b852978eea1c6c67e8cf7252d46168c28ee2a28f451c9648770a60b1dbc82893051d3d4c5631591af053e1e02989c3e30ed94c4655c901b15aa2ba2987c7111f5a3c72986d18f0d3a3b0c16251c9a3921de28b4c1a922d1457e3bb8a4324f2457a985c3390ec21e1a7adc1a91eb54c261bb8eb2a60f116c283523189a6138c7358d471a6f1c1469dcd3b1a6e422a909ce3d2425)))) (q (q (ReplayFast.packedGroup 6 0x260c7348d6d0306061499388dd0efe2b2c3ba8a010eee290c7a18d1724fe0214047808b1dae23b48a3920d21461dc47c8c5191f21483683a8f7b17ee29ec3bc812f02622ea4794811501b2038c08489b122da265c9064d178f120a7468b8f3a9afb23b48978d7ca13b2ea45ff504d86920bbc82e4f2b866a0bc40ef831501c6398276bc76b18323b5a988c76726214c9e3c4808d264d345e7828d16a6231de405f9056a41f2b0c7fc923a9fb331b46358fd90e0948ee83a8ac3157e2b64576901d1b1e48ec9078b1b25ba4c42772c6d91dc9315e62b8da49fbb23143dd88c69ef33e247f38d831ef62fdc89e89a91fde27e450990f11bb6378c4bd898f134a3fb44fa8a0f20023fdc8078aad12ea262c4d08deb13e2282c8018ff51ad22aac8e98fdf201a3594861876b204237346f08d79203e405c8098d6b15522afc5698aef1b1e4a745678ab91ace3de48058fdd1c894746567929da0ea4a72925cec3231e492a6ead0f91ba945068ab91410ee14a76575929c9b0f1dbc204907e9e470aac79152039e92480c3ba4e598ee239643fa90a29b1b36343ba4d4b9af640846e388ed11d64a1460c8d4b0edd32fe71d85db24453e266c18f89197e1ddc6c39279136132fe6c18f891b0e455c4d74d839fce260c6c1513da27a32fc3b94f7b9ef61dfc8e88f2b0f013e264d48f889a6b3c1489152019ece3a127f3cfe717ef24c4714892ea23b00cc766911d206d335e83a8acb15862b5c3bf8773227a2804862920f15522bb46b5901d202648ec80c8b1b1416406c4f88ae91bd62b4c4d08abd1332265c66b8bf6a38741d43b9913d140226846f789f5141e39f47fa8d691556483c5548d6b202635e480c8ded23853cae79592010ed5396e3b985392455454e8a9876a9f5741d45618ad71bd21dcc89e8a01241e2bb4554901d1ad648ec8098b1b2032406c5058ae913e22b4c6f58abd13422acc4cc89971a62452271ccf9f07220e4c3b0875b0f0e1e2471c8faaa0c30f5c71ad2bb1ea538e60c187750eda1dcc29c8e392456420471a914709b244fc0e490609f3f1db47cf8dff0ed53e7e4008f9f231e3b6c3ab4f9f8eda3e7c91f876f008202fc72d8ea49f3f3e7c3b087871db61dcc270876b03061dd43bf8d35039220043ad87650eae1e248c7904d04ee46da69ac77309c21dac26c91471a6a20043ab4d35a31e1ffc3ad87891a6a1dbc05f904c9a6b1dfc13b918f0eda1dcc8db843724561a1c33f86891c52030c05e85391e3a1e047d087771d9e011c0ec8317047e00cc8318e5501f603c47a88e129a5f387c6978d350e093e7e6b687610f0d48fe3b98437208d4c8e7148ece9f631dcc2698fb09e9f02fc1518e36a613372c00c8d769afb122c3bb5187887a1dac2208437086236440208e37230e3b42930c34b20b949964d791571341474e5618ad715b22b248e98abca653283c73e52679c3a4172909ceef2426350a940cdcf1f162db49404d6d9ada06140c1877524ce1db47b7877326421dc41ef932924ca1dba994c76d0cfe1a1c7778f1d1de149963ad87890eca463c3b68dff0ed63dbc3b98dfd209a128433f920aa4cf06146b6876d1bfe1dac0c18775229e3dbc3b993210ee20f7c933876f008249946fe93290eca413415082a30f021d5c9308d7d1dde4bf478e8d431ea6356c6c88f3b1da202343bb85390e66387c6a38723253d41363b78041209a1dca993c0931e0a350468bc34b1c054136752904d1c6a303c03885392202024c3bb52658eb61e22994d1610a0d499e0c28d6d0eda060c3ba83df2456499c77885670a0d499e0c187750eda0f7c0c28773086e35b49159267208e138c8a7932924ca345c76784b3264e1e0498484f91b8a39ac7a753098eda0f7c2834d178eda0f7c91585670a0d499e3b684b51d9e159c28353298eda06146b681830eea3dbc7778773086e411c27183df26521e0436d92671a2e1d5a933c7311c3e141a68bc7810c561db43ba8f6f1dde19743b98437208e138c8a783df1a2e12cc28384f91b8a39ac7b0907d0e0a33d49334d178ee61db491585390eee14fc21b8ecf212615942b68d17090e42546d09308a6531db40c28d6d03061dd43b9922b086e0f7c9938ecf0ace141a91ac5690ac64252993c76d1c5206143b993210ee235b46ff876b008e060c3ba8f6f1dde10dc82384e3228e0f7c6be932720c248d418c8756a64f06143b9876d03061dd46b68437208e3dbc77790bd09c649648a783df0386141c27a84f71c3e45843ad93270eae4c543824d7d8e62387c2834d6d830606143b9876d07be35b43a58a011afa3bc432c865d26524c843b892590e9a20043ad8789264619945e28bd31bf23d74865873f1ef610dc76784b714f6286c89e89b113061dd47a1923f1c5224bc7f38979131e26ac7f789f9142639fc46e8f491ba63e7c4828ddb1bc625d44c589a71fda27d45078e7d1ff6403c5568d871fbe3ffc7f2870f096612d428284d30a962ea489d850717fe13d427b8e1f213a455c4d08deb13e2282c80c8ffd1ad22aac5618ff9254629148098d6b155232ac65487050c52456c8aa4ca98dd64c9c8aad1551ddd32ae3c48e6916d232ac83f52a39ef648fc4978fe712f2263c4d58fef13f2284c6c38fdf1cfe3ffc7f28dd3120a376c6f189751316269c7f689f5141e39f47fd900f155a26846f589f11416) (q (ReplayFast.packedGroup 6 0x401e8038d731c854ce65e990caa66f0a8411f82c499bf1e0457a9215200d4a5e94b914aa03b40748ff500fa01e483266cccd919bd4a0655f8ab915822b645698de3959e378a6ead19524754a6e94d8dd525014cd62298d42a36b26bc3b8913d23fa44bc8414d7d9ab2336e46288c719b611246a14ccd91d633346be4d8fa16635e2799c8dd1e65462e8c5920c9bd337a46c791b515d94cce6c48ee2a663313c72a532f9342335a803cd67254a2b545758ae52536401c940cf9f24da4a02996d16d1aae44ea900cf1d240135ae8619250a2931ddc5219149202635aa8c5cff7201d37666ec90129bd737ac8c5923a9da74084769532b812203ec855515d868639927ebd29b202a3e7c6ea8fd69c5b0f642824c659c2635141be8f569fe32bd462d8ff09b8b371478a52319b9a48c262ccc5918ca411283ac78115ee46b491d51bb95ee37a48b68bff0f0246ec83a4ddb9bb62fda646c31119193fc656f923aa0eb3c4c83a8d44a1cb43941924c8d991a4262841d0831bc134c66988ab29bb3406483cc9a119ae282a8ecc37b23b14c3e0828d44996b3a143e28e9a9da737347695111983a3502892c295221d49a6934900a9da7402c918cde124d3461c87a525d97ee376c6ee8907196f47148104e599cb21dc280dd01b1f3d42ce6e68de09d4b402c988513fa6421dfa95fd2bf0eed47e663291f91a814106820843d0ed644fc3c08043086e364405f82a11d49434637c83b49e272bdc3c08c6d232a45b478950ed9ffa35a265dcf050599341e4cc80f9132d41063b387789ad735e46b5901f208243d455f900b1a0d39b680593091cd9396671d8e58a317476c8c59040a1772f5485d4fd7a4da49ae6e78f8b24d53cc66b59041157e432278cd1db1bd637b44d791571af13c4e91d8bfe9f2f1ce47cb4dc39a823c1413582cc9a0f2b648644fdf8ed635dc6e58011002a1e2a864cd6715aa4a946f1caef1bc54c26984876a9bc7363c94e4d7d9afa350a92dd00724d934ce7b68d3324b54a8e7fa8d699ad24a8a8a4c9992292265a950c2b12541457e3b18778a41f35a46b592a32082483a66bcdeb23b53dae7fa90131c6335a46b592a31c61420e8108dcc99b7231422988c69d9b35ac8204d4d87ba3532718d04124754ace7c8898f22aa3fbc6558a131cfe374c6ed8bf712ea262c4d38fed1952283c73e8ffb201e48344d08deb23b6282c80c8ffd1ad24a8c5618ad71f123ffc7f290c30ed640846e68de123fa35ac8208abf15a62bbc6c7929d159e2ae46b38f2925663f8a708ca011ba6376c5fb8fe7131e45544ba898b134e37c46558a131f1239fc7ff8fe50eee291489791571fee40848078dcd241a378486191c29c2f35f447552519f0a37ac8ed8a0b20323ff46b492a3247641046b58e87a026404452190f522ae461e6bc901e9a27387c6895301a6021daa71bc7350cf61d5a7a7c7751e3a1c8c7b653119ace2b549528ae925362b947cf90071b9e49b45b68f8b16d63e1e5d48f86a27f10dc6c8913f017e4c441518f4f1d4a1dc46c486e11d6d4c4689f80bf086e364436d93111d4a38dc6c48eb6a62344fc988875b0f1206943bb81a90eea14e477984410862463c8c387711d0e154c2a884eb24a2385c8b58d431e3a1c8c7384e87a62244fc3ad8789230e1b6c7438d891d6d3a1e988913f0eb61e243b08787034a1ddc0d487750a723bcc05f8437088210c46c88ed11d0e384439f8d431e3a38c46ad8e71030a3cec70e87870a0a4bc476681591fa9461e0d2877703521dd429c8ef3017e10f43b58437088210c46c88041230e3b4474590a51c221cfc8d18d431a263c746ad8cdb1ce23cec6998d4709c61dac84180dd1dae386c3bf513f8ece1de275bceb70ee14c4698887610f0d4c469888d89227e1dc43708f6a9ef73dec66b51c39ef6470a7d5cf7b1f5544f689e915ea54b3dec9524bf797ee378a8fed13d23f941d683a90c8a00b44f45fb8f7b20093e3689e8bf71f19391689e8bf71c8939ee5fb8e7a9fd32fdc7f450cd97ee43327accbf71eb137365fb8dcc9acb3dec6b250159ef640526c9d0751b25359e7bd8d66a18f41d4863500997ee4022736cbf7227a39b27f1d13d17ee3f8a7f2cf7b1fc939d65fb913d1ce9407e89e901e9f133e2489e8fde9bbf44f47c48ddea3b744f44f850419ef62aa2936d0751631360e6c189a89fcf3f9c4bd51559b0626aa654d13d13e932ae89e89f8a5473dec555520d9ef62ab27cfd075163547fe83a8b1c9f233f9c4bc5311886e364498882a31bfa3a9277ec62b0e0931761048203206d4c4698884371b223b6c3b387650db61d6c6fe87610ef21e247528ed1231e0a7482b8d6d030606143bf8acb0eea31743b884d90eae428c3878efd1f221dda77ec2771dfa3b04697850a98bb1de482b81830eea3d0c13b81851402260c46e8bd3178a37e47ae90cb1ed210dc6c88c5d1d4a0a7490182a115ea3b448ff87891cd22da4483843d1f3e48342a8870f1e763c14760834b214e3b5437787049db32ea476c4d179566178455851d195a62ae457791d0a4c309bc930520d8ed649fc042808f01163b5c476920ca40f481c7ea53119b2210f421b93110ece345c89f87710dc236247b54d178ef202fc483876b1d4a3b4415182a1052a0a745e98af5240637e47b487650db61d6c3b08f5d16d21e243c38bc52196) (ReplayFast.packedGroup 6 0x3bcc747877723e24b6c6d8833f224a0b2c162925d22020e9c3bf8c1d1d76080410292091d014d469a887730ec21e1c3b38779017e4b5419c82a10f02451c0c28f150f120454748876b01b6390436e918f0eae3a3c3bb90a30b1a4d148c18d850e663b6c9a191cd0eea0cfc19e8d9b1de6141497890b90efe47743b680331a8a142c70f921b0b92182c0f08f1d1fb240e47b68c1925514d463b987670ef202fc3b08787030a1e248e683391d1e1ddc7208f150dba463c3ab87331b363bcc9a89273a5e249cc28253518ec21e1c3b387730ef202fc0c292d506723c543c491cd0eea3a3c3bb8e410dba463c3ab87330eda4d443b58db123e24d0c6cd8ef324ba1dfc8ee906d2602460c26e8e15268e387c89687232112452c019845f08ae3df2836c7730ec21e1c19c8e410eca1d9c3bc80bf1e2a1e2436e918f0eae3b6c19f833d183a30c478292571e763514761834b1fb241b292ec7730ece1de405f87610f0e06148e68e8f0eee3c546cd8ef321724834939d273268d4d4696184db0a093c563b98f150ee203743b592c3228e141278ac75b0ee63c543b6806f0ed60f5c3b387790eca1d843c38185017e4d443c08e411c56237419f806b22ea2bd45d4898306722f4c19e8a7b178a2da450187891eba3a3c8e6932d21961ddc521877514362ffc7a18f49225a374c92e8d2512ea262c7e14f158eb61dcc3b387790ec21e1c0c28db1205e4d443c080bf0ee2366c77987891d1e47343ba8f15217a09dc978876d0efe18ac81891ef0a0e16f43b58c371c3e34bc02091a3234a427a78ac7730ece1de43b280bf0ec21e1c0c28789239a1dd474787771b624d443c0833910021dc419f8e41224a3c54165921122020aac8228c1b0d1202cc3ab8d8900821ccc814876b0b9645e278ac7890ee61d9c3bc87610f0e06146d887710eca02fc78a876b008231743bf9301183a3cec92b92530402081481b4c5d8eda1dc43c48f150ed601043b287670ef202fc89287730ec21e1c0c28db1067e42e461b8c5d2602494c8884c378ec21e1c3b987670ef202fc0c287710f1246643b580411d1e36c481793510f0239046cd8ef3186e355460d8c1d1da2423c7d692130b8240ca61bc7730ece1de43b280bf0ec21e1c0c287890672200496a8771231e04c419f833d1c823cec92b8f0524a60d2c61b906d1db61d5a61bcc7b186e0bcc76b90e705f13c568c787730ece1de43b280bf0ec21e1c0c291cd0eea36c49a8878110020cf472092c31c563c543bf91dd225a358c6a281471e76495c760926d25713c563b987670ef21d843c38185017e4d443c08e411c564b0c8c791cd0eea20048cc87051e2a34e489653518ee61d843c3877126a201ac037876b233e42f413b8e090efe357478b875b0f113c5e3b987670ef21d943b08787030a02fc3b691f70542473492b8775244e3abc2e28f1d1e2d467e3b282a10ee61d843c387670ef202fc19f82cb1e0a1d6c3c4535180961d9415087730ece1de43b08787030a02fc19f8d9b1de636c49a891a5205e306c0c387771cbe467c39687330eea1e2492b8f05059642f497892270a0a34ac8964f1ba4a63c6a6f5d09718fa3f52969c76525a60b12909cd430872484a7e1c9b113063d0c7c891ff142639fc7fb900f1f123ffc7f289a71fda283c73e8ff51ad22b0c7fc87711c5646fc7e189a1242a37aa6fcc3d70ed6010488e80b29e2f3bc47a98f17077a1daa6b5d00f1ad53d568658f5c98b347bc3c050459b62411462c8f549db33b646fc4f5d9eba37e26e4cdc91bf146d65018f91269a284c73f89a5135e3fb45078e7d1ff6403c7c48fff1fca374c3b28b691bb625d44c589a119ae282c80c8ffd236a483a9aac6e90de23f0a9a9c5731de14a9687c8df51b9e2db49528f86a6a30a8402580b2a69f3cec89152a99e0a4aa29a6c9a522a94d2e4ba8fe6a6931ccc3ab53478eea451c26e91f11b194d163b88e9323063b429a1c7350ead4d0660e9300a2f71dd4692917aa67f1b4c3728e1e9e2726644cb8e0f261d32a61ef8ca897ef3f7c6f04ca98a0a137470f850699570c3c1bd8398a41b0f7c28252c1861e4b027cfcfbb027a0d4c6a0827506e13eee1378fba9f031dcc0bf8f809fdf1de40bf91c8a59b4b343bc4df19c5e42627f0ce431fc149b669c8f14a54b2dac87b8f8a9acf359c9524cbf997e175471d4c8d991a1e026f9d2070efd441e8838f6c995f0f5c7e48d77194a32bc7885261a4c21e1a87bd25b21ee37ca6e8cebb0f8e417264ec77301ae32727f5c0ef1b49364e6c98feaa18f431c6e84df39be649b28aad1551be1360e6c18feea3ff45547f74fe79fce26426f2cfe7131d3e467c8898e9eb33d646f24dcd9b9a37926f0cf591bc137de6fb91fe9beb37d47cf4d6f9ade48326f8cdf119553fbe7f78caa9bdf37bc6544fed9fda32a26eecddd17ed48b6916877698d731ac78952cf8e024b3a88ed11d0ed5491e70e924698cb31943bb4f4f99fa3d3a86dcc5121b53e967d28772a09b41343c352fd8cba4bf28e5d1cb0ef14b6e69092daa67b1b7c18e533b8dbe0c6a76bcec3048d32d665a8774a6574cac3bb5207a40e1e1a607cc0f1dad4bee0db92fa9b7339046dc51659332040c4cb51d18efe2b2c8d591d0a65f282c4c5932ea3b7139c2824d7d9afa480a8e9cad723a62b2a6f6cded23b537163c08dc522c9))) (q (q (ReplayFast.packedGroup 6 0x3b0662a8e54a21b44343c34feb8eea0d4c7f552b78ed6139c2e592b698bf1dc401f8c5ea6734ce47ae50e78ef206a40bf905ea4d743e46fa90f724d53b5e72890c91bc6402c87a901f1af226644cb810101e63ca2609ce29017e48643b74d3d9a7a397a60bcc1718254cce76f8e9f266540ce8058fe3238a2912972c76f08124b9262ecc5d11d945963b78e9520a1490e1ff92429c1f383c8b287709bab1e0457b8dd4a11f23b48b388ea996f374c6ed8975131626847c29157216632dc3bb50799fea3ff4521901922ae41e26f1cac115722b5c6f14e319f22374c6ed89751316269c8aa8a131cfe37bc5078e7d1ff6403c66b8a0b20323ff47f88e309da31e0414c823f03ae3b8a728cad515a64b7455c4d238e76397a902d02121661ddc8ab8a4524d2402c4d890f507fe35dc73a4fa9852e0e6298bc313262d33263bb8cc91f523e8c9024f8f854e3e3a968cec30e09315e3ba813b18ae4b4272cd02f1e0147a66a091a923d144ae89587711c2a39646918e50a3d3051c8f45011a1ea404476652698eee29148ab92689e63402c8088f30a2631e0411f9130a0d31d8c3c352178ed61e0431386db0be63c448358d89242e40da93bc42f24ed47d61ef91f4990b32146fd4cf3a2c631926a4cd490edd47668ec8776a2631e0414f91309da7374c6ed8de5134a3fb45078e7d1fea35a44ba898b1342335c505901920263b3455f8d83142639fc7fb900f1f1240347f28ac31ff2474c6f491d121924a1476952eb99f24baa911cfc3198935267d18d4899c71dfc67192231c7618a4695870519e641a2971cf0725c63c12888d1a91cc931768c488ea998713746615179a31e1a0c166903d189f313c63091a8983706041a6905aa08b19642278ef0a13f061484b51a58f4a381a7f8d0131d0e291465b90b2a5571dbc34492aa988730f4621917505223fc2958c7810d124ac2960c2932581353631a83fb1a9949168a38d91248930de3c0868920a14bfe26d92ff00da1daa7e1c76f0d0e10e48284e798ede19fc73c517fa2fe1dda7becc971e15452e6a28f05191d3d1e7a38770a3ab47544d74f738ee2011c7b951438ede10048a14fd387be3f4a9a3c76f19f633fc2179228a6931b449a44fcb8d0e3f2a836c3ff086a3b7a954c479092e3bbc82451d39586474a60cce13008e42627d9c77309c63eca7ddc2ef1f753f668ed912ca437138c8964e9189ba44b2740c2af058d44067768780a4bb1b746c24d0f8ece1de26b5cfe51ad536ae29c8775035236aa684cd091a1e40ea902c54320ed3c3e6958d46a4e70f5c019876aa6a303ec79452c3a46615828dacaf52039317e07d9062a0f74c2c840508391ba1db480c9017143a407c7a490831af1438e87183469e5f08fc79751b987ae0f7c3b5877f00663652987c9a1216626327e8cfd1261d3cf679e91b920f53096290908aa68b365c2834d138e661cd468951b983c21dfa796cf2d0ed548c68ac8d449b1f406480b8a1d203e3d0c6c74e9b9b2e3a6a8b9cd83142639fc7fb8de5134a3fb45078e7d1fea35bc7c490bf1aca35a45618ff91b9a262c4d08cd7141640648098ecd157e48ec56c90c9242a402c8b992309eef1dd429c8d1b1a7e3c746998d46a24b1dac8928f23058e495c88282b11eee4c028e3c541238d42e685e92f1209547ee06c80e31a8931662a585630a153c5e2819084a63b134c98e52559c3a0d347b692551c413c5678a876ca6ab0ddc1cc4f1f847a0b1a716cd89023a36127cdcf9b0f0139867308e129e1b34b48424e219c421dd278ad03b0fe23b3a6cdc4f707a214327b2cf650eed4b4e6078d40a5db3f5497682caa44b1d843c3922504ee1dfc96987731b3601bc3b58f150ec21e1c3b38779030a3c347165225a44a366c3b987670ef21d9405f82cb1e3e4d52912c7731b3601ac78a87610f0e1d9c3bc8185052a3cec7048fd506964d563ad8788a5a74b4c3b287730ece1de405f8d9b26aa1dfc8918f1f24494d563b287610f0e1dcc3b38779017e1dc46cd806f0ed601ac9aa90bd04ee38246ae875b0f12495c78b8ec318b14d5696987650ee61d9c3bc80bf1b360b2c78f9224a5a720043b087870ee61d9c3bc80bf030a3c546cd806f0ed61db41eb806b052a3cec70491031faa4b4c3ba834b1d8643ec3c493550e09366e78a87650ece1de405f87730ec21e1c0c28d9b23f642e43bf920722460e9c91251fba3f61dc43b987610f0e1d9c3bc81851e2a39947039147017e366c96a82a10f021b9c8dc8777030e4d128dcc7610f0e1dcc3b38779017e4b540c28f151cca381c8a391fb052a0a741508781054646e484b87711b363f540b587750a0a1db474183d307b63bcc8178e1d1eda112c82788dd24063d0c6398c2518fa3514707898314361b9c5e98af5186629ec5e2818b1d26317c86d890706962d6c8da8ed8a3731dc4373826d18bd42e63b987610f0e1d9c3bc81851e2a42e48dc51fb8ee61d843c387670ef2061478a8e65228e47ec3b592c30a093c563ad8f150ee64d44037876d24121daa9a8c7730ece1de405f87610f0e1e2478a86dd25aa4d449399147022a361478787810a0a1d843c387670ef21d9405f92f121724812939c7730ece1de405f87610f0e06148e687751e2a366c7798e8f0eee47c496d92730ee61d9c3bc8765017e1d843c38185239a1dd43b68f151b36) (ReplayFast.packedGroup 6 0x2fdc69c4f7f89c23dfc8cf4d39a6ae1c1c3c381831436061450089b113061dd47a188dd0e221db47a4844f1bf625d44c5877121de455c4d08cd7141640643b38a7b1f22269c8aa8a131cfe3fb45078e7d1ff6403c83c8d6923a635b45658f891ffe3f9486190211c0a117c3bf875b0f1239043b28277209a39a45e2874d17a63d748658b6910021d2c3878c1f1f6244ec69c8dfd018602f43b78905245242cc7f88a451d9a2afc76b8ba917fd34e63b5913b225a2ea46b18bff23f634e2877d3570e0e1e1c6b68acb0ece29ec0c28a011306060c3ba8f431f222374388876d1e92113c6fd89751316269c8aa8a131f12286c73f8fff1fca26c47f68a0f1cfa3fec80790c30ee241e46b487650efe09dc70286690cd643bc22f8f1d0eb61e247348bc50e9a2f4c7ae90cb16d220043a5870f183e3ec489d877714863e94914914709c237f499b876b1ed21e0457a8c0f025e04c48968ba9222a3a046b185f917fe3b0c7bd906b03be3702702d35713061c1c3c381830eea3d0c7c888dd0e221db47a4844f1bf625d44c589a71e3a112c226875b0f121d947348d6d0efe09dc5e2874d17a63d74865876714f62da439f88010e961c3c0c28c1f1f6244ec5008f891596286c8258e0507b61dac69a914709b2152c2818771136247fc5098e7f1ffe3f9462f877714863fb49148ccd1fee283c6fe9337181e40848078e7d1ed21e0457a90c320f204bc0988ba9222a35a47408bff1f563b0c95c8d6b210e378485985ab195e241c90f8cf51f4641f262fd3571a6a13644d887710eda307c8a38e050e0e1e1c0c18775089e2f143a68bd30eb63d7486587890ece20043b2874b0e1e06147d8913b1ada1dfc50d8a010e22237462f8c3917522ffc8cb8d3917ef44bc6a7d08f0edd465e0e48dfd232e418a69cd15713063d0c7a4844f1bf625d44c589a119ae282c53d8f91134a3fb45078e7d20f235a48ff8a131cfe3fec8078f1d08a239a45b48acb0efe3da4097813125f61dbc4829093245234e48b38d4ea5f73e448ff8a131cfe455c4d28fed141e39f47fd8f891ffe1dac734827716d24cdc60792fb1d021e0457a823d222a2fdc6b54c5fa6ae1c1c3c38183143606145008d3509b226c43b8915713061dd47a188dd0e221db47a4844f1bf625d44c589a119ae282c80c876714f63e444d28fed141e39f483c8d691ada2b2c8ff8a131f1239fc7ff8fe51ff6403c86191471c0a1dac60f904b1e3a35743ad87890eca39a43bf8277178a1d345e98f5d21962da43a5870f1f6244ec7209261237241743c08af5222a317c5d48bff1ad648ec7669013148a48a466691051bc237e493f8f3a9bf7374c6ed8ddd1bf6241a62fc9b10ee21d9c53d8d6d15961dfc0c18a1b030a28040e48dfd017a317c82892291aca38e269ad3570eda307c383878703061dd40c28f5f0ace142a607cd8900823ada7cdc76b03b2011c14c8ef51a8139262278f1d1c9219ec7cd5061a0c21db2727c503253d4c8e3b691b71f964c8a75ac44d089643f28d0c4d91da938e66c49062a24b384c08691d69d033a048924c1fa0821dcc0c287610f0d453e77981a51f594d5e9ab81850ee61db48a79041886e41028a7d14f183e4d5c0c287730eda48fc26c877103061dd484085390eee38e495f81c32341453e9ab81850eda1dcc91f84d90ee2307c0c18775210214e43bb914f021646828a7d35703061dd40c28773210214e43bb876d1bfe1dac6b6877f247e13643b8914f1e56384c07d80f104ee307c71c8761228e1d6c3b291a10f12070c098810d209a3ad47278397181e34d28a7cbd3183e4d5c0c287730eda48fc26c877103061dd484085390eee38e48ab8a450ec22f148a784e3227626c48a38dff1e923d0c46e8983143628046b6875b0eca1d9c8d087891eba2da453d81c3026204bc73490cb257e3ad45d48bff1806042c0868e4f264e1dbc4828ed29c9f1dfc61c82770f121dac0ee8e4f2542448c7018c4706923982727c76b0efe00c48488bf91c9d30e617782f11c2546863ad87672341307e9ab81850ee61db491f84d90ee2060c3ba90810a7238e46ff876b1ada07140e492bf1d6a307c61c9357030a1dcc3b6923f09b21dc43bb8dff0ed6451c0e48c5f039a29ec3b08bc503061dd48a784e3227626c47a48f4311ba35b4565877f1306286c5008d658eee03c45228f9122ae26947f68a0f1cfa3fd46b491ff14263e2473f8fff1fee35946b790c30eb61d946fe87891eba2da43b789050692030c7348cb71c263ca466b8f2b157a282c5e98ba915a640648659013241e2ffa61cc4d90ee214e43bb8eb5183e4afc078914718be1dfc3ad87891c1a380c61c82bf057a030c3c58f510062384c0ef91bca47f1dcc91f9047208341043b753578ec21e1a907cecd1bc54c3e73e9003143a282c7a1930f19ad467e1eb850ca65f37349978d8e9bf7423c81051db87ae476c8964fdd943a286c7ee8d7a9c8f042472351b38f0e425c72b91b29a73474c7a48f4315961dfc4c1877722ae291480c90131d9a2afc7288aef24da2ffc5d08b9f065a1bbc69c8fdf1af642cc9348d6715d637dc9359015200a37ec7944d3987ae43ec896526d9ca22b2c8ab8d831bbe284c8068fe521861dfc76b8de321663ca48108dfb91da02744754f459e8a3c127a8c3291ea231ec6fd4f239e4635029a9d3530a0d)) (q (ReplayFast.packedGroup 6 0x2da4400870f030a1db460f81830eea3ec489d88dd1e92374c5658a1b1402260c8108ddd1c0a37f499b8f690f022bd46078771135e3adc26c84091f4a3b544838777148a34948a0917317522ffa607c78704ee4cdc57a87811402260c3ba8f431f223d246e990211bba25d44c589a722aa284c7c48a1b1cfe3ffc7f28e41209a39a45b48fb1227604bc0988ba917fe38444838c0f1ac648548638d6b246e37843b593091aee49fc6e58d45002a004417892a124c24d3a863ca010eee29148ab8ff71342403c6f790c3141e39f47fa8d6923a637a4576923b203a3b34863901316da40646e78a0b2036335c57489b123aa2b4c26c8abd1ebe14fc99590ab010e3ca2607c277266e1e043ba8e1f1a8e476c76a876b228e152c60790851d0234b495c4e1184ee4cdc57a878113061dd47a18f491ba637744ba898b1cd22da450d8a01216635ac3bb8a451c22455c72791729ad7286c50087751e863e444d39155142639fc7c28def141e39f47fd8277266e2bd43c08f891ffe39a45b48fb10a723e948a384d909c226c43b58d6b181e48547408e1f1a8e3c3495c4e4fa42a46844d84e058ece29ec9ab87070f0e0614500898303061dd47a18f9111ba1db47a48dd3204237744ba898b134e45545098f89143639fc7ff8fe51efe35b43bf875b0f1239043b28277209a39a45e2874d17a63d748658b690e1e307c7d8913b15961c4448290b31f0a37bc5078e7d1ff6403c8618e051c9e1ddc5228ff51ad2474c6888f5f0a7e3c64505901920263b3455f8e5117522ffc6f190c91566345c8058d0b1a8e450487a903b20c2358c6bc901f1cea3dc43b589af13624c248fd811b23ae3192688c76714f64d5c38387870306286c0c28a0113061dd47a18f9111ba1db47a48dd31bba25d44c589a721663e146f78a0f1cfa307c3888d6d15961c3c7d8913b0eca2da45e2874d17a61d6c7ae90cb0f1239a47bf8e4f148a3fd46b4877722aa284c7c48e7f1ffe3f947fd900f218613642a58d110ee226c45599157157a4cbc5698e871d9a378c5d48bfe9c9f29ec50087751e863e444d3915514263e2450d8e7f1ffe3f947c28def141e39f47fd900f218614e47d284d90ee226c466b9079141635a480c8e871d9a2afc7288d111566378c5d48bfe9a2333f43b68d0b1a22393c7a94e05a6ae1c1c3c38d6d15961d9c53d81851402260c0c187751e863e4446e876d1e92374c8108ddd12ea262c4d3915514263e2450d8e7f1ffe3f9448290b31f0a37bc5078e7d1ff6403c861876f1efe1d6c3c487651cd21dfc13b8bc50e9a2f4c7ae90cb16d21cfc400874b0e1e307c7d8913b0e2239047028e5d1a86451c26c84e10a9635543b889b119ae41e45058d692032474c5618e871d9a2afc72890eb2452398c7d18e29096612d46c49077194a2ea45ff8de315662ac494f905d03fe07f40fd82c5058e40dc6248f04a53f286c3ba8e1d24aa4a7c27c8e1f1e8245246778587264943ae4d887710eb61e243b28e6926ae1c1c3c38bc50e9a2f4c7ae90cb0ece29ec5b4870f030a1db460f81830eea3ec489d8a1b1402260c93490c917522ffa702d3570e0e1e1c6b68acb0ece29ec0c28a011306060c3ba8f431f2223743b68f491ba640846ee89751316269c8aa8a131f12286c73f8fff1fca24148598f851bde283c73e8ffb201e430c3b78f7f0eb61e243b28e690efe09dc5e2874d17a63d748658b690e961c3c60f8fb122761c446808e051d9e40ec828909324520f4c1eb8669194e459c522866b1fea43ac6b48dbf23a635dc73d8ded141640648098ecd157e3f6c90290c917522ffa7edc8010ee2136428590a31ebe13e47ed853f215538166ae93570e0e1e1c6b68acb0ece29ec0c28a011306060c3ba8f431f22269c8aa8a131f12286c73f8fff1fca3e146f78a0f1cfa3fec80790c30ede1dfc3b28277178a1d345e9875b1eba432c5b487890e7e20043a5870f0eda307c7d8913b1e921c4446e8e291ee238147d28f5f1daa1ddc522853f1a4a45047fa8d791ad237b48e98a0b2032404c7668abf1b0e428c75b8e931a7e123c3c0907d0566389a6c3cde90ede39a453d877f17522ffc8e890c924d226c48ea918302360454855916720fe361c1ff8ed125a538167c889a722aa284c7c48e7f1ffe3f947c28def141e39f47fd900f218624143b78e6916d213643b889b1175204bc0988cd720f22ffc5058d692032474c7f88ecd157e39446f190c915662ac493481f71f4641fc7028e2705660ac483e860920e938163c08af5222a38c27bfc75b0f121d949ab87070f0e35b43bf8bc50e9a2f4c7ae90cb0ece29ec39f88010e1e06143b68c1f03061dd47d8913b13063d245008acb14361c4446e8451089e3c747bf8e051c52117422d8f711c6a13642a58771175204bc0988bff0a0e385c26c89b10ee2451c3b58f431bf625d44c582770ade43bc6078e8125f63b0c697908aa1df385c8108f431f2237ec4ba898b134e45545098e7f1fda283c73e8ffb201e41e46b491d31f123ffc7f290c31cd22da43b789051f5a42cc8ab932f1fe23b3455f8e511bc643245598ab124d23f8c0f68fa31fbe168c1588d2f1a9f3b0c1634e179c2e353a71ace351ebd38169ab87070f0e060c3ba81850eda307c702845f21de136495d8f5ea1df4d5c3b68c1f0e0e1e1c0c281830eea3dfc227871121de) (ReplayFast.packedGroup 6 0x3c8414c926e9ffb458c7a64e7ba1e2376c6f290211b9a262c4d390b31f0a37bc5078e7d1cf637b450590191ffa35a48aa8a131cfe3fec8078e0f1baa39d48085257931a3d0c8594f698a864202897c5c90e2a409a89cc183240d39163b38789035205fc82b4d758ee213446ba4f31982a05f27f3cd8321e2376c8108dcd1fce26947f68a151fd226344d08cd7142240047fb900f1bbe40347f28d79203e28348018ff51ad22b0c7fc91d3265e3cc47f48d79203e43d47228e6d9e862872952ce6916d24a92819cd7b216635e480f90f520654c468e98781235a2bb480e9021216635e480f8a0d2032404c7668abf20ea2ffc9888e6d22d94c7e825931f1d9d31760d780bd242d48ee6a98fdf1cea283480c90131d9a48ec5ff8ba10df62e7a6eec5391cb14116822876c985320043ab4e859d0a30a475f4efb9df63c1283dce4120f5499e714904a9d030f7c7ba52c3a586424a90bc76720ad4b7e8c792de9963415c0d2875b0f113a663b78e991d3e41fc25990fc9c9330e48544f658a8a3d9260cd1fb183147968f28d84a3ef1db4791c7732082411a937d26f1e453dde77e877e9a0b341482552c58dd61bcc8ce4d0f9b524774632534198224d0288cc1a9034a4462912c7452115468628c91a0a5874b0c7af4c5b95ea316c56f9310a2331d843c39119244a09dc3bf8e1b0ed948963b692250eea1d9c3bc8d0f0ee21ddc05f8c1f258a1d843c391190a72386c7d28e330efe39043878711255e3ddc70e92471d62141475784f51eda3e9c8458e5f07b647dc939876b08963c747248cb11e7201bc90b4d0f8ece1de405f8c1f22321dd49128d0f0e1e3b543b38779244a1ddc29c92c525b5343e88c92250eea1ddc29c876d1c6741042b04fa5a0823e9288cd119183e1ddc91291190eea38cc9628d0f1a5a20043824d2d8eea1ddc29c8d3b1a5938ce05f91189e2f3c5c7674dfda0821db28ccc96b1c9a25b2916cabf1ca14b162d292c49eef415c7bb9206a31b4c0461881689a1f343c8c6922d0ee246643bf875b0f121d843c38c1f0ece3b0c91291471bfa1ff482c812f026209dc2708e331d0148b626c9224a31b1d843c38ec30ffa02fc1628277231a1dfa788c7770b5e4a4a671c52519c532a66548770a55312449544f9f83023e7a664c4331991385e67c8e169e9f1e2437c832ea2f71dfc98980349b6b1dac3bf85c71b6938c665b8e30a377474c8dd4d139a261dd2954cd1525513e7e1778f9ea59f1bb49674f9b85223e6a892c1092249332667d8cc8a437486c28251e9a3d21dca646cc8d0ee1353625a8d4c9837306c3c3509fa13e1e1a7c7cf8f0f11497692e8770a38f471c3b94d1f9a3e45ea67bccf71e9d37466e887869c5b1b7c716518da31a489288cc7670ef1385e67e8e169eef38747514d2d89c6467469691de98ff3d0c9a552d9a5b21dfa7a2cf45059931de6c48781047e3e641ff8c770ed6076406d91851a8a48e463f8d94a2f339543b5868922f240da745c505234e3f1a60fcc1f0ee606143b08786985f30bc1cc4f7f983e1dcc0c287610f0d307e9ab87070f0e35b43bf82770eb61e2439f88010e9606143b68c1f03061dd47d8870f0e2239047bf8ef30386069474587770a723e94845914709b213846588f770ee21dac88c8f4720c61e046c4804120a23c443b784b3096a189c7a0922ca2331dd43bb853921161e1c88c852105e2499c8ef4f7fa6ae1c1c3c38d6d0efe1d6c3c48765178a1d345e98f5d21961d9c53d88010e1e06143b68c1f03061dd47d8913b1e922b2c38888dd1efe377447688eb18ba44e46fe912f011e02247b4877724ae04bc0988ba91f4a471411e8bff09c2241c7ef8d7b1c2144e66ee8f7f26ae1c1c3c381850eda307c0c187751f621c3c388876f211e44e470f8d470e46421462c908ca2734d5c38387871ada2b2c3b38a7b0306286c0c28a011f1237743b791c5148a42fc7f289830eea3d0c7c8876d183e1c44387874b0e9a1dfc3ad87891c821d9413b904d1efe31743bb9157269a284c73f8ff7201e430c47688eb0132423c6ad928508ea120448288dd1e9232dc7348bc517a63d748658b6910023ec489d8d6322721e0457a9215238635ec8cf876b261207748fd8d451c7e08f41218ba91fbe2ffc0978e311ee24bcc4d8519f8f021dbc270919f1b364ab420084f5096a3bdc889878c9c7f237465b877f04ee29ec3b682f11c7e3a845d4927317fe3b3c7188f71023626c28e1d3570eda307c38387870e961d943ad87891ada1dfc7208277209a3dfc6ee88eb0e221c3c0c281830eea1d3462e876f238a423c6ad928511da1ddc04c8d6322721e0490a8af515961d9c53d8a1b14023e2452290bf1fca260c7a18f9122ae4d345098e7f1fee403c86189a511ba3d246e989051bb625d44c58e69178a2f4c7ae90cb16d23ec489d90b32386427289cc7771ada1dfc13b876d047e0a640eb82c5059a44e471481c901863b3c7e0927307ae46e43b582f1187247ec6a29091186230ac6008f570742408a62ec8eb11da1dfc13b88010eda1dc475b84d91b12329c7d28ed521461ddc6b185111a7e44bc04e809f0ede31748f58e9308ea0fec247876b0f023b4479c8ecf03ba08fc8dc82991aa60bc481e933d21ca36da6eecf7f0eb61e243b28e6926ae1c1c3c38d6d0efe09dc5e2874d17a63d74865876714f6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a5c0bf91f10b0147d66c492d323ea1e0269cc3d70a09440629c92331c6549563b68ca51e3a495493b4ccf8eda4cdc32f904aa4ab196c7784cb9900a1d5a8d0c80526853c3e9028de120fd4d0e90293429f4b3e943b94e979d2e1de277bc76b008e4242994cdd31bb625d465b898b134e41e46f793289fe737d487b8ff2a053410478a4f618f023d848148ef71e1d3e0e7348f830f114aee95d876a99831ddc7d18d43198241fa803c3d50a0d47068e08774a51328742b58a1a9d433e147504dc99ace37228c3d0f51e66461a7f9cff32511461e8599186a5134a246c950b99cb23c040b690869bfb37f485c4ceb9a3a3a7a676cced19d53726572925b1fe62db46c98bff2196372485d8e69200d3c6678c876aa3c73d948bf4ca78ee21b746eb4d8f9c323e643bf4fdd930640647ee8d8e9a471ddc6f08d22a2331dd49738f6c98c331548d44f93a5261e227cdd2290eed2fe63bf876b03b20374848823f1caa31545fc91a91f3640f47c98c61017a0b3a919d2330ece1de2919c7070eb61e2491985570e96431c6c4854f0aaa44643a4870f0f0e3904653877125e6478c3c0876b250e1dc43c3818521723f547da8f750a16428c1a587751c3e14748d08777034a3bac3b690ab02a605548fa4ca78aaa14143b6875b0f121c1c3c381851c821d94919855721723ed43ba8fd5069637ac84b874b218e36242a785552232329c3a4870f0e220f7c65c83d70efe1dac17880dd0a163b546b18d45231a46a46ae9255199e3d0437587051d86189c88051258eee06143b683d707be3ac43b5877f1e5644946a2814102d242ac03b918899d31bcc674870497ef06a490b52c38ee63c0470381150f4a375c3b5519fa2921daa819ce59234b40bc8d24e3f9c7e40cc8cf4d059a0a467a73dce3f1cf53f9e71f8fe6a233446496152579c7e495a91dce3f24753a6688c8e98a08b41148cf53119c7e4c42836d11920d94cbe71f932ea6a74d4c8cf4eb59d6a467a921d243233d45e68bc919e9f973f2c8cf5323a646467a749ce93233d31de63b919ea56f4adc8cf5223a232488a999d1192665459688c9164a61f38fc987514fa29e467a936ce3f24d94b9688c92e4a2cf459c8cf52b1a562467a93bd277233d362e6c5919ea68f44649a34fc3a2323f0a6a6cd4d233d450e88c9142a55744649554cc99992467a6a4d1191a9139e688c8e789c63467c71f8e30a5534aa48cf517fa2fe467a7f8d19f1c7e3fc265bd19f1c7e32da847d08f233d363e71f8d8ea10738fc84151739c7e45ca859ce3f2165373671f8dcc9bb738fc6ed52b39c7e4aca92cd259233d396e72d919ea5e744649794f799c7e3de2909d213233d4c6698c919ea1fb43f48cf5305a2324c12977d2ef233d4b86970919ea5cf4b9c8cf52ada2324ab2967d2cf233d3eb67d6919ea417482c8cf4c999932467a941d283233d3bc6778919ea49349248cf5285a50a467a91bd237233d48a688c9228a45f48bc8cf5219a432467a915d22b233d4aee90c919ea0a3446482851c5a38a467a8c4d189233d47ae8f5919ea36f46dc8cf515ba2b6467a8a2d119228945368a6919e99e333c48cf50059c7e40127c6ce3f1f193fa671f8fe8a19b38fc86650099c7e40227f1ce3f1fc539d671f8e749f7344647dc4da39b46467a65ed11919793f167e2919e9baf375c8cf4f999f32467a7e7cfcf233d3e8e7d1919e9ec33d848cf4eeb9dd6467a753d1191d4d3a26744919e9d3f446474f4e959d2a467a729ce53233d34be1fc919ea5f70fd48cf50ef87fa467a6fdc3f7233d424e88c90929c7b38f48cf507fa23241fa71ac67d233d4b4e204919e9b0f1a1c8cf52058cfe467a7edc689233d36fe341919e99df10048cf514987fe467a82ec4b5233d4a7e259919e994b10e48cf4e638972467a875c49d233d3d4e25b919ea3af1fdc8cf50618866467a685c42f233d345e21a919e9e33110c8cf50b5a23242d2688c475233d42c688c90b09e1b12148cf4e4f88fa467a995c471233d4756247919ea69f121c8cf52618932467a950c491233d372e24b919e9bc3120c8cf4d6b88f2467a76fd1191dbd414e88c9052a18f44648284c0f8d06467a99bc76d1e3a3b3a72cce590ee54c7e3b683df263d4bae8cf911919fa4baa648c78106223242702c75b0f1136de8cf91191f96113c91450e5a17a49c47ea4ed18d06467a8f1d11923c54936926919ea0c7467c6c4840920c5408e88c905098031d9c82f4fc1a33e1dc437084091b0942767488504a0d341a43bc4f71a05e3dc2750ccd71bda26c493c8d78a22704f48324cc595ee183457a5159827a381a613c775184e456296cc5d325b130de88c919f1b12011c61b4d0da2323b3c6868cc51a06414293ad275242d366e8208edc9ee314e47034efb9df61e2272ed19f19fe340472e4e3fa23224128cfd1190edd371e60a8dc6a5d344d49744ec9988a3b227ebc77f159646ac7eb51c38c16409a90ac1a3242d40e60ec90389bff39046ff4c59889a4232797c29f1e5d38467d287729df73bec70151318f020c648984d059a0a3b3a86cc2f30266436409b51198ece1de47bf87670ef202fc82b91190eb61e22932cfed24ca37ba99ac449266940461eb8504a2ab1dcc0bf8ef90f4a3e02836d06d0edd49be3bc81a520bd331e7f68def136249e44d05267a4ce331c7674f21847e) (q (ReplayFast.packedGroup 6 0x1dac27184d3228e4c9c3b381a91f6a0d348738edd0ed21d741b88f8f022e1dfc1778f4d231a01dc0368f07214e3aa4746838f2572370a892ce291e56154c62b83190f023a7c18786df0eda4c2c0c292110a9a4c9c3b392331e2e113c225844d088e38f48638dfb21de4b1438286270c1643f47a0850722d23c0c22f905f0b56409c89287611bd54b169628ce498af1db4714930b030a3cac2a984e10ed648442a69147264e1d8484f8fd51f6a38741a58f17089e111c62b8ccb1d3e38f4863910b25fa3e8c3bb86db18723dda97ecd890ed64c2c9198d5925fa1dfc7f58293235235049a081689fd730bc36d8feb21fd332e3b6878122620a7c3bf8fcb26aa4c7c8498de10eed315e3b6854d0aa63c5c223844d0896113c270876b26164b14672878122620a7c3bf935507be3a2c6964ce59c7a431c6fd90ef21fa3d046728f029fd7182c38252118eb61e2266ec75b0f113cae0c2930b24661db482090111c36142c75885610ed61dfc7b291311e5633743ba92110eee068c7f591d91c2635148998c6918ad4846820930b264e40443b581851d623d940b4877524223a7c6658de1225e4b048998dab0eb61e22897c77500ee41048d48d5b22060d5471e8d430cbe44bc89b8e9aa42306147148e4524221b6c95a5211a4220a4c8d4875d220533760c2930b0eda3ac482092330ac23d940b490110ed6386c3bf91310a0a49cc1ed850b19ba326c9938767220213d427c87771cd6456c7148e63253e3a3c7978789256a3b0c313924b24220b1c87e8f3920fe0a4c65991a91e7a4cc28adccdd0eda40443b5913109f239ac3bb85630ad615a42b384f5030a4c2c7588f6502d23cac820903b22b63ee40868e13185e3eec14991a89f73159c81d8e9f0ac615a495e8789256a189c7dc90fd19a2344491a8edb20dd456e3b690110ed644c48208e9f1d624c9c0c2930b0ece42dc3c492b50c4e456c711909f1872418c7dcd0231f721d1c6849094a02313848084dad8eea36b43ba932724661d6c3c48e451f6a0d340d48e2902b2055c0ad833d067e37446d2876d190241048a78e1323f24c0c8998d4509c2141c615876b186e36ba8fcc789191e0df415591f9034136b6993930b1f6a1d6c3c4514f98061e1c0c287770ece4c9c3ad878918ba1db4820914f2202158470d87751eca36ac3bf8fb503520d3472290e702b2056c19e833f0a0a38a4061812f26060f5c9398c8f0ed60abc7828c371b59453e3c3876d20821ddc3ad878918060614993914709c613843b5914f1c52030c61b93230eea3ed40d4834d02ae056c19e833f1b4a374475f8d971902141c6d78c151856452a991c76d208213843b58c3725d6153427184d9228e1e1c0c2875b0f1231744008767264e4c7c3bf91dd2646486c0198c8d0eae424c76d8589248e34cc7ea902521ce3aa40ab815b067e04bc1578f05260236b47984c8d8efe1dac8c78fdb0f0232348cd53238efe1dac6b187330eae3f6c99187810066466e11f8d949a6713843b5854d09c6451c820919d2436477c69980331c3a117c78e8fcb1faa409c0ad919aa29f13843b5854d0eda41043bb875b0f121d944008c03030a1d9c99391cd242e45443ba8d2d229e1c14761930d058e1d5c7838733233a486c6998cf722a6116c22f8f1d2446470c3c04c038eee1dc426c8c031efe1b7492e87610eb6428c3c4934309b24c9c3b69041220215843ba858d1f6a39143ab815902b638a49334c038ee213643bb8fc10f024c9c9858c030dba428c6c291eb0a1e1dac8918787030a4a1c7ea8e1d0eda410488085610eea162c2c1858d1f6a1e2484a92b51d861a6c67682c5059a38a488d869521263a546818c98a2471dc436e84d923d636146018fc10f024c9c891906724fa31dc70d876c98ef1dac6c487810efe31dc91c823f23e6395481e8769189e0b32891c77126161b7426c91eb0ed636146c48c031f821e0499391230efe31dc91c823f03b23bd494787691e89448e3b886dd09b2300c8918ec323021c12891d3270eda49643328d9f05893b4e68a8edea4cf361c8fa9266a64f35b48614ff3a1f23fca601c771053e38643c08e398dc23ada6b2c7750a7234f48ef52dda0823a7a8e5d2330ac137f68ea909aa4c71ddc29c8e5b1f5a498a6b6c80104ee1dfc3b387791ada37f471491cb0eee485c0d2875b0f11472e13b877f0ece1de49788d6d0eda37f482e8e2925ae472c3ad8788a397141428390af239634b43ba87050a72486c314914d1a79430e3b08786982f305c717ce2f02f93e7668b8f9d218544161ef9104a2a70f5c1ef876b0efe03749399152a18736448208db09ff33fe486192dd15813cee1ef85069efb1e047be8f729f5f3ebc3bf4df9983e4162974c13d25d1441698f904524ed465e748850499eb467c76f52c9a53635ca66dccdb0ed945e66c88f951f9e36128f6cd91248a36c408a8d849e5b3cb4771927da4fa47b26cac77f03b236548bc82f12591487e6d1876c995f2da481090b31dae2ffc8b68d07261238fc8028d6725493eae9698d48999b28740b88a1aa2571dc4969912a98bf1d9c3bc4d359e0a389a974d2e91d7d370647688eb238a02743bb4ee192da25ac8cc8ee0a0d71e1c13b909e9ef739044038756a3e31cc490287569d931dcc3bb813903463e048558c691d9147067a191c0a52f4a5c3fc9084a52f) (ReplayFast.packedGroup 6 0x4c640728fbf1bc2492409d834d1aba3bfc3bf8f9f1a8a0dcc7224ef999f233f49029228a3c741f43b9833920d23e6c3b387790ee2478c90a8f810ed638a46c891491df234548634ef98ee641a47cd87710ece1de483e83391df23e0490a8e2919e941f63b08786a5f73e6c3b886dd234149263b98e071e0236443d2919f20fd4c2e3b887731c0e3c048a38cf521d63612691c73b0ee641a47cd87711bc233e467e8d232452414c985924926324bec83e917122de451c3478cd30a1e3f242824d238ee641a47cd87670ef21dc471492d723ae4854691916f20fe396470391490f4a1daa985c73b0ee641a47cd87711bc23adc3c08cf919fa48a4753905324924c643b58d8925f645c48b791470a1e16cc2828eff1f921dfc302823f2635391e3b88de120da1db267acd910f4a33d2722c7671d8a1de2834c17f030241a28e7c77319f233f46f092291d4e473a7cdcf9b0ec21e1a7cdcf9b0eb61e227cdcf9b0ee606043b387790352473471490e7069a0cfc3ad92051c8a3b6c68e873521261ddc77d8d911c8d3e6e902877303021d9c8e68e2919f233f43b68eb11f9e3be47cd4e459c820ce461452e58ece068c82f4e539bc241fa75bc7670ef23adc72992e51c8a1ddc7d5876c9c8b1db4722904126161dca972c7670ef23adc9698cfd1a024b947878e290eee307c90a4e539d6e1b9c3b3877919fa340471e8e531bc234743bb8cb90eae1e1c720876d030639149728e292429391668b904122aa1daa729ceb725a633f46808e3d20a641fc8eb876c9d6f3adc3b387789d6f1d9c75b87731ca638a4966875b0f11394e7298eb70ee61dc467e8d011c7a33e472281a319d604e486392291d3e33bc8b3876b1d660e348aa4e458eda1ddc3b88eb71ca639143b087869c8b1dcc0bf8cfd1a0238f467c83391f9e48a275bce530eda430c3b08eb70eb61e2275bc7671d6d394e3b88cfd1a0238f43b38e53030639146ca876d242e4abc8208e292105394e3b087869b2b06a43ad8788a30b39047c04f538db647b27d5cde11f5547b6969877323da4bca75bc7871d6e3d4c3bb8377208233f467c8779030648547148e9f22ce3acc0a4874d21013d4e8208cfd1a0238f46f092dd1ea638a43bc8183242d3ade0d481b30ef21ddc6f08f52a1074b743bb4d9b9b361db2736d0191cda420a96eccf919fa48a2704c7670ef205fc3c3833922053cde3b58cef0b96139c79b4ec58f1206a47624ceb8ee61d9c3bc817f02723e743b64e459c8a1ddc3b98fb71c8a1ddc0d1877302fe33f46808e3d19d61d6c704878899d71dcc3bb81391db634747ab81091b62364474f8e291fdd382636d87770ee605fc6148cb91c823ed477c910302123b22722c77302fe33f46808e3d1aba1cd436d8cb91c6e1d6c3c38e410f1239147da8e291c121db4975813d24914abe60f8cfd1a0238f48e48e290eb61d843c48787069a4c9c3b692af208233ac6144f539ea64b728f5d0571c5245e486351e38ee60ce48aa529793064cba6a4c98313153eae9698cfd1a0238f467c8fab1d4b475c83f4e8786721e1a83ccd791fda283c73e8ffb20f2403c6b491d315da40749978e87203e3b3487a8abf1d49342e11f8dc2a0b338a47a99058994b13648e590410ed9472e29c91cb258d457e601876d22be1e1c65287670ef132963e481850eea1dcc26c8e10a2bf307c8af4c038ece1de460f8c02a423451c3b692d3242235c46c88ca51a16352467e871b24aa140c94b4d719ae24c12601c76720bd49c685e9271212d453e36e87569b5b4b4c7ed90529ef71b747bd5211889e111c9828ca51f5539be3ba877724c639ba861c76d21861dc490886dd02b605643b884d91b0a47d47ba52118eda48446d681850ece453c7148e8f1805453e8208dad21861dc491986dd229e463c96f9145218e424c614876b25a61d843c0928709b23b6c9088dad030a430c3b39233214616443bb8e8f034a0b047ea834b23c638ca8a7cc03242236b48a7834d0eea0d2c1a490c30ee21b748209233034a4bcc8f587810ed63adc6c49321264e13643bf91011c66428c2828f990066076411f8f65237246146378d951a8a3f4406d92bd1ca5453e6d68185264e1d847ea52118eb61e22930c74724c2426a601d0c32466300a62cc7751e8231643c64dad8ec21e1a861d23321861d9c9ab87610eb620043c38dad0f124c9c9088131229e0694747876d1c52410462b909f1dba3f546f58fb51f9a3ac41a58c391d163b3c90d8505089e111c7e591f1264638849058757212635643bf8edb1dd6392261cd0410ed630dc993923307be1dfc9398c39191a1d5c84985951ca532363bf876b231e3f6c646811b1d59394e919875721263b6c8548f571ca6055488e4c578eda41043c3923302ae056c19e8c5707be454c3bf87811fb63a7c679875698af1e1c19e81570eda41049198ecf2436111c7e591f124161d5c849877f19e73b6c2ca91dd19e5484691990c326ae1d843ad87890ece3a5c8a74f2b9316269a861d0c31e5606143b08dac9e574c2c0c28f2b09c21dac2a684e3264e1d9c9088c57242e473485791511a5a45a43c09131053e1dfc8d7874f0e0945a63bb8edd22d2363436687050c4e3594317914c9dbb38743928fd498af4c2c0c29211264e38a462b8edd224a38743928fd49dbb0c643c086df26160614795855309c2))) (q (q (ReplayFast.packedGroup 6 0x327e82087750a723e9464f8fcb1e2d4ab67c38dc914363fd43ba8f431f22430c8208fb3237e4d345098e7f134a3d2460f8e1d24c6485c46e8cb71bde283c73e8ffb201e4ca46b491d319ae282c80c8ff11d9a48b45778f891ffe3f947fc8de9018602f47148ba91f6244ec7348fdb255a431c8778d7717fe327c3bb8e13257a48ac88a8f5ea57b37248878f65257e4af41cf9338a22b37247c3910f0e22430c7ed8c9f2082431c36d8a1b0eea3d247a18ff51f2223749948d69196e335c50590191fe23b3455f922d0a963c5c225844d089e111c78e92c5211e4454382902115d21d3466290b31bee2f4c934925a993f41043ba85391cb63e9496e87111e3a3c5a6bbcf871b921d9c7c893291ad232dc66b8a0b20323fc47668abf245a46fc9a68a131cfe26946f78a0f1cfa3fec80791d31f123ffc7f28ff91bc643245598ab11c7e07b49848d771fbe351464f8d51025e358c85b8d470eee177c74c52639b923bcc0d292631ce14ba63ba92e91a814b262c28f6ca30f41048c350bb8eda410478a920b0ace42ea7cbcf971a8d3d563b684472051461e26c8f5e9ed73e1c7b5515d81ca4572756c781053e3ab2887c7611789310e621910e9f2f16bc7cb4ff59b92280c8618a009fef3e1c6c18a131cfe3fdc8078f91134a3fb45078e7d1fea35a48e98f89217e3f947fc90cf1bb625d44c589a119ae282c80c90131d9a48b455f8de32192497c805908f230d46c68a384e109b246c26a4cdcd1a914d460789350a27337243c3834d22713e1e3b38a7a9b931d9c3bc4dd98eee29148ab8dd89ca32afc9168aef203a496e7348d6715ca496c7288aeb20363e2c5b58ba91b9e37245b68f631b263e1c7aa4fa39f463a7a664ccff19914b2e7fd900e9e5737948ff8a131cfe400450e8a0f1e863fb44ba8f2aa65f43c46ed8d0726123ccc99750d998f630d486c4fa98f023ea414b92ca9c871dcc3b880d71e0230b484c4e3389b238ca924d02f0b16492285dcc5f0ee9409e6a18d870e1a170c81352f1a5e24c9c3b94ff39fe62ffc8658f5d21761d7c7218b6925913b96772876d25e21dcc13b93210efd4bc677282770efe1db43b383390ef2307c86186dd25e249ac8578bf725aa45443ba92c3241a3a4481792daa4d73b9497883390ece1de460f82770efe1db485e8e29241a469c82550d1a1a2380a6efcd8321e2376c6f289a51fda285450790011fee403c73e8ff51ad2474c55e8ad315de2bac6fb8ddf201a3f947fc8de9253a49ac5ff901517422e7c805832d21ea3f7c80f8fe91af14c6e8368e9f1dbe1dac3c08d8926353b963b08786a43b0a4c90e4e3b9c763b9485053059f5649dc9824d9ba292136c2985305a5a64c12785cec31e15367e3b683df20824c9c62f8e291b3e3b3c6cd931f0cba4cd43c38183069a399c75e9344983330643b84c5f98be1d843c34c5f8ece1de462f87711d6e1e0460283191f363be43ae87270f12473414f8d9f18263eba77cc7670ef23be40d4875b0f113be63b38779180a3e6c77c87771802347478c83351ad93c666028c5f0ee23adc3c083191e32392a68ec7670ef23e6c602818320ae38a477c87771a3a1db49938d5d221a0d4c6f5877f1d760cdc1ef8f151902141c89a857519693c663b3877918be1dc47cd818320ae38a475b8f190f0134767cd90410ed9300662f87710ece1de40c18c05180204448a38eb70f020c6414f876d1c361dfc756876b07ae141277cc7670ef2060c82b8e291df23e6c820876c9e3336240238f191da5485668393091fcd301660287670ef130163b08787180a1ddc0c192151c521d849028f9b0eda41048498d1d20fb1e1c6148e411ad9301660287610f0d47363bc81830352485a602c767180a38a43bc8183239a1d6c3c44c059f364bac820876c9da73b4c8635313a62600cc3bf4c5f98be1d843c34fd19fa2428a62fcf9b0ec2317c6028e411adb060c3ad87891ada3ed2602d0c3243d41d68788ddb1bca47fc6ef8a13201a3f944d28fed141e40047fb900f1ff240846e6930f1fea35a47f39075180a3f7a7cdc77320d23e6c3b887670ef241f48f19205250e391c09e8e530eee068c8cf8e41067a3dec7ab8edb229d3d5e3c4834d0eee3d5c60b92a6a33f1de48aa919f1fdd394e3b992871c8e04f48348f9b0ee2478c9028de10e6a453c7209248a50f1dcc7cd87710ece41f4902833f250e1dac8a48fef0eee394c68b876c9fdf1de43b98fef1f0238a46c890c6a50f41f43b98eb7250e1e02723c77320d23e6c3b887670ef2478c9028d5d1a82391c3b591a10352068c3c487771ef64bec8814e478ee641a47cd87710ece1de48f192052292391c3bb92151c523a9c8638d1d1b2246148a751a1a0fa0d548f192050ee641a47cd87670ef21dc48d0877702724554720833d1ef6453c76d8f571d663aa49538c531c5d46867cd87710dba4682723cde1240a394c82991d70ed946863b990691f361dc48f192050e6a453c72091a122054c2e3b892490dba4c2a8f1d2050ee641f48f187771c8e0ce475b8781053e348c3b64e47a3c61ddc83e8773067241a47cd87671aba1e248e68e291c8e1dac67e91a91c0e3d2c3b990691f36478c3bb907d0ece1e248e68e291c8e1dac75b92870f0133f6902877320d23e6c8f1877720fa1d9c3c491cd1c52391c3b5876d067233f467c87712452) (ReplayFast.packedGroup 6 0x4b5c883926b188a4d3c79a8d411de240c46ae85bb1e3949ae82b8fd5212e2fdc73983a724d60a6c1655107a17a11748835201872a321418c87811f9e0f7c900924d1d3d48067e7904aa3df0f7c6f59339217a481c8f790310ed616ec86180dd217a39947788f1d1aba4d3c8d4505b9fa21e2418c8781072a41a49668f1925ea3f3c71481130ec244e47da926d0efe42f46e4905b07be18ac8938e65206241247a68c450b7632049004fd1872a3f443ba90692186449c7a68c9d22421dfc3ae8cc5998a481a64ec6df25693f463af8c850b5e0c643c083951fa2327476191210c4e1dfc3ae90c306321e041878c85072a3cfc79a92071bd638747a691b301ae449c6ee8fa71eda421c227844d089613d471e90fd204638a482c9057058e473486d4fd19f9e1d7479f4c9d8dbe4ad2642cc850eb61e22642c761190a4ce43bb8faf06ee0e5436f8c9d0ee23a443c08313262e307c653876b1fa249049198e329fa31dc43bb8773230e13647e892be993b321499c8777072a3272642cc850eee3ebc1bb83950dbe434479f8e971d1e3ff4903905b18120ed43bf8c6f0e0a448486c50d1872a1dcc60f8dc8990b1ddc7d78377072a32148688ffd0ee6307c6e4d3271fa93ff679f8e8f057a3f52642c777072a1b7c99c8c850ee63cfc74b8ffd0ee23a443c0931702824b0a7fec7771f5e0ddc7fe4c85a6721ddc7d78377190a48cc7fe8e338eee3ebc1bb86df0ee238e426c8e330f0237248514c858eee3ebc1bb86df190a47943b88e39230e1e048518dc9a57e041498b51e58eee0e5464e4c858eee0e5426c8c9d0ee136a63ba8a1b1e8636a2921d2431a2e408a6d3d2f524da369a6d4d0b324d132767a68c9d183e395c3ad874d0f123ebc6d490c32101418e7ed90592556431c3b591fb20c532766c89041193931f663e8c849d231b9c748875b0f1149060a080db1e013a463b08e911e7e42bc714926f24823a1c96992f31b22469c8f25241a1863a4674887750ee6136496986e12532490290ad0f5201539465ff90caa21f443c7284f879f0e48526cfcd9f1b9136566ca8dc8a0fb41f46e44caf9f0e32ba6efcf871bbd3fce8878ff2a0f33e1c83c50759f0e41d2762cec51b9147ae3b391eaa4df1d9c93752e5a5ca37228e4c767239148469088dc89bf31d9c6fc8dc8a187430c6e44e978ece3a5a835d06b1b912fe65fc8dc89d933b246e44c2f985e372271fcf871c7d317662e8dc89cf73e1c73d4fe79f0e3f9a91dcf87247532c66e4876719614c467c39310a1cf1d9c8735155a2aa37227dbc7671f6d3b5e7c38ed6a6af4d5c6e44f198ece439a60fcc1f1b91427e84f8dc89c633e1c71852699f0e49a28b9cf8722e54b363b392cc9d9b3e1c7664ed9a21e3b62959cf87256549467c39250a2d745ac6e44f799f0e3de268ec76723914b5e96b8dc89d1f1d9c7474d7f9afe3722779cef31b91468e8d18dc8a04b40946e450059f0e4012865d10f21953f8e7c38fe2a0173e1c80550b78ece42da857c767215d36766ce8dc8980306b46e44faf834a3722609c1311b9147360978dc89df307246e44f9b81863722602c0bd1b9136866d08dc89d6f071c6e45345835e3722733c1c31b914bd60d48dc8a0bf1d9c82f50578ece415a99fd2d3267e140c6c24e918ece372474887731f6e1d847438d7f22aa045497a876a9d233a44383921f9b92430c90f4e918ece35a48e48e290eda41049795151a5e23ed2920cdc90eda41048808f5f1eca1d6c92052d59c823a1c6d15283a1e2374c9418d7c97ef35dc7ea526b9a8249ac3b583d917ee304478091470a092fde3b98e071cca051c815526b8ee646a48f4915d1a8939c619d87869aa30cfc3c3525b867a1e1a662c3530f0d4ce61a487869aef0d2c3c3534f84da1e1a936c34d0f0d4af617887869a370bbc3c34d699b92060c3c34f3f9e7e3722994c3350f0d376e1b287869fcb09cc3c34f61a3aa3d8286bcedb21ad480662f92009acb35943bb4e3b9c761dc298ed31d0ee5333e3ad87889cdf39bc3b95255a4aa333a686cd0d20954aa6954876ca05340a43b65101a2023e9272eccfb1cb936f676d8dbca30f461c3b94c2398e6308a7acd0f11eb13f868878fe09fff3e1c7ff8fe4a01b3e1c8068fe49cef3e1c73b8fe4a17f3e1c85f8fe49ba7374c6ed50cfa19e376a878d0f11bb54b2e7c392caa3173e1c8c550ed9f0e43b2951cf87254549ce939876c9c731dc49698e38a01f04d40994f5b9eb63722803c4f7200d3fee6e48777034a0dfc04f90a8993f3e1c70e8c9f0eee291450d87751e863e448208fb3237e4d345098e7f134a3d2446e8cb71bde283c73e8ffb201e498c7d8913b13624ca466b8d691416474c80c8ff11d9a2afc68d8f5f257a2ffc936876516d1346e7c38a1b0eea3d247a18f9111ba26c49948d69196e335c50590191fe23b3455f90411f6646fc9a68a131cfe26946f78a0f1cfa3fec80791d30ed630dc70e8c9f0eee29149318fb122762b2c3bf91472132346c95e8bff0eca2da49364d1b9f0e443c50d87751e863e448208fb3237e4d345098e7f134a3d2446e8cb71bde283c73e8ffb201e4ca46b491d319ae282c80c8ff11d9a48b45778abf1c3a327c5228f891ffe3f947fc926324563c5c388844f1f963c7484790931a364d3c57090a915d20e441cf8df717a61d947ae8caf2195)) (q (ReplayFast.packedGroup 6 0x472c8a381150dba428a930c7731d0e49840c58e071e021e948a38d390ed5498677991cb23de49849499147022a428c82a87451bf94a4e77987731d0e39947808e591822422c9498edb0f120e64772921d18922fdc6a052619de61dcc74391ef24c24c6472c908b1db64b7c1cc52618ee63a1c8e59147022a428c9308745228a422c8d2876aa397417c82c8ef3239649bc3b98e87194a451c91292611ee245143ba876b25ea1e943c48e070e5a40bc84552258ee647bc0c5818f1c0e0e643d2918f228a1daa7b8d14724c245143b580dd0f4a428c7b89224994b49bc3b98e872396417c779905923de4c647808e590316422c76d92df073149be8e5926f194a1dd2937d1cb24de40b43b591ef2212362496992e51d5a1dfa972d05f25ea1e249728c5f1de641643968cc924154426937904120b242843aa9050a05b45242749054a4df41048e5905f1de64164937877525ca1364930914520a21dac9698f7507be44c43bf5261a4c21d54298526f89b244028e5d05f1de641648f78771190a472c97a926f0eea40b429c9101211644243a39050a05b472c3b88c8520b247bc3b9902d0ed63f0485e92189f83417c97a87751f821dc4642905923de3f541ce8399231e41448848eaea3971d6c3c44fc19c823a1c72d4c85a0823f3c743877299df33bc828502d8ee230dc81650899c52398c82b83a7059547be8f7875b0f114c1e9839088a3df47bc3b98c8520821b7c7e08775239613643b883190f02471c67d8cff1aaa3e8c7148e631a5a3bf43bf92b91e4934b671487731a5a307c90b4d2d9de63ebc69651c7a38e1d945b451c79f82286c8f78a01190a4714878877518fe1dcc82091cb09b226c48ff8a131cfe138c3b88315237e26947f68a0f1cfa4b2c18c8af50f02471c89d8e5b0e0e48dc7a18e69264e2ea41ca86df1c7a3bcc7d78a431a5a4a8c77e91d30efe2b2c82689831e9a4cbc98490131e663b348599173245a2afc6bc8aef203e407487a900b1ace2bac7f08d7319be4a6c8ce91df1a6240527f0cfe10eb63d7271ed1ef0ee63f043ba8c851cb61c1c82091cb09b21dc418c87810a720e5436f8c1f242e4d4c7148f171d3e3414225844f089a140c71e92c51e061c142d5862719793f068f78773264e0e543b08fb59ad23ed26e4cd6924da37228f7d1ef0ee23f043ba9069072a1d848a8875b0f113f061ca87611e7e3f049a9930a9f8332148f787711f821e0436f8e1f214614643b08f3f1bae1dac1ca85af1c5a1e2498b9318a6170e5464291ef0ec23cfc70f91010dbe428c98591551cce3db422b8504a61740bc2c5930a9c5b32148f787711f821e0436f8e1f2146146471691010ec23cfc6eb876b06260c341ca92d70b5e16143c4930b21264c5c99c8ca90efd4ce679f876b03b2481c99c8d45186242447e593131d9d4c5e79f839501b632a498b877f2672481a733cfc10f0247bc64287710dbe387c85185190ec23cfc8aa8dd70ed60e547b68e6701b632a498b877f1e6a37aa733cc8523de1dc47e087810dbe387c85191010ec23cfc6eb876b072a399403680771cce16443a3872d212648bc3c48e2925e234d2733d1ef190a1b7c7e087811bae1dac1ca87611e7e387c8808e6500ee01b46c287d91cce421c6f0931f0efe1d943ad8789047e3cd465d50879f96424a733ce2923aa399c82b4e1f8ec23cfc8aa91ef0ee232141ca914709b239649a98e1f09ea16ac8434e1f872a47bc3b887611e7e469c9a984dd22aa321436f8d751c3e349428c873325ce38ea9a9ce1d240e3f543bf90bd07be4d4a973c4d9228e396497393250dd6339c38252e7a5ce446496b8f169c3f47bc3b884d90ec23cfc1ca91471cb2469c26e9155190a1b7c70a8e1f1a9a338c8428ce925cd338e70e871f1faa4bc43c44d4d8ee2137470f84d9228e3964850915f1b1a422470e844d0896481c7ea877f217a3534671515fa5ae161476f4e678ee2399c779930b205e062c72f4e679cce457a8aad1ef190a1dc436f8fc10f02375c3b5839520d2455485185191ac2036c65493170efe1d846624d619f821e046429155072a44048348c5f26323c040b6813b20ae4c5c714931f0efe1d846625155a0d2317c8f78c850ee21b7c7e087811bae1dac6ba87d9072a451c26c84dd234e3e546ee8f0122aa01b403b816d0276415c98b8e291ac24c7c71d8d471f2e1dfc3c48cc524aa0f4c96d85710b5616b481d8e95217a198c37592d119753f0664291ef0ee21b7c1ca8fc11c72451c8958fab25a641a48bc8f0102da05c482b8e291ae24c7c6f9512ba3de32143b8912b09f21b7c96990a10a1e145c90887890b5e4ad438f908d0c5e189c2258c58a4230e548f78771190a3f0471c912b25e2307c982c4f9228e377478093051faa484496b8d1ea60b38749468f03089e4b5c98251ef983e47ba8b9d32d237e45cc5ff4fd79c7e3f5a8f7c76123de1dfc8618f351fa21e241ca91ef0efe481c99c8f4d212e035c7398d771f9e3c047328c11186230b482d8765187a0e547e783190f020c3c1498cbb2556418c1028201022e424282dd05b0eea0c643c091a91a821dac6ac83d7248638d499b4e73a40e35dc7148e6320ae0e9c8618f3505963c047328e7305363c9a8f7c39520b61dd47e8878906321e041878c8507be18ac8f78f4d01ae37748618f011cca30449008e291cc6) (ReplayFast.packedGroup 6 0x6247038f010f4a40ac3b58e570ee2452491152df87324b8496f8fbca34f1d8479f8e8707be469c282525987be1d8492c87731d0e3cfc72191a70a09390e3308e6307be412a94ac7731d623c02712ceb11afd41a63ba8c5f20d204e46a18e25252942263b08c1f100242248f78e430ee213647408d8f1b09390e84490c31c86475c6b28e15244234e42c591869c2b390c714905723de38549639147213206348448dff264e3f5470e90c325ae39bc6ff90891b92333a963ce431bfe422486191d7258e1dd46e48e049acb390c7148dff21124c9c84b90110ed63f5470e88012186415c96b905d253e475c8ea8d6523ee4b1c282850b1c361d0c3ba83d30efe3d6c8e491310f12426c6fd92b519c233b43c64d65a64e37fc8f784e3221606346b28dc90f121cb495a909b262a382c95e877e98a34d3c5fb8fd50f1231446a792b4a11320043b98e431bfe42248c7829f05261e047718f35269e1dfc9588f950ed53b8e3c087731c52415c7318fd51dc6384497a83a70eea0b1c76192b71f2b44448d487711f2a3a4a95bc78120ba4a7c3b592b71b893b8e3ad8788a113390c714905723de37fc1cc818f1002416461992d71cc638548448f350efe0f7c9a791ef07321dcc82b8ee325e2487497a83a30ee21dd416491111d861dac7588fd90e0a396469d4ee39e6a1dfc7f2934f07321dcc82b8789256a3b0c31582c91dc6410c7d48c631842325486b8dbd22b244fc1c58c7921be36d2844ce631c523f5484482c50f123b0c95a502ba12e37ac8154e439bfe1d6c3c48e430ee64c9c7da87751f4a396c8a887711bfe3f3c3a992dd264e3ed43ba85391faa387478b87111e39390e6ff8e1122a21dc48f7921d1f9e430c888876b07ae390c85e904a9c8747bc6ff91510ee23f3c861921d1c2244443b592ab0f020a7c1cc83731db64d5470a83d71c8637ac7da8d450eea037c6ee8fc71fb2309484c4e11a69e2fda828c77309c63c8a8a8d1510eb61e228a8cdff23de454497887751faa37ac5fb8e1d20a238448808d39243a1d448a292490ed646a4732915d01b635141b983991c324b7c73c90531b164b22828cdff228e34e498c85230ea2414270acdff1c2a1dc47e7915f1c9e30dc8e593271faa422466751cb9bfe38543b8915f23de472c90e875b0f11393e6c48dff1c2a1dc47e7918f22be0a4c8288e29242e41fc02391cb21864c9c98e8fd51c3a393c6e48cce9c9f393c82e929f0f021dd4751910109f23d0427b84f51cd6189c7b051cb8ee644449a78bf70eb61e228afc76b1bfe38543b88fcf22be472c08890111cb239947808c1121160a4c970829b1c524b5c6a09217269e2fdc0c58f92a117362470a8771239604446ff90111e0239647e791ef07323b6c0c9908b25ae1d44828515f8ed637fc6c48e150ee23f3c8f7915f26263b7c83f8e2920b2463c3a3921702220e640c78e5f20223962989cd891bfe38543b88fcf22be1dac1eb93130b2616446f0829f05264b8414d87811c52416479b8cd9022240447328f0118223504881934f17ee1dd47ea878923b6314474e86cd25720b1a6f0c5910b2637846c48dff1c2a1dc47e7915f07ae4c4c8f78399207238a482c92a1022240447328f0118224b346608d5925da42f479a934f0efe318c95885c5244d4b3680887731c5247bc6ff83990b16164c6ad8c631d8620043ad87050f1234ec96691db0ee9318e16282c91fca318a81ccdff1b1238543b88fcf0ea2414270acd891bfe38547e7811920b21d448284e159b1237fc70a8d911f2a40e270acd891c2a1d448284e159b12488436e8d8920b234e42c59187218614649898dff2306375c26e8f951c2a1dac65f829f05261e048d49103269e4c143ba4cbf9a72162c8c3807700da4174714932b1bfe47bc1cc92ed217a3cd49a7877f23520f7c65f8c6720e63c2c81a52219a72457c6ff91ef1dbe41fc7149059231e1d1c3a990570732368c3aa818f2186488496153139bfe4c4c3b88c0f1b223e5481cc7710dba3612989ce631da23f3c828511181ba44428acd1a922b2350260ec76b183a4834282877f262640e2607ce63181e41428fad0bd1b22412a7f1c8dd1fc54cb63b88ba1173e4cb48b686ef09ba1b6406d919723ea36128d5ccb719ae282c80c8ff11d9a2b2c3bf91ab23a22ae45ff8acf265a45b45758e2b1a0e4c247eb4cef9a2e33ba718cf8921e23cac73b8de512ea262c4d38fed141e39f49658ff9204238c485990789bff37fc3b08e86a0f341e45ff8d0722d93b5e8788de512ea262c4d38fed141e39f49518cb719ae282c80c90131d9a2afc3b590212166474c7348c5d1dae2ffc8b68d07261247a47c691ab1ace377a752cea520a537fe3b08e411cb61dd46ff875b0f11366e7e290989bff3a1c3b99041265239046b491ef24da4bd46ff8da31b3642043b591471b4e485c7148771071a1d6c61b8df11c1944fe3b9813d1e01366e7208e871e4534e669c86dd09b2366c3b591ef0a62428c9698e191f4244fa69cd1cb1a72451c08a86dd214534e63b98e871cb234e49498e6524c2415c7148e090eea3c443c4837520aa46a43b591450eaa366a82ac789269e2fda704d2930ee63a1c7328e090dba366c3b591a906ea1d6c3c452938ee63a1c9309057263238a48f792df073134e63b98e8723de3a443c08d391e02064c14f83989a73)))) (q (q (q (ReplayFast.packedGroup 6 0x42b4786931a999b430c3b891ef0dba4b0c6668ff5135e48f46c18a131cfe3e247ff8ca70ed6260c6a2933d23324904984813b063e434c7c887771486433c3ba8d81134a47148c58f49232e3fb48108fe9200a3fe471f8a0f252e47f473e8ecd254648b46b391d315de2bac6f48df71fe62e7c61a8f4f201e0e947cd9056a47b265c707923ca4bb430c88887710ec23cfc36e92c3194e1dac8448fd5228e036c3d2902b24ba3a4c8c18d631f321e0460e87d703b2349e8c8910318aa1dd48cb920d24e63952605d0c322221dc43b08f3f20d61b7496190891faa387495e8deb181640ce653876b20661dc436e8d271a4234946b18d45248204ec3bb92db0eea14643998e3b223e16ac9734c0b8ec2302c3ba91390eb61e22605c76120d647bc8888ca70ed63cfc8618e6511ba01dc3b886dd258630448ba90891faa33347fa89af1b06284c73f8f891ffe4af46f5898317a63d247a191971ba63e441ef8975134a2b2c4c58fed1342283c66b8e7d14164b2c80c8ff921da474c6f48c0b1a8a49049848777148644f471f91c51d9a359c802922d15d643e45778df71bea43dc6e78f8b16de364c76c8ff31ec63d74865876525493fce8f78bd307be2b2c87c8df51b9e43dc7c58b6f1b263b645d48ff2981742243b08f3f21863f548888ca70ed61dc436e92c31cca30448cb83df181649cc9598c3320ae38a49798781047e076472a8d9918c1302e93987711c3a3e6c6058c0720ae3bcc85c933f0f023aac0ec8ec123214ace636876122221dc4835919707be2b2c8448f3f1faa430c8f786dd25863d0c7a48ca70ed6399446e8077182245d466689af17524af44c18ff517a61d943ad8b690f123d745fb8c5d22da432c94292b317fd44463b0906b257a422479f8deb1faa430c7e78c13239a44448178e132366358c712877523b63ac43ad90c31cca1dac03b8d630f123ebc74792e306fa38a48388c37263e321c84c876b186e4274979927317f138968618e25205f47343b092950eea44e43ad8788a52b1ddc88887611e7e3f3c8448fd51c3a430c94a8eb1205e05c47329307231e3b448db8fdb1b0e3f2c7148781266e3db411f83d70b5e493a983c7611e7e430c94a8eb11cca30448448fd502e233348178f431e921ddc8888fcf23de4c1c84990c726563c0c2c485ab185234141eb83d30ed601dc8274bf997f21e02781c77723de424c99590c70ec23d0c7a490891e7e3f5470e8f031eda13dc27a8f1d1ab2413e8ba8777238a290c8358ba9257a3cfc4c18ff517a61d943ad8b690f123d745fb90cb1a82436c3c08af525e643bc82789b111ba38c286dc23f1dd94c1e3b090891e7e3f54861929502e240bc8888e1d1bd638a4731929f20ba4b5c98392171eda13dc27a916121b63c7471382c70f023b0c95c8cf1259e17246c651118ec2430c79f9205252a40bc88887771f5a4b5c8e7511198be1dd46ae876121123cfc6f590c32366358c8ed876b222238443ad8788a49f1e24927876aa0a71d042c89052a5ef4bdc83f4f018ee6461c29c875b0eea44e43c450898ec23cd28f7d1ef21121ddc780877125aa1dc47488781053e4d543ad87889e033c043bf876121121ddc8f791b91d221e0496a8f35047e0a7c8988c2f19624aea96ac76125a946e68dc876126523a1c780877f1e6a32148448c1f20f63d94687875b0f11343e3bb8faf1a1d46e6743876516d246e43c089b11e022b2c3bf87611306395c68d92bd183e481c3ad87891b924ab272bc7611e021dfc79a8c1f212d3a1e3b087731e7e42243bb8e871cae46e43c08f010efe1d9479a909f1bd64af46a292c119561b6c14d92e11c524a5462892f8a5c342243bb87611e021dfc79a8e87213e4af479f8deb1c2632148f792e11d6242628dcd1b9190b1d848208c851e7e1dca8dcc7611e021dfc79a823f053e32c4844877723de46e48258d69185e3a1c9948773247e451c27091b10ed63be40238e4b1a3631f475d523f8ec23c043bf91ef053e3cd411f8cb1209630bc7438e41247d46e614f87611e021dfc79a90890eee47bc1eb91b90ed6346c95e80471832384c7258cab1ee6451c720923e9ad33c043bf823f053e1d8479a82c519621a7c8254cb19c52398c1624f01a1121ddc78087611c36138c65887751ad234746cf875b0f1132c660f8f0107be141c8208cb1215e38a47aa90bb20f542be84487771e024c9c85793150f12200495a4cb1a1121ddc78083df0a0e32c47ba8e290aea40a27bad089148a1ddc4c18f0107be3dd44d892591fea23747a48dd31e56462c3b891571e863e444d28cb71bde283c66b8a0b20064a8c8e989751316286c6ec8ecd245a2bbc3b0904126a63e246c18a13201a3fe46f485071c36430c5b491ef196238a43ad8f550f1242ec9aa9081053e44543c04f01a1121ddc3b091ef0ee63a1c78087711d221e0414f93550eb61e22780cf011f6e1d843b98f3f1d0e42243bb8e57234e1dd46bf8139220604248ec8ec92055469e84487770ee61d8479f8f0120ae38a48d38e8707be47bc906931f1a1a4a546ae910b028606441cc829b19ba38446a04f019f6e1dcc3b08f3f1d0e4964844877723de3adc90691471e02050c0c48399053e0a4c14d87811a821b6c6284fb78ee6469c3b08f3f1d0e42243bb83df23de3edc82f90590eea41148258ecf217a49c46f592df06f6) (ReplayFast.packedGroup 6 0x26c460f875b0f123cd48ee8ff51f122f4c7ae90cb1cd22da48b68d4517fe358c7078d83142638dc77691950622480c6e98f2b1bca3ffc4d28fed141e324c8c78fdb1876342c57b8f7d250a352c3b58dcd261e476c4c592cb0eea28747fc925124da04f47f48dc71d7d324e78c8e3723de307c8888e410eb61e243b08f3523ba496c6a28d631d6e1dc47148c291db6324c3b58d1723b64aac5fe877524da383470182bb1921324e3b88311008e07647b98c93192e41c415d82369c6f47bc60f91111c821d6c3c487611e6a477492d8d451d6e1dc48618d511c521e047ed914318521dac76d80dd1c6e045c64390711e0a3c1c9a08db09c6f1dc48f787811fb638a48a1876b01ba44447208c291db63adc3b0925b1aa2307c3ad87891e6a477471b87771c26426477d90a91f8a35dc7754e378ee247bc3c08fdb1c52450c3b580dd222239046148af517522f4c3ad8f5d21961d8492d878922da2ffc60f87651e6a47746a28eb7239a23746028f9b136239a47fa8b691002471471b8d9b14863dac7a48d7d0eea0a9c9368c8e9ed743c4707898320424a5c7b54d9b8ee2384c2ca8d9a9ed7383c6c18a131f1243c47958fff204237346f289a51fda283c98792cb1ff23f9c7b58fdf15c2088c56f4f19a22247bc3b0925b17521d9446e8e291362307c3ad87891e6a47747fa8f8917a63d748658e6916d23a5c78c877714861dd450d91c51e9242fc878902118fe373492b91ff134e284c7f68e7f141e462c73e8ff92546355c8b68d4517fe383c4d08cd7141640648098ecd18d63f6c677876b23ce2bd47b58adf1916325c78451e78ee20c448f34d57a3de44443ad8789183e3a5c52187711e32286c3b28ff513621dd43bb91c521e231fc46e8f492042373492b89a71fda283c73e92a31f1242fc8ff8a131cfe462c7fc905f1802430c3b0925b1aa22ea46028f9b1c522f4c7ae90cb1cd23cd45b48d572332341c06b89a119ae282c80c90131d9a48b48d58eed1e8e30b407b8f9d1e524bac98f8acb1bc62ffc89d898321f63b5a8d5d1ef222239043ad8789183e3a5c52187711e32286c3b28ff513621dd43bb91c521e231fc8ff8a131cfe462c46e8f492042373492b89a71fda283c73e92a323a6341c4d08cd7141640648098ecd245a2bbc55f91991f1242fc7fc8de920be430c3b0925b1aa22ea47148bd31eba432c7348f3516d220043c08af51fb633bc71b901d268e1dac9849009203e43d480590c917fe2e7c1d48c5b130647a48d58d5b242530ee61d8c3f1882370a7d9cfdb25a61d5c850d053214144468f7876122221dcc8208fb313063fd47c4908917a6307c6f59097257a2ea48e08f9120d61dc44d78e390dba48247808da3230e13648ff8af723021ddc52290a30a16284c5d088dd0eb63c4c80687650e961cfc94487891eba26945b4907d1cfe39a48658fed0eea462c5ff8a0f1e923b547fc8e7d1ba6358c69f8d4515c24c247b58d7b252d41ae3b0906b22721d6c3c4506b8ec2307c888877320d640443b590411f664c7489d91cd1826422484b8ba9257a3f5470e8deb13063fd43ba9295242e38a46028c371c7e3d7c7918e1b1daa14147d28e5d1eca1c446b1877719ba3e0c8fd8e1317ee42ac6348c9f223a046c9798ecb1f4138fe46e91ef0ed61dcc8208c370eea3d2450d8fb3237e47047fa8bd3228e13644d88e3f24563c5c3888fcb089e111c6db8f832126423c8b38777148a384c84c90a9191235143b2875b26122da47ae8fe71ca138fe7fa8f91134a32dc6f78a0f1cfa335c505901921da3fc47668abf269a284c73f92cb23a63e2473b8ff917a63d9429c87650eb62da43c48f5d1cd23194865930917fe38fc86452958eea1dcc931875b0f1141ae3b09089183e3f5470e91110ee641ac3ba905f24c61d6c3c4506b8ec244e43ad8788a22344443ad8788a2231d848448f3f222241ac82f8fb51d2e300494a8774a0d744443b08ba921123cfc4c18ff51f1247bc5e98771135e1b746eb876b20d601b403b88dd22ea44f43bb8a43238a35d493c90f11b0637947958a13134a462c7ff8fed1ff2283c3ad87891eba3ed45fb90cb0eea286c8d48f491e8639f481090b325464a5c6bc91fd23a6407c76690f5157e402c3b28b6921b643243c08bff1d26137489d4c5b96d20b3486d90c918b544f674b875b0f1141ae3b091111e7e41ac3bb8e970eb61e22835c76511ba1dc493c876120d647148888ba921124af45b4875b1fea26bc4c190f11bca26947f68a0f1e563e246c18a131ffe1dc48f786dd1bae1dac79f8bd30f123d747da8e691d2e432c3ba8a1b14863d247a1932d1cfa462c810897517fe4a8c7fc92572166474c89e8d791d9a407c55f9215219144463b090891e7e3f5486191110ee2329c36e876b258648f48a380db0f4a40ac92e8e932306358c6458781183a08fc0ec8d27207948f63b090891e7e37ac83592bd218644443b886dd258648f4653876b1faa387498c8e651816304403b917511ba40cc6668db318da1dd26d9c76122721d6c3c44c6d9912322c6438c6d0ec23cfc86190891bd641ac95e8fd51c3a4c64653876b1cca40cc03b8771232e05c493983df1b661d6c3c48faf25c641c26d9cc110ee21d8483592bd21123cfc6f58fd523de1ddc6d9814f02a24374874933b047e076472a8c55235236ec8c882a71962)) (q (ReplayFast.packedGroup 6 0x368c861876124b635449a28e29183e1d6c3c48f3523ba20043ba926d25ea39dc3bb8e970272367475f91ed25221e041be837f047e351461d90f31bcd39de3ad87890eea4bd49a28e291e3220046018e771a2e375c26d9149228a4aac08d8119231e1e047d0823f1e5939de78c91ef222239043ad87890eea4bd4601876124da368c8618d51183e1dac73b811b022a45f47828e031db630a48c78fdb1f4145f6036917c9cef1dac50e91ef222239043b28ff51f124d1446e877518be4a0c60f87610eb61e244c18de51e3249e49a68a131cfe39dc4d291c51e6a2ea497a8da32186496c6a88e2923ba2f4c7ae90cb1cd22da440089af1f663fb43c08a0f21b608fc73e8d7d18764b2c8108d4123d23fe494b927f22da35148768fe917fe37548fe8ecca68b1d6c3c48c1f268a1dd497a9056a68b3c648888e411b464d144008dd71e3247bc8888e410eb61e2460f8e8f0eee49e48e28a430ec2496c9a289af1e921d9479a91b718522f4c7ae90cb1cd23fd45b488010ed62ea485092d30f02260c790806d24fe4cb446e8fe717fd428685091d725ed4d167a491ef222239043b087651e6a46dc6148f191fea3e245e9875b1eba432c3c48e6916d2307c90b93451f5e4bd46008da123461ddc5218a1b1aa2496c86191c524f237e485f8ba9130643c460981150232476c7a18de50ed63c7c8cb8975269a2694799927307b60f7c1e9898b1426331c8598e7f141e3a848c58e7d14163fe4951901920263b3486491d117fe2e845cf86fb0dfa49d41d2823f1ba21e041008e991b2240da8e8cabf23a637a47348b6923a2310c8f450c9957e43c46f2934d142639fc8c591d31f1242fc7fc916d17fe432480590f511ba39d278cd1ef183e4444720875b0f121d843b28f3523ba3fd47c48bd31eba432c7348b690ee226c478c9217236e4d147d792f518023684614877714861dd450d8d5124b6468c8e28f491bf242fc5d4898321e2304c7a18f2b1bca476c4ba918b13163fe44d38fed141e39f495191d31e3e3ccc8598ea1141640648098ecd157e46645ff90c91fc6383c6838d44a333485c7d78a4325ea286c7fa89b10eee471487889831bca1dd47a189751316269c7f68a0f1cfa4a8c795918b17524d1479a8b9f22da49d446e91989e3f49fc7ef8f051e3d3c664d8877123de307c8888e410eb61e243b087651e6a47747fa8f8917a63d748658e6916d238a47cd8c0511ba2ea478c8773208236847918f491cb63dbc91590471ba61ddc5228f650a76451c63f9157216e47fc4d291cd1306284c7f68f4320a23a24795900d141e25d465b913b0ed6462c4c58cd717fe30dc7fc8a0b20064a8c8e9930918ca31d473892bd1d7a4264929926d26a24a1450d8abd204237646d48ecd21914c2646e8dd31362260c795918b0ee24c247c38fdd1c2e3704809920b1e523b3456592809e47444472091ef0eb61e2478c8da10ee6410471487710ec23cd460f877524da3af47919081228e13847738ec70ed630dc8df8c2b2602312c6068db921c642c28dfca1d23de444472087651fea26c446e877518be4a0c60f87610eb61e2493689831bca1dc479a8ebd1e3241448df89a51fda283c73e91c112ea262c4d08cd7141640648768f891e5639dc9658ff90ee641048408f651b422ea471491dd17a63d748658e6916d2351464782a71afa3fc47668c6b1fb63a7c614858f18c936863b990411b413c665d491ef222239043b288dd180a3e6c71489b1183e1d6c3c487611e6a47745e98f5d219639a47fa8b6924b63c6411f823d0f022bd47ed9143185238dc7d78d95180245ac3bb8a430eea286c7ef9283238a3d247998c7f1eb247fc92b8a13134e39fc7f6918b141e39f4951919922da35147b58bfea3333fd47c48faf148642fc7fc91d31bd21ddc8e2823d18023f7c11f8af513621dc47348f3516d2466468390cd2012335c80f8a0b202e43d4809900b1d9a359c9168abf15de4a74575901d17fe2e7c1d28dd1040e260c5658cae9c6f47bc8888e410eca3c6411f87811fb630a476d8e2922861dac57a82bf047a1dc486187611aa223746028f9b13623fd47c48bd30eb63d7486587891cd22da460f905f1c06260c8e68e3724da35dc7ef91991a0e458c3ba8a1b250a47a48678f331f22360c9a387351e924cbc7958975216626945098fe31fe23ffc4c58ea11fda3b345058a0f1ace400c96590ed1ff2474c9168abf219237a45778aeb221e40745708adf044a3ca480a92a515960f7c82292129e331dc48f791111c821d9486187611aa238a479a875b0f12307c78c8eb71ac6035c61d8e6d059a0a9c78291e9028e1dac7ce92ab1dda1e02736d1ef222239043b28ff513621dc46b18d071b06284c78c898323323e444d28fed141e40043b08d511d6e30ec94290f112ea262c4d08cd71416400c9658e6d21da474c7c48fff1ff2430c46e8bd30eb63d7486587891cd23cd460f918f057630a476d91631c061ccc936877514363d248ed8ff10ed64c2476691e91fc648b455f829118b62bbc8da4c3b8eb61e243b287611aee0aac61d8e03231e3b6c6144eed87ae345c8f791111c821d6c3c487610eca3cd477690c31aa238a460f8c3b1a16051c6d88eb923b63b3c7e58c291d4e3b6c399917e9d731dd49368eb89ac71dc478c89831d6e44448f7876124b635445d4876511ba) (ReplayFast.packedGroup 6 0x2ea41ef8f0f1e923d0c5e989831e7e451c7798fd30a0e13e427a88dd220a374c6808cf91aba385c7c1902121663e147208d292632399472c8f671d1644ec3ad92eb1da63c548fa8fad19ba3d74522844b17ee450486591a917fe1dac26d8d2f13623de27c2cc5f1436260c7a1897513163e147c889a71bde283c73e8d0119f23e0c902850722c23e245e987650eb647c46148b690f123d74661912d1db61cd468c90cb0ee226c46af8a4524d2376457091631e5642fc9518ecd22da462c8e9922d1ace2ffc7fc8de915da4a72779c3df1e1e3bcc8968d2923de31cc882920518513bce8618f0f1e7e47bc36583df0a0e3bcc8f891049de71b2c3ad87891f5e3bcc8a38e4119aa396431a8d369e1f3cfc71491dd20ae1dfc90683df1e1e34a47e591a322593c3e78790eb23aa398c8ee877f1e7e48341ef92d71c52415c94f905d23ae3f2c3ad8801204a468c8b58507200e1e2489684f51f5e34ac3bb92ef217a3bbc22e8d550a8e41dc88390a51aa232b478286291c4e33c2787d1dd0efe0f7c79f8e2920ae41748eb85070eb61e247d787771f961d0478787331d4a44b49268d6b229a4b648134fcb9c523cfc82b91ef20ba430c96b91dd0efe48341ef850719aa1d6c3c48faf0eee20043ab92051f964a8472f85471dde3bc266ac4f91002451c7208cd51cb21d6c3c48faf0eee34f469d8e01229931ce3b6916b204a44143ba4f678eca2da2813d2771dde409a708c7891c22430c902918f23ba1dfc1ef91050eea3ed49368c1b25ea42f47f282c3057a323c70190a718f63d9c6398c7118de40fc6339117222635027b3c7890eea4bd48618d871d7e35147b3813b209236946c88c2320c936fe3ad87890ec21b7460f8d87240a47743bf8d5124b60f7c882877524da4bd475f8f671b7e345c26d914920da412494c92a91ff642f432c877720d2393275fc7890eea4bd475f813d1e0a323c74290a69b7f47bc9028dbf11ba4a0c60f87610eb6354492d89831bca1e248ee877f220a1dd497a926d143a30147cd8bd31eba432c7348ff51f12361c66d8b6915ee1e045648ee105560af478292851d76355493f813d2042350c7f48da51d7e352492f8f8517f632044d38def24f6283c73e8f0722da3514707934d1af2284c6f68e7f14163ffc965901921822b0487690c515ae2af45768ad3203a2ba480d8dcf16da364c5d48bfe9e0f1dac783877525ea430c6f34ee1a3de307c3b0875b1b7e354492d89830f1247743bf9205220a1dd497a926d07be23749418bd31eba432c8618d8719b62da45648c8f1c06429c77089751316393485e8ddb269e41249428d9124ee408492f90b31e3604f46d28c831bce351278dc9831bca269c3ba92f524da28748618ff51f123c6c3bb8a4324f2331c85f90c1269a283c50a8ea1200239f45058ba923164a8c80c90131d9a379c8dd4e4d8eb61e243b0877524da4bd48538c8f0dba307c6df918f1d760b3463d8ec31a8a1c1409d91931b4a1374726850aa3bb477478c93451c5247bc8888e410eb61e244008c031de64bd473b8fdb25a64bcc6d68c291f86414c2c7853109ba344a73bd1ef222239043ad878918063ebc52187651fea4d1446e8e771e92374c7a1934b1e32477493c89a512ea47148109257198e283c97a8a1b1cfa4a8c9a68a131f1240047ff918b1ff23004859880126861d846d1925b1aa230147cd8e2917a63d748658e691e6a2da43c08af721b608fc6208d0b1a82463c6ad8c29228a49dc399876b2126431c98f8983213a2ea40ec932b1d4249cc1e98e5503de46b4988923b135e45942938e8298831d6c3c48ff511ba39dc7a48dd31e864d2c78c91dd24f24d345098f89134a25d48e2902124ae331c50790011ffe300c7d78a4323163fe497a8a1b18824822601d1ef222239043b28ff511ba39dc7a48dd31e864d2c78c91dd24f24d345098f89134a25d48e2902124ae331c50790011ffe368c3b08d511e6a1d6c3c48801183e300c8a1878121b608fc61d8d411f664bfc8c1928b143639f49658ff924113ece8888e4123de1d843b28f350eb61e248a1878121b63c646d18d51047e30ec6a091dd1fea237473b8f491ba63d0c9a59279269a284c7c489a512ea47148109257198e283c8008fff028604f45218a1b23163fe49045143a3ba3c6460191111c8247bc40093431cee368c86187611aa24d14714875b0f12307c7ed92d322863ecc9798dad26923d4c61481150232362c2c791971db6414c9a085311e0a140c9468e02a3bb47bc8888e411e32368c861876124b635449a28e29183e1d6c3c48f3523ba1ddc7d78e971e263f6c9698dad1ea630a47e191890282050c76d90a91a8a3c148f04f13948a47bc8888e410eca3fd47c488dd1cee3d246e98f432696307c3ad87890ec23cd48ee8f191b46496c3bb8f13269a284c80689a51d2e3ebc4ba8d5110021e0486d823f18764a146a090210286495c97f92652306283c800918b1ff24a2c50d9209a22239048f787610eca3cd43ad87890f02436c78c8da31aa235049428e771e863d24861925b11ba307c8ee8bd31eba432c7348ff516d2260c9048ba90ed649fc8f4916d1a8a39ec5ff528ba22239048f787610eca3cd43ad878921b63c646d18d51047e30ec6a08e77183e49b4904850b0a0a1dac27d927303b246a4945817c9cef47bc8888e411e32))) (q (q (ReplayFast.packedGroup 5 0x3b3427a8d531d6a41d272dd263148941863bb9263a4c61d6c3c45263a4c641847fb8e411cb64bac3b691dd0efe4c9c98f8f689cb741043b65263a0c239047fb8e29183e4c9c7da87751faa485c70e92630ed9418683087751cb61db2830d06118be4bd490f876d1e321dfc9058e29183e485a650cca120a1482e9058f3ea4c73cfc6509262a17742ec79f4ff78e0e3cfa90fd21f1e7d375e6eb8ff69bb3375c6ec4d9f9b3e3cfa83acdd720e940468088f3ea64f4c9c79f4f6f99423dba72dcca11cb53ec66508fb0a6434c8479f522b994248aa82bc7111e7d3c3e3878f3ea083410479f4fdb8a963cfa7b4cfb50ee9418679f8ca120c23da26ebcca114013cfe3b98ca18ec21db48ee877f19421dc479f8dd71fb63c3c82b8e291b7e1d6c7084f0f9e1e1dd497a875b0f11375e65087711e1e1dd48f78f3f26421b746eb876b23ba3b6c72091030eb61e2487392f524da3ed460d905723d63f9415e82c1058630246c492d322b2429c7018c671dd2436276dc7710dba1d5c3ad8edb204a1e2482b905f24da30247068e03057a3af486c8eba994320043ad8f0f0eea32848a390c31aa235fc3bb8f3f1cca440c8938fcf23ba1dfc1ef878925ea49b47da8c1b20ae43947f282bd05860b0488b8e2920923b1464790a718ce31ec6a28c6f18e240fc7ed8efd20e6431c37d86fd194643bc74c4d519942451c8ee877f07be430c787877518be47bc5e98f3f1c82354492d87650eb62da43c48f5d21ce4bd493690cb1826415c75f8ec51c523b6c614918f1b0e3f6c99a87811b7e26c466d9049217a3bbc75d8d551e0a323c85382cd18f63b0c6a282f30e0a44a409d8c2705ea0be48c98da521aa43842738c2b01d642d48bd8f7304563bda66dcfdb15ee1e04787877518be361c66d8f3f175223747348ff5143a260c93b9244994347743bf83df1fea3c3c3ba8c5f143a47bc5e989831e7e32847208d5124b61d943ad8b690f123d7497a926d1cd2432c82b8ebf11ba2ea42858e291d8a3b6c6148d871fb6336c99a878115ee36fc4d8913320923e7493bd2771b9604e409e816f1ab623b4521896b1a8245dc71851339e1e1dd43c4926d25ea47743bf8c5f1e7e42f47778ebb1aaa3c1464790a7226631ec9184ec58eea1e2497a90571c5247743bf83df18be380c76282a71e0a4ba46aa813d1dde3e748244ca1a3ba1dfc1ef90c31e1e1dd479f8fcf224e440c3ad878925ea49b47da8c1b20ae43947f282bd05860b042858e29191e429c701904918f632849748d4506fe319c6378c710eee31349998fdb1dfa4cac86386fb0dfa43f2787cf0f23ba1dfa787d20d23de477456490c31fea) (ReplayFast.packedGroup 2 0x498c3ba93271f69498e5d4906124c6396c46e876d1e92374c7ae91ef17a6432c3b28c1f1e1e4774564877f20821e247348faf16d23fdc720898326424c9c1ef8fb11e861dc44d88fb51faa411489d897522ae42dc90b8a1b1c3a423c5ff898b1bae31748e68c13241a38a46ec90110a0e3f7c7ed8f171a1a)) (q (ReplayFast.packedGroup 1 0x1d6c3c48faf2456485c3b691dd0efe32846cf522b8eea418482b875b0f123ebc3b6922b1ede485c8ee8e290efe42ec79d5057a0ae1d6c3c48ff71c82) (ReplayFast.packedGroup 0 0x415c9ab906120ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x22002010000000000110102000000000100010002000000001000010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22002010000000000110102000000000100010002000000001000010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x22002010000000000110102000000000100010002000000001000010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 60, 97, 112, 128, 169, 176, 184, 188, 232, 241, 253, 257] 0x22002010000000000110102000000000100010002000000001000010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
