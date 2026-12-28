import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x202304588a1)) (.fork (leaf 0x1c61ac32863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x12b826))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x17a2b4558a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a23344684d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2cc52835) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c64851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239462865)) (.fork (leaf 0x14224446889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x109159) (leaf 0x1622bc568ab)) (leaf 0x1f22e45b8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19e31c4784f)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e6394718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc4b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d479873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c23746a89d)) (.fork (leaf 0x2022043f871) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1e61cc31853) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c728c9)) (.fork (leaf 0x110197) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f899) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0x121892))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2844e81d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x130830))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c234466891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b452825) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16625449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1de39c678c7)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e324638c3)) (.fork (leaf 0xde1a433847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62744d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1021e43b839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14e29451883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3346584d)) (.fork (leaf 0xf61b43582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15224444809) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a824))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x85)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ce38c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb4d62234)) (leaf 0x10d1bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c631461883)) (.fork (leaf 0xd619c31843) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432855) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4e891) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1962ac45883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xda1ac32863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1bc33827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1422744a81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0xde1b435863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f897) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x14624c41803) (leaf 0x1318b2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba35462855)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1622a453889) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22644b889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ea1d432835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de33c6584f)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc59897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d236464889)) (.fork (leaf 0x1d21c434865) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e22c457831) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xee1cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10315d) (leaf 0x1be36c678cb)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 1 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b627c4d81b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e434839) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1662ac51883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3945a8a5)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0xf61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1922a444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1942a845)) (.fork (leaf 0x10f1b3) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423843) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb6d66234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x18e31461883)) (.fork (leaf 0xe619431823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc2a835) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3346284d)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe615429813) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ae33c63847)) (.fork (leaf 0xee1bc33847) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437869) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a29451825) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1a224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239c54869)) (.fork (leaf 0x1b22e44c889) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23646a899)) (.fork (leaf 0xee1cc33837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639471863)) (.fork (leaf 0x15e2444788b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17a2d44e895)) (.fork (leaf 0x16e29c4b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b63346588b)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x14227c4d897) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546689d)) (.fork (leaf 0x14622c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1c61cc35863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1d239c72869)) (.fork (leaf 0x1422644b889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19e32c6384f)) (.fork (leaf 0xda1ac3282d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4c821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846c8a1)) (.fork (leaf 0x13a2344580d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2e45b837) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1e61d439863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1a233c668cb)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da3946686d)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1021e43a859) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1c629451883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2fc4f897) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x107607262))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba15426845)) (.fork (leaf 0x1e62dc59893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21d439865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x87)) (.fork (leaf 0x1d22c454889) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb5d64234)) (leaf 0x1171bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c632c61883)) (.fork (leaf 0xe619c31843) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23a4738e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d42a835) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de344678cb)) (.fork (leaf 0xe21b43584d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x116a2b)) (.fork (leaf 0x15a2444688b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2d452835) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744681d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1f61ec3983b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x340580a012223846010) (leaf 0x13683c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3946a8c5)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x10e1c5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be3746d8cb)) (.fork (leaf 0x106a0b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da394718c5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a23346584d)) (.fork (leaf 0xf61b435863) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1be2fc5089f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x18628c41803) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c71867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11a804)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1722644a889) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21dc39837) (leaf 0x12d82a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12222408809)) (.fork (leaf 0x1622bc5382f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be33c6388f)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1da3345688d)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a432829) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61dc39853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3cc728e3)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10e1ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1c2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ea3a472865)) (.fork (leaf 0x16224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3446684d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13623445883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d459835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb7d68236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe619431843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa212422809) (leaf 0x72064)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3346284d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe615429843) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce19c31827) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23bc738af)) (.fork (leaf 0x13a26c4681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c234467891)) (.fork (leaf 0x10616f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239452865)) (.fork (leaf 0x16224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c64869)) (.fork (leaf 0x1b22844c889) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc39837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x19222424809)) (.fork (leaf 0x1de2c45788f) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be33c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e899) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718a3)) (.fork (leaf 0x13e2444788b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c23746689d)) (.fork (leaf 0x12622c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c456831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b235462855)) (.fork (leaf 0x1e61cc31833) (leaf 0x129822))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xb155b2b4)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa324628c3)) (.fork (leaf 0xe61ac31823) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c728a9)) (.fork (leaf 0x13225c4a889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023846e8a1)) (.fork (leaf 0x19a2744688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de33c5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021f43683d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457831) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1181fb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13625c49883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1da394668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f63746d89b)) (.fork (leaf 0x1021e43a869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0xf61bc35863) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e27c4d897) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc214426849) (leaf 0x20230440841)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x7)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x10f195) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb5563234)) (leaf 0x1101bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19631c61883)) (.fork (leaf 0xd619c31823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d432835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b435865) (leaf 0x12581a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f89d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x133836))) (.fork (.fork (leaf 0xba15429815) (leaf 0xde1ac33863)) (.fork (leaf 0x1ea2f45a835) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2844e88d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c48851)) (.fork (leaf 0x1021c434851) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b23544c859)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12e82c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xda1341680d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61bc3686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4781f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x105603262))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459893) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ea3746a855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xb355f2bc)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a473869)) (.fork (leaf 0x1422644a889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x16e2cc53837) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a432849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021fc3783f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1d239c71867)) (.fork (leaf 0x13a2644a893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021e42c839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3a472865)) (.fork (leaf 0x14224447889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17e2dc578a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da374688cd)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x11e23445883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d439855) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11b806)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19631461883)) (.fork (leaf 0xe61ac33863) (leaf 0xba56d236))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ea1d439835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19a3144684d)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x14227c4e899) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be35c6785f)) (.fork (leaf 0x15626c45883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1ba2844e895) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e234467891)) (.fork (leaf 0x1021c437851) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1da39462865)) (.fork (leaf 0x16228448889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca35462845)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235464859)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc558a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822844e891) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b633c658c3)) (.fork (leaf 0x105169) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x14227c4b88f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x131832))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc60881)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239c638a7)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219431825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722644b889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc558a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822844f891) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d234464889)) (.fork (leaf 0xe21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x10e1d1)) (.fork (leaf 0x1e61d439853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d239c718c7)) (.fork (leaf 0x16626c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1ba36c668cb)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3945686d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021e434859) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xea1541a815)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1da394568a5)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xda19426845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x4e01c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1de39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb6565234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 1 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10d197) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x12c828))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e821) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2844e81d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10f1fb)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12e25449883) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c678c7)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0xee1bc34867) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f637c6e8db)) (.fork (leaf 0x10c177) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc5582f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x15e27c4788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1ac3182b) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x13224444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1722d41c835)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb4561234)) (leaf 0x37c3f8600bf1742d84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19422825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22644a889) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc33837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc588af) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de33c6384f)) (.fork (leaf 0x1da1b43584d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f821) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21e434865) (leaf 0x122894))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63d4798e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x2022043f879) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1622b454831) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39853) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1161ed)) (.fork (leaf 0x17a2744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x1ee39c5b8a7)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446684d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be36c6789f)) (.fork (leaf 0x19623445883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32855) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x5d03a)) (.fork (leaf 0x15e2b45582b) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb8569236)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162625e8d088b0f12f46834585897a3412262c4c519dd160e2628cec8b031314675457f898a33a22bec4c519cd15ee0058cde8af313ec643457789f632122bac4fb190515ce27d8c808ae3132c63244d189a231522b7c4d118a5135626a8c468a63135462244c7986e14c42638c288adb14c4612456b95e220aa2b4caf11051159e57a860c8acb2bc42f8415d95e605720a4caef0291013e579804e85e70bcc4138b028ac724fc5ec89428ac32a442f687908abf257c4ba89428ab72ab442189fe8ab30c4c243455792ea24f22a9c74517461d0a2a8c6d90e85151e3a386c90e251506581881f1422273a29dc81f1422216a04ec09d082914e607e8af88a6f37e40008dfa8a6b2bf415f86e30f51136603c806e8337066c38a44cf867e01541a344cd95f61c4c5cc87108993317462f80878bde021c58044c599c6117c67244bd9a021b9468144b999e22d3c67944a19a3a347c0c0c1810dfe2bea0d0cd0f08ce344205fc0bf15fd03b66678ccd19422d1c651400b8016332465c400b8a6a03b427d8c8909c231ec26c8c6b09a2316c0d084b9097a131426484a100163ecc7d88bea8017002c5fc44a18942301a264c4cd182113162648c1e897b131461744b9897230fa0d0c4cf189903b627d84e10996134426a8c9d193e322c6468c8718ee31e46368c6718aa311c07684c7097a309c6148c23182e068460a40ed986e30c40768af88a6b13ec27084cb196632d46508ca30a6632646438c7918ca317459a8c5e8a67328c6508c8b16823232298c5311826112c60a4531897a305a27dcc7d08ca31fa270c4cb09b231a2265c4e109f6132c26384bd187230ec6198c271852308c60b8195182913ee26a8c4889c3134462b44d989b213542678c4a89b3134462c44d59882000c62144d1989e116462844cf8972132c61e44b9898a12e461644c58992131460e44c9899a132460744cd899a133c7d88faf17d1133e0058bf6899b128460244cb8972131c61544b9898a12e460d44c58992131460644c98992132c7d78fad17cd132e0058bf48993128460144c7897212f460c44b9898a12e460544c5898a131c7d68fab17c9131e0058bf2898b128460044bd8972302425e84c51f523e9c5f044c580162fba25ec4a117f912e625c84bd1f563ea45f144bd80162fc225ccbff09432bcc5fd400b95de2fb2004c009172e002a247c009172a002a23ac0091726002a236c0091722002a234c009170a002a003c00916e6002a002c0051646001a233c0051642001a232c005163e001a001c005163a001a000c0011636000a22fc0011632000a22cc001162e000a225c001162a000a220caf515e22c3a20ecaf315de2c3220dcaf115ea2c2a20acaef15e62c221f7c00b15da00221f6cae300150fae570800a87d32b7c00543e795b2002a1f2cad700150f66560800a87af296c00543d594b2002a1d8ca5700150ea652a800a873f26540054399931e002a1cbc859000d0e5642b800687272154003438990a6001a1b3c851000d0d8642780068673213400343279096001a191c849000d0c3642380068617203400143099016000a183c80900050c16403800286071ffc00543018ffa002a17cc7fb00150b6e3fc800a85b31bdc00342d78dea001a16ac6f3000d0b4e3788006859f1bbc00342cd8dda001a165c6eb000d0b16374800685731b9c00342b78d72000a155c6b700050a7e35a8002853b1acc00142998c4a001a145c623000d09e6310800684ef187c00342738c3a001a138c61b000d09ae30c800684cf185c00342658c2a001a129c5d7000508f62ea8002846b174c00142338ba2000a117c5cf000508b62e58006844f172400342258b8e001a10bc5c5000d082e2e180068413170400342078b7e001a0ffc5bd000d07ee2dd800683e716e400341c98b12000a0e3c587000506f62c28002835f160c00141a98b02000a0d0c57d000506562bd80028313001c2bc8004830b001c2bb800482eb001c2ba800482e3001c2b9800482df001c2b8800482db001c2b7800482d7000c2b6800082d3000c2b5800082cf000c2b4800082cb000c2b3800082c7000c2b2800082bf000c2b1800082b7156400441358aae0022099c553001104be29d8008825b14e4004412b8a6e0022094c5310011049e2668008824b132c0044123898e0022090c4c50011047e1f58008823b0fa4004411b87ce002207bc3e5001103d6186800481e70c2c00240f186120012077c307000903ae182800481cb0c0c00240cd86020012065c2db0001032616b8000818f0b5400040c585a60002061c2cb001102ce0b78004815305b400240a782d60012052c1690009028e0b3800481430594002409f82c6001204ec12f0001026e0958000813302a40024097814e0012045c0a5000901c6051800480db0284002406b813e0012034c09d0009019e04d800480cb025c002406380da0002030c06b0001017e034800080bb0194000405b80c6000202cc0610009015e02f800480ab016c002405380b20012025c0570009011602a80048053014c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x140e2818f770a0e3dd2281cb030d6a3ddc2818f748d6b1ad458349639f2a123c7cb45799f3a00247cf45778ae2326c2bc892709c231da2b8c57712c613242b84963924e31d2264cc5d09922bdc0428c5e8943128457f495f9c2e211470c495d8496087c040807d1602255457b494f84762bf24a5c41b10ce24f24a4cb0307e6197a49bcda104c6368a493cc6d012231ba48fcccd199e1aac35284409233398c73b8e791cd239ac72e8b811ca924262c8865a91f3110447ac465083923b61fe82e7085923ae45a8b0691d3208447a48e78b321c52461c6d90e8122f645e88c291bf179c3c848dd94462822461c8c308811e9637280910f4a08ea46ccb03139e2f344e848d18f961f2434247cf838a2c42162c73b058a1cfa3e5c7cb0f9e185a467c38106ee1072466ca71160d09161228afc8ab32c1425985588a07140c464c507160513b62768b06833f2bec0bf849d033d1c3e3878afa918b060457f4507951e141c583486f848e0924126841d06e621bc58848ad868e133c581842b084603cc45648b59516266453d48ad814a107244fc48d09322c4244bc843121519863308af691272cdc110488d849204f4111487d8baa107401b80e090e71434126821e90e3055c11d486f891a0dd41a3486d839e01ba42ccb03092a0ff4211445188a2114c20e4857816a02dc20a48558826104420a48539602208c4a8812f95162132096c005025e04b41874851960223c45e688f2909f16fc1a0484d91da2c02425c4ff07f613ca424c9cb16051cbe485872f1201211e1248242906308ec120809f1057092c20e48298d4e1aa458948279426283c5068a1108821a843518b12904b3cbc50a8f30902708745988220892f125c582413f827e19ea408cb05090a2dfc23f463595fe0aec0b98634901b25b44be8b128b93172423f480b95fa139426e823a90131ab43578b12900f218c20d480590c624fa400c631127d1ad67ba8f770d6a2a4c58047ff9246247c22047fd8a2a0e8a3fdc8390dce1fe650b8a1d16251fb66ab8d6c8fd736841278da28fd31bec31c410182022be23f2cb05080e12cc3b147e391ea2c023edca4f0ec919c61fd86708fa3210c52586768f9b242c5d689088f6718c44a247b195f61d1c37d86bf0e211e764218a4b14151e6e420841a8f2f176c336427d84fa2bfa3c3ca0317a2281a081caf90576040a3bdc6c30d791d96582847d171212023b1c47d16091d86556861914051d767af846d1ec11d6e5b4827c8e632be415a810284cb0994220467d8cfa292c4218aad0c3219bc50486d912161cbe13586788e5b21044ff472987f613c2393c85f12891c8e7978f3114462894220471f90862ab4480468395fe0acc341471d95f20b04081471982062be2384c441103a23d2383c7e90a7103f657c8b3901f902460488af88e0b3a2c75047019dea11a477b46f19f021bc237fcb8309dd1bde3d88afc8deb0fec27446f38a962bfa34dc69b1f151bc634d8f888ddf283c5068b128c9b1bec36f864c8ddb2aa45508b128dd70fd435d46e995f61c6c394870e84ff2bfc13f8b6704f50bd617a882516050b3e57d870f059e1c32368c6d115f51b9e5008bdf14091a7e556869e8d2b1a5457e46d185ae0b4c38546c78d96110235dcb070a4a19c2349cab90d251ae63a487428d6f3cbc22a8f308d6b3dd428b8f768d67294c23e46b1915e2e8c456469f9086240234ec92116251a6e7c284751f0d1a6637189fe8d2f18645384695955e1a4e37187a68d231dd43b9841a8d1f18c432d468d90be182a345c97512111a2657f81e504f51a1e39d8bc10e791a1645a88b716251a0e57f87df0c6d1a0614584408cff2bec3868bc10e1519f64218aad120119ee2138b79085119c658381d10ce119e61cb84408cef229c5ea88a48ceb208c54589ca8ce709fc57f45fd8bfa2c02338c50109dd19be30c855a84f709ec57f466d8eea18c42ec460b92ea251a29ec4750a79051e0a386d116050246048860b15f90a1657f82bb050919ae1428afe8cd30fec20086678ab62c1a332c3f309050c5618a83110829198e2208617106e22b232fcb03084610ac0528451083917c618c85f08caf240419389068ca32bf455887a68c9b117c3b786c10d79192e5488a728c932bf40a882448c8f2bfc14881d9050118e636f873a8c6f072c1424635850a2db413f462f92122f4c483462d955a2402315c6fb0bc918a60048ac7148e2aa45724627960e2a0c550861c8c4b1f1c30b46238fa61f6c589462191522f44456461f95222a541d1461d94ea2c1a30dcaf701060a4406d4619934e26a420d4617917222cc220461595fe152c0f6818f04f5184e5568b068c1b197c57b4609880e1494273460792d625dc58946038a4e2afc57e45fb922217ea300c95312962c4a2fec5c511e217ee48a84408beb198c57b45f1862e10522f7cafd0a4a023c11d45e58dbe26a435e45d78e8a2ef439f45d5820a041c20e45d396de1e422e8c8210b9f28444e645cb95fa09145aa82408b9310044d28b028b8f023c5588afc8b8b2c04476836711e1170e57b83cb00f2035a2e0c385070610522dfc36906de10722decfa51f6914de29b8e048b7714dc70145b98a6e38022dac5371bfd16c629b8dfc8343068468d45af834234622d5c1a11a2d16a60d08d148b47068468944bd897a34322cdc4bd1a15)) (q (ReplayFast.packedGroup 6 0x15f2250c4a11a41258e65d875d991e3292264cc23099116f661084c88af316f42bc89631f3515e62bc8fa28b7b16f43ae89631f311d762bc8fa089531d747ae84a91ea51d763ae8f66924f249c7ad84a91ea1249e3ae8f64921324247ac84a91e9d24263ae8f628b7716ec35a8ef28b771c0477f45b98b721ad477845b98e023bf22dac5b50d6a3bb22dac7011df116ae2d585b512be388a2dac9731c6116ae4b78e3e8b5316a42d5895f1c4116ae4b98e2e8b5325bc71e45898b1216a44af8e1e8b5325cc716458992de38ea2c3c5870b12257c70e458992e638aa2c3c96f1c7114de29b8587131637a22c3c9791bed15fe2dd857f1316379a2bfc9791be915ce2dc8573131637922b9c9791be515be2da856f1316378a2b7c9791be115b62b685ab09aa33e42c4456d89423492298c5310b52161c2bf8cf68a63128469144c98ae6249c264856f0a6215b44bd45a18b4200f457b44018802267c58148319eaa29347ab45279dbe3b742938edd079a3b7a293c95716010a56148828f052a242457d44878a4e225a240c83115f902765828ac915fe12042438191013921b622c808f10d904c622f818702aa04c2473c28f0286088246ec83911b9203e0008867107e203a2efcaff02fe13822ecc4590bbe1762461c747118501be22c807700dd10ae5468b03152a2a444c0842a916b2bec3a588e691271164056808f00dd2236124813d11262232394cb0709fe1ca23bdc45f0ef504fe5818453027d211e45a8b0690532bf40a88846904f28345078829104d19a61f986688cdb116433645478a8e2bea11dcafd088e112411d431b8636155a29ac2b50a690b0e15f82c28fdf0afc3f7465d95fe0a4431b453b800a14ea2f2c45f0bc918ae22f862a8c131824583447d88fa2c12278caf70cba2e9c2fa428195fe09f45ad828089d72c1c2788b6d09d503f607e81008cf719ec581464d93521932055c465015513be2778b0689cf139c583480389e22c1a3d7c7af15f91eae3d58afc8f5b1eb457e47a98f522bf2003c00710051c5638a8afa87470e8c5804a5b8002203a236c46d14b927364e68b0290b711d45614555800a216a247c48f0aa9036e06d8af68cb7196c57b46598cb22bda52cc65d15ed23ce4798b0091df23bc580462992fa18a22b3c0910acd0576372815c81270244579809285bb000416e48f191e22c022e6c0030b99265e23489968847108c5814a5788be04c21d0c3a116010e961d28b00874f0e9c58043ab87562c021f8c46907e11be623386f894ab116403740df81be2bda06bc0d715ed036606c8af681bb037457b4a53889600aa187c005061d293e2158b02884310845814427884e2c0a212c425160510a62148b028347068c57d4485890a2c1223fc47f1609120e2418b04948f120458246bd88be1af211fc23f15f909061208afc85a3001c168424384862bf251cc4871609273e4e78b0293a3274458147118e222bea385c70b15f51c4e3898afa8e1b1c3457d49d393a62c0a51ac48f15b928be53a8b06801300245724a2b94e22c1a4e4c9c91605289e53d8b06943329dc58349fb94e62c1a07dc0fb15f103e607c8af889d313a4583458185022bfa141c28315fd15d622c85d88abb00242ae44d58b0215d466b80ed19b22be465c8cbd194e135464580bf191915d62ba8cb893f3072c4fbc2b5050d27d675c87ff1d7506760ce8afa863f0c7418f841493d3210c31649e3927a2f5c4a149df9aa21d3c6a946758cea2c0a4eec3ff082924a600485490ab903fe07f8af88b17112c43085b30b1515463a38550858b175c162874b088124964928929162525ee4bd8c348aeb15d466045038a063dea4ecc5031ef113262648c60924f249c63849cb807201641a0486f8496092420e82eb10de0d1a4dcc21f16a2088a4dbc141016608824d2ce6906e239aa3decda10f7a368a4caceb9122e3aea402c95b100a24fc432841a93270cfc072834093231d5c0e18441131f001420e498b9bbe0afc6ee49899b5e36c46d08da31b2a2dc46c649859cd222ec73547a78f4e2bf206acaf701ae2cf406a4983868e2c9c1a1498185de2c024bfcb05081618ee25a847c87a30f442b1457b95122a0c589447d890a2df423e457796060bbc28a84228ae3244c4878b128a672bdc06f8b2701b513ee57f817f051e0a0a15fcaff057e2be2270caff052e09f2265c1ef03da1052262c6e30e7512f60bf827c89732bec07182a1033906861db89171601051e58183fb0926108a0a2c44b0b15038e0a2814715f5030657e86db0f6e1eaa005c4b912fe068425e84d119fe13142bb85710016132c27084fb19be338429980e3191a322c6678ccd18ba317c060863b15ed038e6328c790af6322c6668c6d01c62be22bdcc8718ea321464d8caf197233122b8c571192a15ec0768caa8aef15ec0768577195e331c0058ce092ff128469444b99a7a34ec4bf8d2b097234b24bfc4d119f6166c2d785838942349a268c58312fe15d466384d10aee32c24bfccdd0aea330465c457589a232b4655853309ab131c64844d1898e15c464b44c78aea25fc4c084d109aa25ec26349818992318a4bfc92718e525ee61885b7186525e66f580071bd925ce71280051c4d25be719886b1c691ad6775897b1dd112a625486b516063d2c51b8f4c89532bec7a584a91e991ad67a584971e99) (ReplayFast.packedGroup 6 0x35a608ce491cb91d7e6a8875f1aa5303e36485618fb21582606c0db0096035a0ddcd510376354a605cf131e451f163e284409813160c2d747bb898a1b8c3dd4c079aa21d5c6a94c059aee35fa601cafd0dae1d0c16a86f698032bf436b87af05aa1d0a5ffc14304352ff628084f297f736843e28da284e70a6413988f097f3050c2144bf78fc609dc4264817902e296a226c2b1057a11325fac57112152fce0f081e308292fc60ea81d7082922a64548bcf11552fbe57f829702e619ca5f6ce911d312fae6a887511aa51136227844c97d3242c13589008d7f1afc35e47bb83fe1d0a3dac7b50f752d3e3a387450e7a231435943e595fa1edc5a7430186020f945894be78d7a106a3ddc7bb16252f967588ec497c7181420d4be19c0e0bc47044bd795fe0aec5eac18b04f52f462598a3885ff0bfc16e4bcd906e242c1c988ae977f2efc2fd890697970ad43444bc98c2e110441b88ae977f2eb42ff8b90976b1c34105871297673c5c5d7cf271e6d2eae0d0841c9753249c484869b14f6160c37885ae8c6b18d457f4ba58d9e1c2a226c44d162118d614b863497431ee42204b9f8df61bf420d4b979afe365258dcb1b16092e5658284b516d12e4e13585ff090e2bf25c8c5fb088220dc4854b878bc215d25c2c84905a6274a5abcaff04f62d5c2c0458f8b1e0512384cafd0dae1edc3d742d985b20b343d745eb960217f42fd85eb0e112e0e2fd8441103a23ca5bfcb0502fe2dee582849510212de658381d916e7141427448c991922c125b7caf70bda1f6432d4b69960a062c3b148c9831612ec3b142ad95fe0a3415685808a3314644644b679606127457d86cf146e27425b2ca4d148d0bc617982f116012d7652684bb11492d6e24e803b067d2d4e11f8b5304812d3e36d87ae8f83293452347bf8c2e1f043df4b49949613125a3cafb093a050c5a3818303392d1e57d849d02860b945a2819c8b27164c0a24b4582f610525a0caf7104e2c7c2cc84f09677165c0a24b3587f20fdc20a4b3386822ddc1a24aef9602208c5774b298882185c41c88ae964f27441c488489647266c4ce841a9643206452d4b1d93362c72283c50709fe286258fca1114261102043c08715ed2c7640d880e963711fc5ae8a3893bb0ff44ee4a3f9606050c25282ef0aee2e1c210475d8eba28fa58cc2e305b92c5e583850503be13b258acb010a0a01ec1d141e983d607a420a4b0f95ee0a8403b80d691130b9c16e440f82aa295a0dcc40f081a10520dbc1b703721072441c2ef094a0cfa28bc88311122122283c5070a2e2c0a586cafb054204dc0ce45c9933217242498b02961700c40c68a52961326844d1841a8f7f1a143df861695eb2684579c83d14b52bc64ab83cd16010c2e184830b13fd2bbe580895110992bb62498b0507e61562568caf701be2ccc06c4acd89260c4c2414a9580fe036a53ccf111e4929de7888f208b6b3c1477085b494eb3af47674a739d2a3aba538ce951d5129967378e8294bb15bc72c4a3d9c8a39624bcce451cbd25be4bc896e933f369c6de49919b4e370a4c6c5a31b21262e6bd8d90930335ec6cb45858b0a35b2250c4a11a9125ee6988d4892e712846a149639a62350a4afc8f914f23afa47cc8d714ee3aaa46bc8d714ea3a5a46bc5b114e63a122d8c587131639c22c3c56f12e6396a2b7c8d70ade161c2d88e0e91af257c723456f905e15bc5388dd4905f20b45328dbe905b1fdc52e8da88fef168c4cf8d928b47168c4c08d7c8b4716144bd8d6e8b0b140c2d18d588a0712842c28d4489b3116400985c109b1128628184a11a6500ae007800d0896012418a802a87bf261c1ef438187022304465837711f11fd63a881bf13211e5e22c85f70f2d1fce3fb87f48ebb2634417461195a21fca2becad10c2114b6566882c87c32b3451e42c9959a235a0a6c2c902990146164805087830f841e0409587c202520b0c52d02c1131e2638a948a63131c65e853112c63352281c4c70afa1d7465f44a98952140a547c4a9151d249e4938a8e95d73cac79e4ae99e5a3cea573cf2b1e752b967858f1c95c73c2c78d4ae19db216ea56fceb51d952b7675b8ec895b73ad47644ad99d163a8a56bce8d1d412b567328e7a9587399c73d4ac19cce39f255fc5ab1ca114de6e485369557372c29b4aa99b3e36ca553cd9d1b652a866cf8db4953f35d46c3400b8016359254dc00b1ac52a5665e857c898f2a542638c92952b323c65445799f1e15e22d7cf8d0af1166e7c78f928b073e347c944d189a235322b6c4d11a95002e268800b1a9d13562b68d3489a32a542c185af0b3613542688cfc952b15b469c4a938ada34da2bccf910af11a6e7c1869a8a073dcc2814a8f9ee2140a4eccf6f13b129ee7b689d889533d2425449279e8e12a2484cf43124d1c067a089088b773b9c2dd45b99dca16e235acee30e021ad477747018e023bea53ccea714ef3a4c53ace8114e739b44c5ce5712e7257c72145ab9c2a16aa2d4ce130b511626708858892df38342c3495f8b6225bc4b98e0b12be386a4b9c9731c5125be4b78e368a6f376c29b457f9bb215fa2b9cdd70ae525e66e9856e8b6329c42d889791ba2262c6f0497992f237ba538cdbb14cb369452ecd8f133f35e44c0cd6b12f735542d1cd410b0b1284697457d99a614c2250c9630942168c2c28cf519a2))) (q (q (ReplayFast.packedGroup 6 0x349e57e8d8b0f7a34966ca8daa9a4724245d9c2f5176534862ab8bb10c15347e4a38bb1127930e65488c389a3b30e45804d1b95622bf2415c249105533c662b8cf08c372bdc058861a9a332c0c36588488d271a4c57e4d1795fa18143ba86509a2b18142ba431187060b8c18889689a272c0c5468c6e9a230644006831900623412687c031067d2526581851505da25224c4cdb11312362c6ca4d0d85062cfc13d4d0b93322c7c5034873839621ca684caad108d341e17183489a0b105442b8a529a0716cc680c6fd0b22051267fc53117f611022c5c6fd0b1533f657b895b0b3e296267dc955127d2dd61a18b75068114f648b853c909f124c427486f892621ba66cc461083a288c66c49cb9326272c20e4cf995e2250a67bced51e4e16e467ac2f51e2d33ce041885299e3123444f8cbb078e0f6c1f84cef96ea0e9a676c5e9088133ae25d8acc99d330fc3584b3d81f22cf407d4ce781222402672c9751201338e5588a7c99c3178c40d841a99bf0bb420e4bb7976e2c0a5deca09177a280a043cb03151626645db4085810a021a66ecafb093a3372437cb33006e21ba5dbc9cd176e274a66ec03b0339213e189884e99b709244094cd980061102165c2cb0e8122b658182ef11592ce64208a5a9297155c4ba886912951f464ba87d0847f2bf41218b39047d335e09b8cd58542086a669c3cb16b5334609d84229643218c5904ccb81220402664ca4b0ab5225e4ba8896998f00dc20e42d182120b42662c999155a29f2661ce551ce639d44c28e41147933065578a2a8387035c03580d8837f35446a981bf0386107230fca8d0c3e0bbc5814cbf85de124c19f494190be256c4a040a38436028c10f4cbd85d20d1a65dc10902162c4207ac0f5083932de57d849316061b3c51b870c996b28dc1898a468deb2c1c27f86f499670ad457c4cb18a9e152c4fd4caf9606124c2bb4cad95f6050c0198cab82fa067234bcb07155e1a5a362c6c30d8a2c0c2808146962f2c1c6558413162e2152655cb070a0a13bc40181dd0b812c5e2e08b16867b0cf45be8344989b14141d14ba988ce11025d3cb01152230ea179c2f310c2296a570cb01174e23ba418c8311751149e2938ae08b6b313429385b48e0320c438046b58a4e1ad2549c5bd152525be5f0896e8adf16f45f084c90ade397a2c4cbe10b1120b62de84c9105a370a2d4cbe10b512afe5f08abe8adb16f42b644d58b7a1352250c4c90b7a1282268c5bd09a1235e2648be10b7a235c75445878b7a2f84264858694bb13242de8be114b926362de84c913191fde2de84c90fed23e62648be10b7a23e22d8c4c90b7a2f842d88e8292e713242de8972905f16f4264882e995313242de882d1b7916162de84c90b09140e2de84c90a0503b62de84c901d9168e2de84c90b46365a54fc00b153d249e4188926895320c42544a8f90622a3a484c83112112b966268ae495c7313457145b98a4e16e22ddc5271db616ea653cc4d1e0d0bd66268f0885e70bcc17a8b00994b055c52b4c9f95fe0ad432e4c9d9606107422882ed0849014e0ce80530345326e0ac8242991f063c0c884148b2b16442ca8afb092a323a64cc48316be28e264bc7eb1b5d32564978a2699032bec45a85990e963202649c441163e20e45024c9195f60a5c647c17f03392c96526876281bb037459280da991320fc40b4c87955e30765458c1c990b03ac20e4c8395f61c54640cbb70e1d31fe73483811cd5063658284bb031a1d8a63ec03101ad30e64aa8c3898f736841308da298f32c040418515074131de5588c758bfe2412140caff05220a02639cafd155e1b8c3d74c7181c61b3c1114c6f93322c7c4e84c6d8a9e250a419c44110661cba54dcb091536106a635caff03160acc1414c6990421102633cafb0b221f643864c6595fe0ad4058858098c713242de850313be1fb2630c9550c6624fa62fc49d02fe317623f8b8b148d316e57f829702fe19aa62cc34118af0dac1b68b1098ab020c042884c96632bdc06c8b3101b9314e582849d02ee120a628c07d0496088a625c14318952ffe28a8bfe989700ec25281a483cf1db457e81e7056619aa5e1c7a917861e9a430c85d10c2106a54dcb031516206c424400b8b7a2a6c6288d3f189e312c0054c518ada002a627c1bb1a5531365828f0108023c0a2deccf101c633ca264cc4d099216842de4c4d95f616f401f84c8989713542684b8397062c025f7caff01620aec5f74c4982fe311e2598488988b277c6964c4395f600bc24a814303390f161e283cf162118d657f80b10c693106667810d1999309e6138a06817302e449f4c3d809230f21b3c367061a242a61fc3930646242a61ec02f14a530ee58082f3187317b44264ba7974e1f8a61bc843141530d657f818b057609fa619cafb14661b3c33f4c31892e2c0a617c2e712d30bf416e43cd879a25a45804c2d8066294a615c0f5077a1072614c227042e1962613c33913fd13d627a84f2984b2bfc14b817f0ce5308e582817f092a11fa610c2bb15f102a6054841c983f1d1c36b8552983b26645174c1b8a4a13ca60ccafb0e8e1b242a38b9d0e292f5657f82b317a9305e3a3844084d724045e6890b04d6110260acf371e721adc78f8f2297ff020c5ff45319b421f0c6d144c793be356a251c4a30a1e123a076c4c701da14c2609c03d0b3e) (ReplayFast.packedGroup 6 0x25d457e8647057e1b8c57e8ab11a2e1dec2d986fd169e39943a2477b88361a4458486fb0ef5399e15a8af89ccb1d2c5df4e5f8dbe19ba72dc58118ca0afc57e8ab1183e2efc72cc5ad0e961cfa72bcb0509be2bec24e847f02fe2bfa5adcaf112a22d6a676cced1601386e3a38b010e96386c60b4e538e921d343034e51800a1102727c07d01c1393657d874b0b1a320a04fcafd056a090404f894e9c8f17ec6fa8e458bfe18ba721cb03028e124c71fc0a5149d38f646288109c772c0457b8955002e000400a86fb118a106c6d48b710c62178c58182a510a2350432d82090bf533b667685fc9bef2c044888df69c733c7c5768f0c9c6f2c1424e817f10212d760b181670df61b0c36e8e228e632be457e808d056a1cc404582408903023424045a78192032c00085a709be032c0648b1b160a13742728493160625d44cc89e915fe2e541598b690f4a29342ad45a795fa137c2d384df16362c144cc84931605169e57f8ab1160a2e545b48a4d12ea210c4f4855b1412181437086db0e5e106c43485a716b91c9e4ba87269c6b09341238b109c6707f411f415395fa09240a9823e9c631dbc3b8841a9c5f1c2415f85809c5b1b243db8e2b8e8e1be2714c2bf0c8d389e57b82911b9f2bdc0828d4e9b9b1b8435e4d5f8d421a9c3914ae59b9e0a946e644d195ca13445b18d4689a313446af4b639aa2354c5b18d3e9c4b3cbc66c8f309c472c245f34e2196061b3c4118e1f939221265ed88489c3b284c5808b1f1c3717a42fe4e198a322a2c1d34e17949a1d8a70ac2ed0841094e12982b70835384e0e6840b1949384652684b3140d070e57b82910385383e5838999178d163e432858e96e72c1c2e08b7297a3101c5e84c3d830630f2338c671160d38362f185749c17107441580811c13350c703cd451aaa02aa702cd2d12f62bec6ad8d5d037634fc4b14ab5856a2be23adcaff0eb619ca4bec7e712fa2ad40044bcb97962bfa701caff051e2fc413e4e0195fa2abc3b683e517421eba6ffcd4b1bfb2654760491b95fe0a4442b827c8d3b246c34e4dfb95f61d1c36587129bf3020c10d4df790422b826fac5fb088231be41d890a98d32c0c5458b1f18de021c3658c68966f088459b82229be7368412e8da29be3144c2474b7195fe09f45a1828295532a2c5e34aa195522a846d08da31b3236345b88d8a84e32964138865a9ac30a440ec828698b3079463247e994961fa25e3cb0713f62f1c5134ae384fa153c5824527913e316217ac52705e916ee2dd82f48b1316ec57145738ae616222b6c56d1abd2b962688d6085eb0bd45724def85ea3c622d5c6b51d7a3b4a2d4c5a917c216ac7294db58b52393a653c5a91c991ad635a8ca68b733b5c2dc419b8b42066a3efc0bf15f10aa605f8af8854b0a9457d82a90fbe2bda0dcc0150371330658381db198133ae57f829117e21602637cc6f16052a6e54d8b02996f10446da4c8999d62c12643c49d196d312e1508c4a987b02bc61e4c5f90ba3222617cc5f1609307660e8b0696cf321c58343f787ee30ba585c49316cd2b365668b0492d30c6458545d18ba22c0a26cc00d09b1103618e8968862310341884ba99182233c4658ba88b17165c2c54cd988c63362686cd0d15fd326664c8b048bbb1dac2ee85f70ae9128e1e484a295db2bb4582418183b6060413d4565810a15922b4c2f10ad115ae178856a898f131c4bdca9312f519b62f186050cd92a5654a8af6996332c45824ded943237ae2a78b049bd32be404680fe9bcf0ad41204d879b0e2bf25e1c2bf056a2f0c57e4de58dca1b8c1228de3856a2bf26f0caad144d040657c8101168603ea6efca9114313776204840b0829376e60b8c829bb302ec52a4dcb8816372a6ebc4ad096e367a6eac23d0835374e583885509d137463488c8682672c1423f8763026612ac5884dcb880210241f98407082a2c0c583844b15161a445174dc9960e152c2744dc390aa0b721f1ca8b160d014602883e29b7f2c245174dbd82fe2bea6ddcb07155a30726dacb07080236ce556861c9b532c142f88da7892611fa4b4c40912d1369676a85b88613106c184890a894f129c2474d9f85260a245884d9d816202fc6b78af6837306e44b44889911210526cbcab1120d364e2cf85a1067d3646508883b1405363e3a587409b0f0ad42e54d7d8da61afa60dc1e5183535ee0ec8d798522087a671c76d19c5100e2018405082935be4aa89429adb02ec05e8414965b2be407f8b2d020135ae2938ae29acb39047244d6386f60dfc5884d598a0616143f681bb1a7d34e669c89951601355e4aa8942965f2be407f8b2f0e3135560328067043d353e57b807d0a6535367608d4b994e3b4435a4b538042006457e882b011a2d4a6a4c10f15f135160388099043d350e035808b043d1206010801915fa0ad42404d4195ee18345cc8660982f1d2c60b4d3d95e2255458082ef074134ee16b84409a733ae41de8eba9a6f333c666810f15f134ce0358d329a6b2c7c7874a35953228d21bfce6906fe39aa167c2cf0c2d0dee735837b1cd12e067348b811cd529d653a85b4900f21944034d33811608722a6c54d15fd1a9608686a515ed1eb63d68bbb0f5534c657c82b501fd345631885e10ed634520bcc17902fa105206ec0dd15ed34be57d859f0fbe1c32078c0f1083934a610d806d0441)) (q (ReplayFast.packedGroup 6 0x20d452d8bbd160a2c7c5118b030926034c04f8e31106a0c340b88bbd14b6062449a872e81a7289c1fd80d10fc624b439740d196060bbc765403f8b4200fc57d409f95fe0c8c1cb8e8103a605c40c48eb7013e2b24582828d142e149c41d8af9177a241439782b518ca02c40488987127224d414b81811a622cf457d80d101a616dc59d87d4942f2c0c508883917790a3604f8ac9158a0e5c74081d3061a2bdc1468eae8fab0c4c65f452786460e5c18687e3125e24c452588390b6622c2269caff056a35b45ab428d8c660c8c5828eb715fe0e5c0c28171031220ec57c8bbd120a1cbc15a8a1d163e288c50b8091130e24d43038b030faa0a341fe83ff1ada2d5c07c84d315f50a365828b03092638dc71e867b15f6038c2c8828c89a716dc680428d9ca61c5204fc3231d6e1db41cb8e8103a60c340c2800502e206245138b0510762ef4482872f163e288c048898716060fec2498ed11606124c1fd8af906262bfc2a58c6501620a3414d8d310216175406880d3013e148c28e84d30a4e293c1778e7a9da32bdc75783f11d9713fc5274ec985de0d1a75fc0370691340e31988691a053af64ee8c8f08fd3ade525883910d216cc45542239056107404082229d6b2c0c5088bb68b9f038c0a185ce86470c8c1ca8bbc9d5f2c042f688ee8b9f173c58142519b4209446d14d259aee1fac6bf8d249d570ad40bf82970162152c1434bf987f614045fc4397864e0e5c5de4ea9856a02c462d474583a62bfc2a787449d4f06140b880e30282273458f8b029d47296c20d4ea18ace2412741c0bd13b93236415824499173a0c05fcc8b191a02fc57c467d9b02365433e430d861a0e245de4e97994e398274ac4ff07f61bd45b588029a4736946914e93997603f25fccb03092a2fe2746c23d12093a2e042821a84af16fc12b8c569d0b050410e4e8381da32e2740cafd0dc6292c6134e7d960a0fec2a58b7e9cf72c044a887e29ce32bfc0ed8dc89cdf2c0c28a849502862d3c4ee84289cdb2c1424983fb1931399e0bf8e65893a291a72dc085010623ba670cb0115c233844284e57857e09fa5e9ca0517a6281a655caff051e2bfc0ec84bc87e30bc41778c388097044c1bc83f0808b012c02b8342805301140148342805f2bec0178caa806b2bdc08380348b2718cc2c94e3b9cd2233c7354e1b8ae636ac6e04ba99cd22ea473544e585522bc42b144df89ca137c13e463795fe0a3c31b40df95ee2cc406f8af118a9364e1ac8353068534ee4aa8d3a987330e45804d8f8b6e01244554071874601c41d54d3b8bda23da601cb010bda300a35acae50d6a16f45f084c912be3b4a2b9cae50ae525be572896e8aff2b942bf4aab95ca2aaa29bcae50a6d161e572858694bb2b9452e45b195ca16c2658cb0309fe0fd45274c0595621db45154c0396022a444264c0183b632c259acb03082a04e45818b3508a219ea5e0c49316092ed657f82b304f52b4657f81d905222dc201acaf7006a2b425d9cb0507e612542414b9d95ee25942cf865a97072c1c5488a2e95af12ec3b249199c92398c48c8ac11d122b5c74e8adb1d6235ac7628ae71b4a2ecc418464b8c962c1a5a7c143051e2fc403d821a967f2c0c0a0845308512ad66d789890f7a3012531c515043528a628c8a8d043510062008b04939316b46c746038c06149450047f1893e124c46c4767960a12740bf847e8e8b2bfc6358b3f17a91c4e57e8c03175a3002362cd510ece354a359ce69119639aa33ec7eb1b5518fe24f8493139118f65da8d3b0e25179631f863d1905169e27e848e8ad721a42d988a48a7b27fc5ed8a008a5b16b446588a689bb10d478f44339e663cd44128f0f14ed0be67978f31144a3892123ca8b198908fe5828bd116b21f92099ce530e21047638a8b9d0e25046e0b88185170503de2d38b0509ba139426f801707062c0406280c90196000400a89751cae1d1457b895515fe03dc580897515fe139426f82a90c6218cc57c8b9f0836046c1528581057e0ad457e8ab1183e1b742198bbe82372c143628af90c6618c41548b0112aa25d457f84dd09ae139426f811b14c629a453787730d1a2bf45e582b502fe160445a867d023a1d1c70d8185172104761498afd160a2c043898715093e168431e8d9314720d0c478811d095612c46cf8e35047e14f208dcb050d8a179207bc77b1ade25145308a6f14ce29b45628ac710d214b44628bc1173e1acc3b18da90cda178c7068b0315fa350447880911cce23f457c87a504820a0c71d89ff049a093c12382a50d9612c437c865b026628a42d081190ae20be439e85b70202046c07b83448a5b2bdc58284dd09ca137c72d8aff1602255458284dd09ca137c3eb8b990a5a2c1436285e48a5b106c33685e31c1a2bf442688f10b8a15c470d8a45156a13ec3d285530e821fbc2d687f10bfa14b42b586cb169d396e7328aff16022bdc4aa866d0bc6383457e8d41109a23c42e2865b0412386c57c85fd056a13ec3d2855305f21fbc2b887f10a5a396c2b54e6588361b142f24e5b945a37ea5a7ca2d0e2110ce3a58552847f10cc11f474595f2169c26f80cb01921d145818015002e36a44628a4b15fe0e0c72b897509ca2c041488aff0162396a3bdc9510e4d1d1657f8001019603241c185a71cae2c1426f874501622be23a2cb0115fe1d1473386468e8b) (q (ReplayFast.packedGroup 6 0x1cc52a464b960e38c43254ed582322c42288c51116212ebe08f8b1096570d1c5958344905f20bc4b7483195ce33d45d788309da71184231841c9da3208c5458bf692d31d1c365871083f307d40fc84228f97011c05789688c4b1f2c3124ecf99762cba668c0310055169e15383d30b4d27e6058829113f1163e2d2858e94cb2c0c2808cd094bb29744d28a648b6316c45814ecb8a3a13e42774ebf947a299275bc1f30e811da63b4876b08353ad627a8b029d5f2bdc4c1853301e61752753cbbb0e7d362641d8d889d1b2bfc0ed876d1bc609ea744c2250cb13a1e0ed827a811b023420e4e818276295a73fc8c3088139ee2c882708d7b1b7435e4e3d800620aa069c0d31605377e45a84409b13288c5004d7595f61d1c3648714855f0abc144828298eb245463a4bd38db228945e9480d901a25126b9cafb0e9616643874d71944615526b4cbcb15f1343e69f8d0e9acf08243064d5983b609f41478afe9a6b0b543a04d3192aa196a687c9731a1d34962fd85e910a12bce40d8af29a471b940718a5693b32bfc0e58c6a8de312a44ec86f09a1f1fb462280be84472c0c410822294b7206c41f8a5a8ea337dc67642d58ea21d5c22042cb85aa0b2a680c1371c25336e40d8af499532ab42928a2684c336841308da2992f169420d477983f6089439f44f5828616f219fc779067e1832139c5c504e61102020c51d09e900b60168040992b29745324c6f83f61962631ca1b14422c4a604ce9b1d592f8640d8d1c95cb288c2204a7b918211024afc97512891dde6668d37008a1072378c69b0de23022219cf1f1e4610ca35aca7b0de116f628c8a8b0845013e2db804e817f1ddc05f8d588b6b39fc3bb80bf0d69132673f80bf0eee2b942da8be1099216f44af8ece90671ddc05f8c62906320cc4184a659cfe29922b7c777017e2b942b7482d817e1ddc4164ad99cfe2b62382ce7f0e09128605f84a091af39fc05f877715ca235a52ec0bf0eee29724c6c0bf0eee26323fbc0bf0eee1fda47cce7f0eee02fc57288f892e702fc4b9482f817e1ddc4174c51817e1ddc6544585817e1ddc2c24503817e140a076c0bf01d91fb63bb87ec8b471ddc05f85a2953f1ddc54f400b8eee002c6ba8d888d3720cc34d46f190661bc25d0ce7f1d0d2e6e3bb8d7296d71ddc6b84b519cfe3a22529cc29114d0d8661485fb08820d8447948d190862822312c8d10c4a1a12020c04114a5200e583880316d613a25a2cabb12012cf636c8a1317a52cee3db8ba094c700cc01540fb811a03ea19fc3cd067d04e609c8a568b63050c28084228b0f1ddc73f80bf0b0e299441a85b0943b1fac6c54a179b5a35dc4c549d59452264654580831601096612c8b10931326442b9495d894a067249ac13b14c5015e04b805701e124b64118e7a9233377c583483597023952419cf7d15763dfa3eacd9b13111de63068b9b0be90986130825d08391dde6b381db1ad11806582849d163517ce57e8d8d1b32325a0edc1db15fd109e2008e3c81a7293c5a88426807300e41b78b74813f0e5c49680d3013d173e7628d22867333d479341d390ce21a420d40d38556292c613409f813e06142e78339072e3a040e9890501a61e7c2be87790eed173e41d8bbc898f00fc19f43ef8c021f8a119c3cb1a1d027e04f8b0484472c0c50889d2813f0e5c18682331cf6027c74081d304463ad4177851509260fbc07185cf0276131c2f98a23149e0fec1fe8a27158a2b1c5648aff0faa0a446328af88fab2bfc0e98af70b3e2be415a8d6d0b42060415287150e921f522f9c83b1779168657f82b50acb35b42c0452787963afa263ca11146627521f7c397064608cc1f7883b0a750fbe1198397061a39ec740809f04463ad4177851509261084511883b1779088e0e9800515f6173c24e822315fd0a5658182ef028d0a360c18b448447088c57d423384662c0c508883b1779088e0bf828f00a6223411142338466124c582423386460e5c1868565046629bc7b48f3f15fe2b246dc8e411d02074c6b3809f1aee2a7c73f83971d760c347bf818502e21c8c78f828d00363a9c12483ef0a2a20cc2d0852711ce087457b8afb1a56021441a8c8b09aa131c74884d11ae235cc6c28d7f1542366c4c485371b8a2afc2bf8ca70be6325449c82951d9a1a446c68d251d4a370441d8573177a34d448c45f3872e31ba2b2ceb7149620e44078c2705563a3420d43ef95c223bc57b8085052226e2146cb0515fe027c1cb8e8103a60c34002828d0a2a2d4457087e315ee2bc41488c510ac90a361198b0515fe027c1cb8e8103a60c3400285f3106624b45828aff158e2b141cb81d3030a00140b8828d1056382c20e88e70522020457d8af7043a2e7c07187d510760fbc3a48bbd01a6133458f860f07c228ea2f9cae10fc62bdc57882910be524b641d8e8c906b255447b483384660c340c28171031220d452d8bbd126a20ca427c99f12dd1f561cb883b177a242c4b587f88be725742b2428d85de0c4c267836f07962dd457b803915f6292c681828c846708cc41d8bbc8b4300144158e0b1d4e08822b2c41d006e213a293cea719b508ce513818502e22c7c511823301a20fec58242339d0206141cb8339061a23bc1198ae1013e15942f9857d01a50a3661382ab0835034e482879f1d41027e1cb830d030a05c40c4809f1c62) (ReplayFast.packedGroup 6 0xa3c656805b17e20a0c34882bf0989156e2ad8af7052e050c4ae4ecb960e1db45c1455b960e19b44aa855b0c3218cc4af4eb595fe05fc5838ab9108e36ec56481db051e2dc457c4b8b97162c1c4684b8b9d9623445828aff15ee2bf43368ab112aa2bec5c589751d6a2bec57f817f15fa2bdc4aa8ac91ec6257c7af8a8b156225547b0895f15e628bc31986909ebf0aa45818c23062e0c647014eb59ade182c31988671ec63d7c24e86911d6a37b27b1c86b185d3b2e57e8afb15fe3d8c7b28ecb160a2c1c5588b8b08ee11ac5ad860b10d2219c3488ded1edb2a2c75a4f659eda23447b18afb15fe2bf47b28b049edb23445834f679d32358c2fb4f6595622e2c0bf87571ab228645458b03092a13d27b1cafb11a22c1c5828b8b093a2bec5828ac915fe1d5c0bf847f06320c5c7014f6192aa19b44af863316113d7e5838b0914c50b665038c2705b2110202dc14315fe0a3c24e817f160e11fc2e483fd13ba28bc7018bf100b61464548821a9ebb2fc448d4f5b95fe0a3c5f88b709eb302c457c4c0396122f1a2cdc965180515e62cd8578979f241c5e789049eaf25546b4895e8eaf02c457c473d8eae1cf2454cc2303de22a27aac8f7163d200e7b588030a023c5a08bc117199d3c1e4c48f070ae516e676085b88a6314c448f4bc99b6a3982449c3c71c6907ae0f588928def2bf436b87b70ded22a60f685f089fb185c5e485ad1151130627e84c096432c8c590841a9ea7247c2b74f51999e202466648f78bd2245447b4d0182f6340278dcaff02fe32ac5a18f1a9e9f206c59c49f7851e27da7a6c6e3184d234657d8ecb160a2bfc655817f1e362d0c57c45af955a23422c1c5830b5d39ae3718ebc9cd31b6450043779c8217dc5d08e691cd60ddc51e4f4b9e8e3ac25d6c08f048127de6b689f693632c8c4d889b30bc62132262c1bd0392131237bc6f7175a1c2263acbcf18e93a2e28c8e8a971b2e342744f4981da258a7a3ce7717353d167528a709e87284c3974ef7963e30da768c5050106087a260c4f919750de645e837882bb05742604ecb960a152c57f4dff94e637fa75ecab9108614f274fc6f90881315662a821a9d3b211429e4e739aee35fc4c08ef69b8f3acc76241c19aa207046a949979aee1fdc4278a1d18a10de6354899686e738d41bc837284af095c12a8c56926f05d40b68cec84b336846d1893704b134467398d5096bb3cbc50a8f3085ab354416a8d528d9b1b3437c4b4f802a00345a74b5182d61dcc5ae4aab8022003c68845a9955616a229bc5370b512afe5558abe8d3714dc55f459b8d36166a2c1c69b0b052b665a88ad89abb2d4474f4b9b96a23a722b6c56d173513462688b9a8aff371c2bf4b6b9aba2daa1b0c361160133c624c8cf09d573af45824a5b9336296a4b4c96915f53a567688b009ccf3b2c5834d69855235a26bec1e51d55334674a8b0698b3399c582411b8312046a5e8cbd116092fe662c8afe955310042a78484837300440dc497d94a225f2531caa9160d2526010801d12910bce0b4816b05e510f621e8f1e815f02bc668459390ca164a50bcbf9160525be37d8d7c8337038c0cd414981c6052207ec0fd142d094e0e3825282fb05f453147018e0225ba2e7ceb10b9d117622d845d0ba93d062d984c49e7b077c03b821a9e7701dc4494c6398c63cc2021c043022a14e2796cec51d4a3ac2795c2a51a510bde17b82dc90db01ec4364073811201ca4b3c96714693146628896e9e23117422d841c9ddb3bb47974d4994363cc207dcaf91a9203ea121cafd03a2080c1214a7b94f6155233ecdab131103f6788867c805300a402280fc86e70dcc415482d9d4a3ab22aac5fb163e15542204573905a15ca793cb1f14113c960008f218c6218cc20d4f1d8bfe243278dcaff051e07641414f19917216b44584f179e3e2c0c7868825106139d63f689809a7725d42b5499f953a34ea380c98d0fd6267a378c9090e021bc22aac83b10421552702ce0516d52e8673a8ba09e233c1c6d54f0b8a322132784cccf022a333276ac5ad0e792d365818a4f169a1092531c0bd14c5045e66681171da93c1e3de8d8c9dff3bfc4b748f59e5e3cc4391846308c223d252ec91f14b9130e048810082f305e413e4161942220e4504415d898605840ae4f0588c2293a02ec05d01ad3c0e6f78f269e0300fc32d437791820ddc4b78edd1dff3b9c4cf4efd97d631fa359ce691cd61acc53d4d679ace196a66cca2519b1330e57f885709c12e065d08b8119853bee57c8ef9856a18da77bca170fd636aa4aecafb0076257277ac467083937166e2857e89bb2bfc2a681d916e110f626e843d01a53bce27c82209ab7356c5b54cbd86d232f2778c2b50cd510ee21d842f01a539ce3fa8d528bef39cc5d045d98bee17621acc35306b2260a1b9c3731c693bbe4b187ec83bb07740ef8414993f2bfc0588c9e861f0da4187492b92560be2776ced31e613bae3808f3712121bc2774c6db14261b343db86f8969708745a5821e938f1fb46c049c5938e27144264ee78fda262a772ce4b1cb93b8e4c5884e9dc33ab476fce7317423a62502cb1f140933fe130800519fd3b766a88d53037e119416a4a179b02285a656cafb051e32b2693c0330339285e6c58d271b2a285a76dcead1a9937066e085729db310742df830e9daf1fb46c08d9480e7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c2664eef952e2a645894d0f9a1e3bba2a9cc170aa517a62f48af69faf2f745154fd5991e1d8a09bc0e3026e19fa4fdc9fb160d3f4e556890a9fa321ac7dd4bc187fa36a258dc86b17822c6a300c86b0c012166152858085cf2c0c28a8b0305ce216224dc49b1be13f3e03d81cf0435385615289d8969b0bb45a64bab9da6385420e4b279d7634e45d548c1964e18f233bc8370cee229c460834680730a3c01c8e0a8153014c0544341807e0d027e6c2e307452a560828a949f97020410e4fc9856a2fcc13d4fc797e213ea7e2c49d16e92c9e58186cf151a2c9a646cc8d15f93f0e5468a2e9f832bfc2658d6d17ad061e5828187082611f26e1cdc3082907ae03c81ea9d9325d4556884317d10e4e2498ec8864f0c9c1c988a69a33326457f46799a3219e44e94fbf8b7e06dc5a5c08116953ef6361862a9863072c147888c946f28dc6184fbb960a127c23f4fb9918a11fa7dbc4110826138c6614eef9a7e2bec69589df1ddd3ed625584b119753ece38c85390122261c55889009bf30a4428281d91bf13ec60ec850501450b4e16b82d3099935d63ec8d749f5f206459c4fad949a39b2298cf6f0a62213a7d5c64d08353ea60ed81e50c393e9e583876d155e18727d2c54b15fd235e4cc8b028993235c53a84c9132a3a427d1ca4b0a793e862fd890a9f3f2c0c20e82eb0cbd00de57b8037020e03627cec0fd1b812ebe0928bae8f9b25d43e64f9b92ea1a7a7cccce70e313e5e1748348987b2bc42b14681918617ea1bacd670d010dce124824b06e60dd41be841c81331864407841a80db01b404c40dd80fe03720bbc31f187905460a8817698a712ec1898c529f2b2a345848a7c8b8f171c52a4f93951a33121f7c57107dd3e3e25a8c5290b32c0c0a188588fdb1bbc51887ec9cd72c142a5876699df02046a283ac874b2c0467783a481332c0404c8cef1f1d366e6bf85f31b362ad204bc6e50dc6253a035ca4b1cd501960328101012e01ac1d2406580ca01a41d24f9195ee17b44aa860c9f1f026403683a49f1b0bbc1d645a38a9637b207ecc8b1526351c6ad8d810b4603f42b948f792ca23da579c86115e53c1e3fb8f0698a336346284c6398c63cba7c5c40107f628ba66ac07719a915d62fc85749f1300342e0807b14a906fe0df89df15f53e1e04880f889c3076c2704c4395f60a846214b4590862d12762cec516092d5e57f82b517e62d5a7bbc20f03ee2dc22bdc57b1eed3e16583854b16f139ce57f82910396319251acca315ee2be465c8c41132d1fb64a98a348ae7322c5498d471ab6258c3f68e731aee1fdc2b98a1d1311312624e8c4893f3323c4fc4e219c422c0a229c14108a610927bcc5e3173933560a18cd488b72c1c30c8f7888af115c22d8cba9c7f38fc2114dcd8c32373212ec14104ba0862703c07d1c0d3e0e3828ada92cf28c44b3493f849e1be22d3c5e31a8114fe29f85a6849b2bf40e8851d049a09020c6c013002e063212bc807127d06de1b4836f04ad06d60ee8b72831b104c0c6417782ee06dc0da4c3d987a10527c0cb030d96284c46c4f1d957217ec78e855484af097c12b4913952e244c4964f7f8a460f742ae4f4f93363d3a6fdcd731bf611027bec74b0e213dee24f8a389c432a7471046c796062c7c4e882230d8d38865818a331c41382654889fa88d720ac704841c81f72be407d846a9ef32ab44664c03960e2a2c6014675960628cc36189a30ce93b866a58ee11d8134266848b069093029410c463f909218fa7bbc85b16253dd624f8a3886670ccc19b8b3084bf097c12d841c9edb21542444f659e7e2422112c59909e2089464145e99682209c2f48d408f371e6c4864e0980fa3822732c1771cc9326e57e852519353d860a0841c8b4f12642d34f5f92f6277c6ad4d618a9602c46b046d5946e28e235fc6d50d7d3c462ea8532831b12ec0c68f110ec535266a48f2e9e23061c20a4d6183160aec6b04c5f87f628e25efc9a718bd27ee50c8bdf13f536ae6d5857e96b715bc2fb4115999e333408a8b5a98c30dec12c4b5b9a6e3c4408b44738b6e1c62235c1150839069e6458f6080b7234402d40b99cee2b6202dcafd160e2abc57d805b15fe05cc5828f5f08d611dc239854f1eda289c4238ded134e26a458181db0eea1a445c581d318c2069c57b8c5b16b602e27afc05b160a2bfc57e8f7515f62bfc02d817315fa2e2c0d38f5f1ec93dd65818f5f05762be27b9c84f0f7a265a7b7c997131a3dba7b8c9851c813dbe3de884e9ecb2c1457d8b03092a016c57f8173051e2e2c0a181a7033a13ec13f81d703aa00944ee85f118452e2e57d849517153d864bd8d5a97172bec1478b8a9ebf2bfc57d88d116ce2c1c0ed8a8b13322f1c2a784fa9e97208c4454ec587f636a275acafd0dc61eec16cc7a705b21eba69ac5ff0f5533760588c2483db177c0f681ef0ab50b6613382d89717050c0d14ae197f631ec6884ab79e963b1240ec50103b213a22adcb050be21d9a0dec1bd19d913d615f827e898b25dc55b87e700110c2e22a8cb0837b2074570405b95fa2bec5c58b0515721b8c4688a4d160e2bfc0bf8eb51606125402d8ac908e613d46f68a270eea1864147814301a633740d185771b122bdc4aa8c61126e06f40e48d3480b72bec57f817f0dc6156c57d849515fe05fc58386e3157221ac1858c2307fa) (ReplayFast.packedGroup 6 0x18fe51b863e90eb2bec2cf8c32902f1d2c2d2874090232894734475591a61d547f147bf960a0c7c4644713960e2aec55c84ef03ca2bf237ac5ff122a243234ec4d11526322a349cb05063e1d8a33ccab91086280230fc4931609155e26584f288bb117465d448f8536123a271c41b107a3a8a262c9f500062c9a1f3c2bf0ce50e562fd88370f990dc624f881086832bf434985ff15721b8c38987bb08822c7c41d8a0a867b2bf455c8eb485732d4420d41af81063ec2044cb0709961bd203ac075011229520d4c13f169904e620a89dd0271068624e803b1325064e17681a1074105164308816818f25d443481a9128a06a415c8869108625d4578839515922c1406389991606124c2d98a4b114a0c4c2138340818f21a44218975028a06bc1f3886905720e545648145035e2c1457f819315f20cf4578844b06260dc437e8afb1c6e2cac0638f5a87cf292c452433d908625d452588b0828b2bfc5828af103520ae4434884312ea16cc5258145114a22c401f8313042e0dc41a08b33067a127c24e82f115f6164457b829107ce035457c43e79606021404189911cb623bc33c43958352058c0af894a86a70cd406a42c9859223521a0c8a5116205141b88340838f076c27141a9857221a422586330352071c57b8af9098a2c141ca83e715fe2c142a58b5f12662bc457b82a912ea2ab432888751bda28ac1a983170e410d4e58289991606124c20088430aae2664581840110862ab430f8b0508022664581839306a62b3230fcb01159a322446d836506c62d2479d890c8aaf1a7464c43e798ea2bf21cac44b10d20ae40d484c515e224cc582884312ea1efc0ed887b062e155c57e8a4b0ad60e54458837112a60f9c5808cc50c3d21ee5f88afe8f7f0aa431981a9038e2c1457c8aff15ee2f5c2ab8afd16920afc14885808e6b2ab46f08bc514551c8657f829117e219aa34eca4d1149194615f82bb1691187e1c98b028aaf18cc5828af918ea2bda1cac4c512662c144be8394898b2c1457c863315ee21a43058ac7158a2b241ca8c7515f90f5e1b28ff8872b2be457f863315ee071c0d48869108625d45568a4b116222942628b490dc61f8415f874119ba0f5c57d85571186305c45e83950ff6282c57688d6898b2be41548c3480c701e403183cb0c3d0ae65258975160a3ff457e8af915fe3fec4348843155a057c0b182b9098a0ae44ba8b051ffa2bf47fd8af715f22bfc4348843155a2b1c5628ac90ca205fc0c58afb0b6622c45a488c3116e1a72328cafd15fe02c43288aff016230d2328c5b316920afc13f44c59296251c0d48959129a254445888a51602131445b884312ea05fc0c58afb1692230c4be869c898b21ec2628afd0dc62bdc3288af715fa210c57f80b1057601347d98105020e25d439a88b710862ab439087e11626155c30b87bf08ce287c37c8a0b0dce038c2008999193a1454581487b92ea210c45888b3116e251c4a88b0112b22bfc57b80b1155a2d244be86e3057e1f843a085570c2e305c23382d715f6282c373829718b600d47f884011332076c0108b030a0e2d3243ac1db05223fca328cafd15fe02c45568291050a076c3d786510bfe1efa34ec7e10c2e155e2ff869d12190ae64ba8b051ffa2be457f8ffb15ee21a44218aad038e06bc0c985570e4e22c4564887510f60ae442188a515fa400457f42b996060ae457e8aff016217fc48682990a6a0a4433942b993320ae430b50018b161b8c57d866916fd3ffe57f80b10bbe1bf457d4ffd960a3fec57b8c7515f13fee4ad86330e4d3fe61b180f89e8b3d1476142b99606284c50582b9139d3fde200899916fe2c0a7facfc31605138e2718a2a9fe70aa43354c7595fe39cc5af8c9e971b17fc48a8ab118ea365a276cb07171a13b27f8c93d1a3e251c1548af101b92d36581841d08a22d327f7c9650b3e28cc7a54fcb9abe318a7e4cabb157219c457e4fc7960a102c3b140dd95ee175406e841c9f5f00fc2fa4bff85422ffa687cc8b1a1d20ce28a8fca817f20cc05f8afa88a72c0c59f8b7708a523be580816d02ea17ec4774f9b8fd62fec57e4b618a0207644734acb85322c7a263c313098d2af60488f9a807330c401c456d8ada354426884d51a5a34ac5b08d52877f2c0448b83be94772bfc582854f159514ae57e8abd0a55125e581849714750fbe1f78b009007200c5834bab97562c0a783cf070ae506f65808965037908961128afa93ef072c4fb415d949a057219fc33f15ed3e767e48afe8b0b3f1c57f40fd8b0a03f26e6c1631b993e3e2c28f9c9aeb35d457d4f899f1e2c127c3c1df1f1139c64cd8fae9ccb1db4738418d831a2c12229c453160524de7328b048b37166c580492d830a24da37fc92d1601139e58386ff09cd1eb63d68afc83d70e140f54c5398a62c1279dc2bf1f0d244e4898b0092cf1f744b341cf839e3cea593cb271d713d7e7af8e049bc337845834fed803a00640df4cd78046007c0df4b0d80762c320d1c519151a264466b40a9885202a40d14feb963e11047f4c83b1779176e58181431fd115d62ed85749fd312942bb4b59960a1d8c5ac8a389fcb3f9458344cf8926133a7f3c49319313f963488696825f0bc4171812f1601348e4e88d23140d3f8e521846c9fc32c142498eaa9f9b3f345804fdf933237827eec36708813f6e23389f49fb3)) (q (ReplayFast.packedGroup 6 0x8961128af69ce326a481d4e05a0122bfa652cfdf160d2a566528b049323007c7f846498c922bf2477ca8b132107360e688ee8ccb19945824713952a2bda1cac18907290a9e5568712827f0a9c09f4dcd83b63fca39ac735160d337666e8afe99831dcc6e641c78802071a431c8631ce12ad60c585c8926f26647d341ad95fe06b23adcac9126d06b60d68af88c6b2a846604537852e1d6a0d6cb051c0a1f2c15d8635203a2d7c78d8a9309a210040588db9209614dc6e28c7515fa362c55a8f5f1a560a44390803b2012127418b81f7034a06b44e74e059c0a40745af8f1b152634fc2b68db9209614dc6e290051b0a31d4828501da0922fbc695901d1e363d7a824ce05203a401454980ed1971407680e8db9209a361429b8dc51ce64142801c9dd1b51330680185368c6b322c8248c9f15fa362c6dc82911c0a02c454984d1209614dc6e28ab51ebe401469582850c6a2fbc5648cc0a09338146dc8b0518ea05fc824818b15fd412657e8d8b1a56407426a9049200a14dc55a8dc49c0b415470280ed197141566dc8d2d09aa13448268d850a6e37148288c7516091a7634e90551b721a6a82bc0ed152541568248b0518ea2be2829cafd1b1a1fac6d7505195fa362c3de8dae80ff041403f80e0a09f0bac4c1504d801636145504ab59b0a366455a504b8162412415a865ca093362c57e800b154e2a843de8d771b05411e4218fd298a31fdc628411d823a2bea822ca4d096a19ba81ec3f3207a19a2821cb0307e6346421a80d2a08311540694233971208cc4ee503f949627227c3c0131f0d40f616685aea0771b7c6644c6f83e631ba206c0f708193e6611a841a9ee71b64135c20704d529965258e590aa2110229cc539130e3e62202c40514c931467b98c5084670bbc1194cd5802a00340ee8cd4931f34dc784898f123d204e0598812a07311545274dfd94e637f209cc28d027140de28285011602206c58147d384ce2c7a003c7d3000d40d61de83a0a0672c1c782c5c116f1194657f85b31a06194457b80b11e0940c64358944a05f1c3c071849f08451c3601e803b0e1940468088b069e8b3a445398f44a05b2bfc0588c34840f081c452502b90be13f2814c40108f909c657b859f04e12e065c085f6a04f0aa413d502588361b0435e4fd5960a152c7ea50238dc63e8a810c50517433e9420384f2947b152c4fc44bf8bee2e8441a8a3c87bb0f7425f855ca017402c5804bfb97f631ec17c501f960a06443f24b298ffe000c61547fd960201ec3fe46218c2e188452585ad165140762688a93191531f657b808307960a4463e49938626062c4c94b7b93ba2dea80dc619160d406655890178d2228aa68dcd1b11992eee72c8bbb13914056152858090db02ec4364f1795762ab42734ba58b06153c2bc4929999e333469b86a51751200e24f8493093a2c0c57d87d917491f0e3e1824f15f914a615a84b307ba14a449446099e7e2c1458381d11ed6182478b83fb1005404e5828313047d110e221894ea023101c253500f85d61072806ca0d0ae121c657e852510e1402e1e58b4880df2fc4037500982e60a12097c2e5025e2c0a727c1051c9d1d6e0bf875aa00f132c2a585dea00b34fc4ef8fb0a007366c6e242d785ae0b343a04179851e05e2800ca370ab115362a689429ffb2c1449b8b8f18a5397e72f80989ff712ac2588b109ff32a2c4ae8b029003256c4004ff1803200847054d0f9a1e262a7f1cfbd08353f6e4138bbc9cc321047514b279fb62c9a672cafb0b22320a2b5c843149615aa58ac84319c92b0e580838516292b065608ac3106a39827d9cb0509761a4a4b1cc8b12c5273e582849d0905207e581881f1422273a77acd371e123bd448f4fb19a8e356a4e7c9cf1605169e57b89550c62169a16ec31705b93ebe20084071779232e52688d681cb110430b88cb0725015e02b85d501ca0e82679c08519e534c66988af69c3f387c5814f1b81da32e262cca4d18b11d3e0e2874f15f53c1614885809c5b25544af4daf9b3236ba67fcf0919fd2e4e5c989068daf1b5c7164ee39a1e3b8a75acb0703ca129a72dc2a90ef537c6200847e9b4f35dc3f5882e9a4f2c7c5054937926e2c124c8c51913220e8a49bc4bb062624da652c31318b132761e48df098bf284c36c86e6985b277c57d453b90760e5c191853a97db1cd4583448189022bf25ebc95b0e4d081e10388ae82c326640b04513932a2fb2253cb070a4a139a17bc513094d0b8617082f69773290c3034b4d8836201c73840ab9d720ecc75d406d96023514040806d01552d2658080830a0a3f324e9c4091ad9273e4e98bb9139d26264c687eb13111926124864896670da41b78e0a80a7050c029495d95f6050c4ae4b0d90221b647d18a4e85e7269c41f82f295af29342424acd81c6133250fc34b1631220e1e5803b1105264e24984bb091125f6580850907720e824acc347079a256219fcfaf067d25661a1803f130629624a9c6190e6902a669480a8929b369c58248ef8276329246dc1d312ea229246bc8c50ec5235658182ed1e091af65cf86bc91a70bc41778b03163e26644e648b78976291a332c31315ad126e249866483532bec24e89dd0286349a09fc3cf0935037609f81a900420372459cb0d15f51ebe57f854b1e35060e0c1831918591e9e3d782670f4d21ee582849318bd) (q (ReplayFast.packedGroup 6 0x2eda0a8c1510839417e4e38e7881e32c0427f80f0a0bb3a447a3505b91be110282ac5f71ab90fde18e83f6a09f263433e407185de13fc038504b96020f2c03c8f729bfb2f246fe50499d720eec75d50379c922e6a078cb0105de0eac1c984cf00e203c26d6c9c71b593c9e4e38e7495e72fa479349039afe2bca3e9c7d3120514be0fd903683ff07fc0f9870a829b05342974b9b9b622e6a7c4cb051bba3e2231dcb05080e18ea81cccd901a140de0f985f487572c0417784ff07553dce58082ef09fe0e8a42ecaf1128d206642e881898872bec20a828d18853bfe581845115c928161fd8407140a2c0a6afcafd1b1a1fac77f4c639abe1c8c3548c629bfb26947a34b5b96b63a626d6cd951a971fac70d4c4d9aee17e25bdcdfd1a95146e290851b162123ee0c88afe919f0bbc1a448a5810631320bdcb050026003c0bd8b7a90e341446bb8d9a8e6339246d6461f982a1bc21eac1ef191d0e264b18ee7109e395475f89290b0d04c600781e902610c2e7258978860b062c57f42c995fe2be4556861f15fa0ad40f28f730a4a41241828a4b134e20fc55e809714160c2c30f8f7315fa149415a81e520922af400088711ada0c1404b8975107e292c35889a714160e2443c816905910c2e580830b1606284c4f942c994962294358820704d627a47e98be90b6e119c36c8567121e1cc44678a0b0c1e0f54164461fa0923dcc4d38aaf0c3d1f3615f8af48c3f1b8c525883f14160c141788407206e187c50987cd162a23ec135461f9606187c81c430b85e2187c4e0830aa09305940b4816b013140f60f58c8e8b6312542d84f73907e269c4338a4b155a33244ba8f728d332abc34c5023811e323a7a2caaf2045155e27f85569bfb37f47a2501d8a3613e45d0484995e22512059c0b3109101ce05d81d700e52bd657f866b16be160240cc81915e9023657e808d1919405e05c8f0115b1404e4bd90051a593fce60b85e49fcf277c7a48ee69d0b09247424b4b84962d2a73bcd3f1ced2e6e7a38b9b1e0320d472e405395f60a3c0294b7589260e4c5ba8af11e010d0e24983429a770da48274c29949a3262143c17f051e0a1a4fbc17f13ed0d0e1b482eb06852f6e57b8441182e166461486ab0b992dae152827c96c70fcc25983131fcd21be07186cf160613fc14a451186e621ba285c50b0a212b9658183f301a52b2e500881115c925ee4bd8d5b16d62d8c4b14903957627c456589028fa71f4c4f849f392ea09aa4f8cabb0a4a28224f7c51d0a46315a4f6caaf202d17e673a8e1b1b3211263f590088833356c62780ec841b3b9c627898a83bb290c516846c832b2be45828999160e266c57f87af0a96076457d81dd032a2bfc2008999160e2c142a58b9515f21ebc57d81d9207a02444f989ef13da2f6c22c820d207a26645838aff088e11247f9420d9faa235c0088017139240cc44b8b010c0a17e448885fb1b0e305c80e41dd96462e7c681865115ee31d457e41959332065458289ed13e234ec1068b22832b06541898b04832b2bfc20c8afd207a404c0ee8b0113e6412c2008b9513da2c1425988d716b22bec40b8a39093e065420c8afd207a17fc1ca8440a027181459141dd83ba26648258b07080240f420c8afd0c0a2c8c2258b73160a005c00984b306263f5457f41dda07a106457e8999160e1814591844b0622077220cd04b160a2664583841903a2404220cc999160e07448258b050966100482a88d71332404c57d89f3209240fc81e905d164617e43028401209626648098afb16022c142599055209228e4583852509de106428c86d511ae02444f989ed17b6416c70f88210882305c2a886f9057e093c120505d8802412c4cc901315f62c0458284b320aa412436a88d713e627bc4f68817032a17ec44b505ba09626648098afb160227bc36585fb112d41661178806a0ab0c4c5825013a0262c1a5abc2a916ad41362db8686a09726645838b050a962bfa0cacafb12d20654461504995fe2c141898b949d6b17048214925924a305a490cb070a963ad248ecf0d1ad5216e42d8921123a1102821c52503a2408281ec9ef162921d63ec8874a077165c619502b92c63b9a486c975121940964ba902aa03b1b2c80cc7c30df138363188e0ca013362c7734ff38122181457c8afd056a07944a74e2b8d9638aa106cb0715fe152c22c8407062e2df418c85f10996323c57c848516e2111c22484ef041a295a5bbc86b062625d410348b19496210c458442588522ddc21240f581a238fc07a4e7995fa36343f58af39b2a36aa02fcaf30835017602f805c81db03b46ad8b6b16c63d2273bd0571a8e2dac8028d2d1e91069e57d8d2b13be069a731cc8b138e37064ef8d2c8c6b2a7c31a44a1a0ae12825cdce791735357673c8d5c95b339e456c4db59cee3572560cdb5158136c66da8e62994f329c5604dad994e398a2bfcdad0afd36666d68dc09b0736646d8456d8ada360a6c2c56d1b09002e2b6800a89a313446c14d8189a236124c0c4d1001502fe05f8980931702fc4c54c8b817e36024bdcc8b12f52a4e6458a9281db03b44bd4ff1893e293451c4989a0862c1207ec0fd131118fe31f8b02956b2ad45824fdf880240f27afd019160d254e4a98b069e371da48124b7b96f62c120bcc17915fd064e0c98b0089c7074c271414582d60512783c0fd1e0d) (ReplayFast.packedGroup 6 0xc5c57c8f9d08f62c3413541359606124c58082ef0a2a428409a8af8a147210c5dd86e30e5e19e209ac843155a39c45258aff03962c0c24982b5157a09fc57a8191031e04d44ee8fdf08b205760e989f2826b2c0c17785150aee38fc5278c9903fa04841208245026a0572850c843155a340c5258b030dc619a43378a4f1f7218c42ba8bbb15953d9e57b8afb1a7e34ac4b18e91152635dc26890131b3626046bf89df1cea1fac6d585a91d8e1c146dc85f920ea340c7668b0309262c041f985770276038c1778ae508aa2bfc72a8f6715ee25d457f81cb10be2be415a827f15ea2314697887f10861ac27b3ce411c9239748508f3f1606124c58083f30aee04ec1778ae508aa2bfc0e58af9056a09fc57a819105120a4c75a90a316062b9422786b71e1e3a4421e84b11ece4232851ca390be2116477d50a19abe41cc74c909d10d617c422c8a4b155a210c30c89f3213f1b6461b509d9e7e2c0c35b83f31e1e326462e843d03223ad48464a0195ee2bec57e8d031606124c58082ef0a2a2ac45008af715fa2bec6818ecd1606124c58082ef07e62b942bb8455027610ec2f884591df5280652588430dc62804334866f0aee293c58684590c6215d409d8a23088217c47dc8bba88772c0c1f98af915fe124c6508fb918ba064421d8cb8a1371e5c20d509994961b8c3374efb9562292c42186e30c32282a21dcb0309262c041f9857702761adc79f8e91152635dc26890131b3634fc69589631afe2bec4ef8e751b163b9c2bf8db90bf241d457f89810b523b1c3828afd05de3c3c72a8a4b19322eec21e843b212241cc74c908d03b21704810487795fe2d7c77d41798a2a2bfc0e58b4f02f11fe63728e808dd32bfc0e58a4b15ee2bec2cf884315f20ad442c885f12b6340c4ba87d10d621ecc72f866f10ee1ba2357c6af0ff11cf62d6873ca12f18143d65095a12232e2849cf09099142466bb884f19fe3142847ce910b9d42367528aa71d5a2b7c7604ae19b16365457e8e1b15c217e2809ca932025421e6818f1a980b30145834cf7960e2ac46f64b83960e2ac450c4a7d960e2ac45c1444395221db45578a7c887f10fc2214bb599ee2ed2293cadd1d32421a1b7c36f0a4d40a635a8ba48b9f395475285ce976b2bac84189271e5e3cc42c1846320521ad2550caff03c22ed22e7ce4920ea39745538aa11ad63a6457385f7124e006c8388579164e173a631cab118c523e649388f8a0ff2b746a68d6b1e262bac7918f3920fd331e3598ebe8deb2ae437a4b319662353c663428581620a12627cc4f12f53cd67868f34a0f70ce4412907aa1172c142a58b051b6b062c31d422d845a124237ac84312ea1bd24c2cdb5130a3c026b2c0b9202e26164c28d649a6b34d4220422d842e08b2842caff160a358457c43b59cc22e92187c30f075f0ebc1da8b10a0f72b9c84247a39e1e41ea3d0c7a10f4624027c6c4ff1f1940a626290288857124c21550899d4a2a82761cadd1b8e162476148f991f215e2843cdc71d81313e6278fb0a0ff3dac83f44a181da313c250507b9e2641ea418cadb17ca35ac41850859ed63cdc83fd07f0b05420e5758dee9e6b3cd448450819d322a8283fc9091cc1173e2e786b4a0fb1ad42c1507b9e1e2c0c7588c15121239842c1907989522bac67a86b71e3d40a66a689091e26305279acf371e533c4c7584ec79caa2b547b88ca695432a9c7568d6b15423b0e5738da5124e0ce42bc8f3711f13b066b58da515ce0ce46f7c9271e6e160c47cc9090d6916d647c8ec30b6916ae76085aa94ef29dc79a4ae99bde2ba2759cdef1e5133d667a8ae89d6333d47944adf9d663b1a553ceb115bd2a867588ec6953f2a7c553498193022a82005c00b15413da654f8aa0924f3da44934a8f9ed22a3a35acf690d693dae7b589269f973dac5474e619ed61ad2328c6fd0ca128162008a049aab398420d41b5836a2c1a4f6c9ed160d01b66aa8d4300d918fe249863e80e301c458045b18b622c0a7cbc631170d22964528b008d7b059c0b586bc828b05a40a2448f8a86123a202c405160510962128b0298bb31745824b6396c62c1205fcc8b017d0fe64629028839b0fe40e6439582e20e52660c16719811f0646287c09bfb37f483a4c8b92f6322a6adc6c51f1d0f9657e8ab907c912862508d5a919f1c1456e44a5894a233a728c3691f2d318e3028900918341c4593422d845a1c2a128ce5519722be4128838891573f2c3518c628a1f23045854491914e2f644554047808e060a247c4910a1e0f3e1e7848e905f17dc4178b808263104c098475f8be2220a128cebf1b42094463f46c58ebe1b147284f019b6a3c046ae5077999e1aac6664b3f9606140459f8f9e905f2be465c882ea0eb39545e4906c905f24a441750739c9639745c04b3f9606140459f4c959ee232526d1d0711d7d36866d187c31b41008e01180211c7541c60b6816f0d6541be0c281890d65006e00c801b1c7541b67a38f71206d3cee0a2841a858f0c5c36a4095812a0b1a728ce51037d0f961f28f3b018120c66d28f6b10612dde4218b7689e71474279471f85922f8c38f506b9572181458a5069960e2ab45c145dd8bba106a833ce751a95351e25f8e988833351c20c43e595fa2ae41f250658e5a106a6d6cd8d1b5a2bf2831c62f090e1e9282dcb3b20b541865818a9d1036)))) (q (q (ReplayFast.packedGroup 6 0x3a9457d8f3f160a39546a68a4b104a3b2455e8aad10862ba421f85cb0476249c1258ba517521ad44848f371d663c4c78a8f0d14ea124c5388a391d7e21ac18b8e4104d6168451986cb1a5d058678f8a4b133220947648aad15ce2cf40b08cb9204a1acc48f8e41099216d478a84331e063baa1e6c999157a0f3471e85ca8573009457d8af71a062d4415c461f9e1241dc5934527804a2bec57b8d0315fa2d4415c44cf9a7e3284695896315f6277c6bb8ee715ee42540b88531197110f67488a931aee13448098d9b1b7237146bf8d3f1a56258c57d89df0bf241d431a8ec70e0a3a9455389751d9a009457f8b011caa2bdc21e81cb056a2dc413f9027054a02ec05e84cf15f62bdc0128d0316a20ae2267cd5f20e63a647568adf1b4a16ec1d98e711496266455688430d3e2cf4579826b0b5a16640e988a7045e12a611385f487670a4c14481cb1e7e2c146ee847d097a0ecc7868d4d1e263acc09384cf121212a45d286b51d6a149470981571c65133e4128f36897b07346d4443d95f6009457b8d0315fa2d4415c43b39d723aec1d983bb1ff50ae683581d305710f364ba8a4b1d922ab48238b1f213e1ffa15cca4b156225d483588431df6284c135419d95c206748338c45017d069672a8c950b0d049e4128cf481e3340c15c4061923e262a019cb51213500960128b010abe2c12012c0251609009e5388d6b1a9a29d45758f130866187a012cb0316020bbc57f802703b6145457b8493004a150c2a48b5f00c2050c1478b4f11ce176c51f8421035211e44ee8d030066113c0d28afd024e38d41b983c30949018657f80251d222a4c6bb84d1202636e431a8d9b1b8a3b1c38280271afe34fc57b8afb1a56277c4b185f91d9a2d7c2a78fa51606124c58082ef1a4221ac42f8e41033639c455681d3047a2c52012caff004e076c012828f02fe2dc457c40259606124c58082ef004e145457b806114de0fec2028e43087a1f7c2b183cd12b62b0c2f880f1004a32fa21ec02700c229a457d8af71a0610f453787750ee6074c690443d95fa3d9c58a82c91ce23752012c0250b8101867488a931aee13448098d9b1b7237146bf8d3f1a56258c57d89df0bf241d472a86351d8e1c1457f8af7087a018457b8afb15fe10f4681802716062c04348844f00020fcc657813b1ada2be2030cafd1abe41cc74c8ecd0fbe2c0c2498b0105de14547878e911caa25d45eb8f3f1c8212f4581849316020bbc1f98caf0276427443580610be112f678f847b0979018642480610ff910f67488a931aee13448098d9b1b7237146bf8d3f1a56258c57d89df0bf241d472a86351d8e1c140138af7087a3d9c681844f1abe41cc74c84cf087a3d9c37444cf9c823c7c581849316020bbc28a8f0f1d22395479f847b1d9a12f68468f2f1e62118c63f84c51d7e2b746e38a731ad62ed223dcaad1086292c7ef8b0c889f1dd413a8690887b2bec581849316020bbc0138af715fa1dd4681869104ea2b9422a8efa84eb20fc13a443b95fe0a3c25e42758c3204d65258698804f009c5808b05160e2bfc0ec8b030a2a0fec2a58dc907060e1464782ef092610146d44027960a04d457f8b03160214540138d2b169e176c4ee80bd15f1009e09a802715fe2c0423d8052804f04d45808aff087a2c145818b0105de145413a83fb1c86124c068840515fe076409a8af71a061f7c5eb844f026a2bfc581849316020bbc20283fb0a2a10ec60d8eb5070a009c762444f9ce2292c164841b08b215d476285f1032209a42e0806d01e233642728a6d0b5d10f60298b0488772c0c58083f3195e04ec28a8a3f026a2bfc766843b15f202ec2f8427595ee04d43ef8aff17ae390479f8ecd1606124c68189df16020bbc7488ca1152635dc26890131b7218d46cd8dc51d8e1c1428a8f0f1caa35fc69f8af9017602f44ee85db195e293c71f8d2b0276258c2f884151b5217e45258c99000209a413a90751c9210f472e852702422c0c2498b0105de10f457f8f3f1d9a3a445498d7709a2404c6dc86351b36371476387050a2a3c3c35b843b1292113c25884cf2119149e73890a1155a210c20d8afd1b1a2c342ba87eb132220bc2628e250a4d133e2678ede833b352c57040539606145457d849502860b9c0bf828f169e014c0ce802513ba39bc5f88423136e34a466f48779e1e2c0c7898eb3182a242435a9079174904d65808135160a157e5818b0707f60bbc249840515fe152c7c29033070a06447624135960a2c04581813515f6176c57f81a995f6124c28a8cad169e277209ac1351f4a2c0457f854f035234ac2ed84010abe2abc515455f95fa21da0d4ce91152635dc26890131b7218d46cd8dc51d8e1c1457b813515fe340c4ef8d7f1a7e258c2fc81a8899f072c1bd801b1b3e382a23dcaff1d222a4c6bb84d12026366c6dc8dc51afe277c69f89630bf22bdc68186351d8e1c140d4cecd16be153c7d28b0309262c041778f0f12ea348479f886b10be219c720819b1e3e39c45258843083618c42af8347099e14b447a908e83373cfc5818f0f07e61adc241843d211d060e2fb8b8118c2213a09ac135160905e660b819a826b2c0458181350bb60b9c525851515fe05e40bf828f169e2bf470181a907ce1b8c8268182826b2bec5008af71ece292c581849316020bbc28a8aad108625d409a886b0632) (ReplayFast.packedGroup 6 0x258c6dc8afb13be35dc25e8d5f202635fc2fc8e4b1caa39745c08e9915fa1fac6c68f3f19722be454984d11b36371483a8b0307e6009431a8ec70e0a2bdc752899517ca3ab422981a509ca41dc0de84508a3f36947878add1a9a162443b445395fe2c0c35b8f0f1d4a26545538a710b7216242d58cf51e2621dc7598c151f4a1bc47998a791d9a29d20dec46708a6390428c81bc897b2c0c2498afb15ee340c0128b8d12ea2ac43368a4b1df6186422a8ae505e2203c04c8691173e25bc5dd8b9088a32c0c2498d371e12403c77f40279e3e3c3c5818ea5132a2a9c01341bd8bf606f20a9c153160910b63ef8d5717b233ea20bc2751fc9092e79782f9082e092c41941a996062bec0d485da876732bc09d8da8859f14c40b8909082a72be40128aff15ee054c7388a4b155a210c16781d90f5e0b2457d89750ad62c54764871f0836024457e86310b4e0ad46b78ac5158e29b450489ff104e1e946f28b030926136c125903886ef266457942cf82a62ab45258f1f004a26547528a931aee13448098db90c6a366c6e28ec715fe39546bf8d3f15ee25d44aa88970ad62c5447288e31cbe19b4318823d15fa36346368c1d13f61fac2648d951e1e3cfc5628ac715f634ac70d85a712c62f246b28ecd0ef622ac56d83771d8226145f24153804a26547528a931aee13448098db90c6a366c6e28ec715fe39546bf8d3f15ee10b40ec8fa50f5e2bec69589df12c617e45e48d6515b6114415c8afd1abe410c29282b520e63b341c1838502a612041678985191e38ec7208be517960a0c75f8da5017a3a6c2dd8ead0765114621684071f4a1414581829502761144581842d080e124c068845515ee1ebc57d8d03004a19b477d445195fa410c75a838511f612f221ec383070a323a216c02515ee1fe42168aff05722bf415a8975087a05fc2a78d9d0c6d10b657d89df1d4a00944ca8e5519422a4c6bb84d12026366c6dc8dc51afe2bdc3fc82b91b1a365457e87eb1c362f2431a8ec71aca2b6c57f81cb12aa3b3469f8d2b12c6357c839898517ca10b42a7868d0c1632e4720886b09ca3024219442d9d922bdc01287f915fe0ae457e81cb056a0b3c7208ea5132a39546508a931aee13448098d9b1b7237146bf8d8d1b2a1fac70d8bc913be34fc69589631abe41cc4c28be50c6a3b1c6b28adb12aa25d4766842d0fbe40c42198ead1d360942216caf7004a1fe457f82b915fa072c15a82cf1c823a944ca8e55152635dc26890131b3636e46e28d7f1b1a36543f58e1b1792277c69f8d2b12c6357c839898517ca18d47638d6515b63b3442c827b118a32043fe83f315fe2bf415a81cb04f6063c57a8da50b7636e46bb8ca112c6357c3f58d8d1e7e395428a849305de147c2f8808f197209442e58e9b049607f47568ba9085a353422890930d65147e149828915fa072c72a8c99086612c47568e9b1d7e2ea46b1851f09011ff65568897163e238c04342cf951625544ba885f0b3e28cc4118e5b10321ecc7f788f710b22e7c16747f995fe2c0c28a849307e60bbc52787f9004a2c0c28a8a3f15f62bdc68183f305de124c52784550cda3bea3fccafd03960ad455e8439086e253a15cc66d05722bec5a880f181e2074c66d43779caa39047248e5d15fa1fac6c68d7720e60ddc6168d5e8dd33b9c7cd884e8d673c54759882515d237ba2dacd4d1e06209484141619a2e106a012cb0515f200942da882514963c7c5808e9102c22bfc583854b03b22a4c6bb84d1202636e431a8d9b1b8a3b1c3828e551afe34fc3d78afb1a56277c4b185f920ea01ac57e8d5f20e63a9474c8843154e3ab456f8ecd1b4a16ec5738f3f0c123dac1c18385174a323c7308bcb121202f46b68f37162e215419c8abb1e1a1fe429e45b59602058457f8b070a96076428284ed080e0e0c1c284e7191e111c23e452795fe0a3c0e582b51a0235b457a44e59a7e139466b838889cb395469f8ebf1dfa0e2221ec2b909922bf20b0c161004a2bdc57c8aff05722bf40e58975051e2c0415a84c915923484582886b10be1ebc2a1854915ea1f7c21e84e515fa072c6808d6d05c62cac1b98abd1b0d10f673889990d3e2ab421e894a89932bfc15a81cb09f62c1215ccaff15f213245648b050f5e34844348867057113260358af9087f2bfc5828c2f02fe0c6418b8f5a82c3058457c43cd9ada09fa0b0c025160a2bdc4ba816115923e94690843f1d222a4c6bb84d12026366c6dc8dc51afe34fc695896315f6277c2fc90751caa009457f8af71a0605845828fa51592348443382b91abe41cc74c8ea51d5a2b7c57e82b5039621ac31a8ec70e0a2a9c7668b0108663ae475d83b7079910fe7388999155a1a7c0e9843d847a28aa219cda50b762bf415a8f3f160a35344128abd15d210fc11d892719322e942498f350d690ae65648f5f0d222f7467b41619d2232845498d7709a2404c6cd8db91b8a35fc69f8d2b12c62bec4ef85f920ea18d476387051d4a2a9c76680251e7e2bdc72a85270fd60ae46c68d5f20e63a647568adf1b4a16ec0b08e91152635dc26890131b3636e46e28d7f1a7e34ac4b18afb13be17e483a8e550572357c8398e991d4a3ab456f8aff0a4e0ad40e58025160a10f40c78191118a18d47638705154e3b345808af71d6a10cc75c8ebb076e0f32219cda50b762bfc15a81cb12ea)) (q (ReplayFast.packedGroup 6 0x29cc58089951e3e2a4c2688d9b1b8a40dc6e385b9067218d456087051e7e009a087caf9021e37a2375cb03199e333469b8f090d4a1bac069842505d63d82375cd3717a633647f4891e8dd318c430c44819aee328457b8ebf090241bc2338df314b906f66cc81bd08651b4e7388d0310863cea0bdcaf702f62c0433686d3018e1862369c17b0dc63322355c8410d3105ee57f8b051606124c01283130ce22bf40bd8401084e28e45268af9056a2c0457b895512ea340c55e836306ca14c430c81011b3a178c2d387b30d56297c44d88c30bf914c655e83d682f72bf43f58d771942404c6bf8d8d1b2a00945818b0515fe2be40bd84330cfa2a4c2688d9b1cf23a3c65c8f3f1b72213c7258b9b130216a456087051a560ad40e58af7134a3c7c33889df1a7e332455e86e50db2379412486d31d9a15bc76f8b011d4a14c2369cf09123e001404646bb944628947a946b395ee18c47bc46718ce22be2191c83b064635c2338cafb160600945828aff16fe05fc1fe817d1eb505ee0bd8b7f07fa27da304caff03960ad427d45b58526315a2afc60717e913d63758b06890335dc75f8023003638ec1308480886734fc21942d785ae1102240cd370b0d007e57e82b50396007c010848116aa0232267cf0f160635347898c151e461bc47998a771dda29d47f6858714e10e3e5ad8eac859f2c0c28a8a3e84633afc6bb88f50e463fb437441539aee32844b18ee7059e2bda012c153160e2bfc012854b1609009657c802504620e3c267802502a62c1c58287af15f608c41c78a4b163a41ac5cf8bba899f01ac52586e3032a157a264cd2508810e3e72a8a931aee13448098d9b1b7237146bf8d3f02a62c1c58287af1a56258c57d89df0bf22f2431a8ec71aca2bdc0128231132a2bfc57e8d5f20e6261456e8f3f1d4a2f941c7840712421aec7478f0d1d32162475685b916ba33d47b585831cc2242479b8eb11e263b346a6438f932a3a945f28b070f5e2bec56e8f3f1a0625d457f8f1f1496210c41284c90a0a3b346d288310b761824786838f07060e141fd84f5191e2ddc4a644c99086292c7528955132a2c1c7478e991d5a16e42dd84cf1e1a14041fd84c9054e284c4e089bd1f4627cc42686df0bc6074a2afc6f515723bda267cf1f20f508c60a98b07160614047878a931aee13448098db90c6a366c6e28ec715fe07640128e551afe34fc4ca85b515f23b344ba8b050abe0fec3d78e8f1d4a0e542778afb1a561c144ef896315b617e46b5907517ca369479f87a31a9a3ab474c9073099e362c29282390462121c78f8de5122a292c4218831182e1e8476a87228b6b00944ca8f0f16062a4c6bb84d1202636e431a8d9b1b8a3b1c0a98b071caa35fc69f8afd1b1a1fac6ca8e1b179235942da8afb1a56277c4b18d5f20e626147668b050abe0fec7478ea50d763a645f28f1f1d5a369419c8f3f20fd16d65838aff03b22d8458284fb045619c20decd771942404c6bf8d8b1b2a34fc0de8af68aff35dc65090131afe365454984d11b362bdc6d5857f08a2343a27aca4b160e19c41fd849315762fa45868b9089932c1c33889b113e1114e72a8dc51d2e41b47a38e1b1b4231fa224cdab089215fa219cafb1a56277c8154145907a051220bd0731d31054e0a98b04857316b4371903f034a231427a41a594961b8c343415395ee00940d282b915fe105c2a78afd02a6132457c415395f2054c7478a931aee13448098d9b1b7237146bf8d8d1b2a2bf43f58e1b20ea00944ca8e5515ee069457d8a8b12aa24b46fb82d51a7e34ac4b18d5f20e63a646e38d030c6a3b1c3828add15fe072c20b8ac7158a153c15a843302a63a3c72a8d77202635fc6c68d951b722bf43f58e1b1a7e34ac4b18d5f20e63a647528eac886710cc5378a6714da114c2928af71a062a2c4aa85b502ce169c7068ce10f4a23f45258827141516d657b8d030d65114e57b8d0314961acc38f85ae88673b346d285bb12ea265479f8955151616d478f84331496266458e886b16ee1ecc3a884530da6106a38fc8270b4d1ace58e8fe2882f105c01281a505722bda31bcce5083516ae0c78fc6839b063c0e64417882e054c01281a515ee2bfc58289550ac60aa457e81cb15f20ad457a828f15f60a9454586330c622c246548a4b163a2af45cf80971902114e4218aad1c3a282a20bc02515ee25542b1863104a106960d28b04837b114c57041a595fe009457b8955034a06f40bf85ab0a9e3e942b1842d15f218c431984bd082e2bf22d5c1bd15fe0a3c0bf81a51496009457b8af916e2072c57e86e309cb031c2724531954e3c3c5818ead15be147c7608eb91d7634e449541bd834a009457b895515fe06f42a785630c62094673881d30c1506f676681531d1e34fc6508d2b12c636e457d89df1aee06f46af90131afe17e47258e551cba2e0474c8d8d15fa2a4c2688d9b1b8a41d457b8d03034a3c7c78786351d8e1c1457f80251d4a26547388ead17ca3cfc2dc851f06720b24013841b04a218c45eb8e40837b2bec57b81a51496340c37181bc89cb19b433741bda0d619ba0d2caff034a0a3c0bf802515ee2be40de8afd039612f45b8854f085912f677c8afe88a725cc70d8451a0ee33fa0dec1a515f21ebc0128af712aa2bfc4ba866d087e153c636860b0c66219c7f241a582a63a3c69f8ca11a56) (q (ReplayFast.packedGroup 6 0x2bfc5818027160a00940148b0707f62de41c28383191e0c4c4a64053863e1d92014c05315ee00a40898afc821f35dc8098d7f1b1636540de8afc80a700a457e86e3155e2bfc58180270a2a2c140128afb00a62d3c0bf828f1fee35645c583e7021e0ffc18f87db0e7a0b620a9c6330c620d5c08ec6ab0835044e8358d03213101161cb830d064500a657b80290fbe2f5c02240ef9e5e3cc46a48a251442275c089404596062c1457c8aff005202ec05e89dd004a18245568af7004e06a40e5851506260bbc2498caf185238fc0698fb901c604ec6b6800101de1b8c1ad82a50fae1f744c884a3115a0f0c64c84b7095a38d44dc838b05fe0b8440886e7008a286c08e40ef99422a4c6bb84d12026366c01280291b72371431a8d7f160a009c57f81a913be34fc57c86091a56258c2fc8ac11c8239246d890171606124c05d80bd13ba0bbc0698313134a3a9465c81cb0fd63b3478f85151e1e36346af89790bee3c045538d6b01de172479f8c9904d212dc256899109460454456858707863a6c71a8ead13722b7c1cd83911b4a3a4475c833915d6133a077cd77202635fc57b8025160a009c57f81a913be00a46dc8d3f15f2182469589630bf22a4c2688d9b1b8a39047248db1134a357c4bc85f71e022c0c05d80bd13ba32bc09d8d6d0c6a2b0480b80e30626124c7dc82ef01a6145471f8c2903963b347878bd301de235451180451d921102077caad1e3e2ef40778a06823b2884089c6070e5d011600188b5054a382a014caff15f20ad45828b0300520ff457b8027008a09fc64781cb0a2a11640d48b890802010c143885902261d1c7388cc912ea3b2443086170e3622c2089c11d01c639c44ba8d031d92218408982f30835044e5258cc9155a2c0c210847b0c2e23745328733116101160148401008a36343718cc8808b2bfc57c82b504fe0094582802715fe072c57c82b516060bbc189802917120ff42008043155a1454647807b011e3a145978153008a34cc5d58843177900a657f8af9056a00a4021c8c504fd00a657f8af9056a09fc0128b0515fe2be415a838f191e023c07c802515fe2be415a8b05071e323c0478b2f15ee009c0d480290b3e072c42c8287160614540898043160a2bfc1c78c8f19922bdc582802715fe06a422c8029155a1b7c38d88070b2635541868ec9182d044e03d81cb1606145408e870f0472038c7ba82ed1f9e087425b84ad10560a4c0898e3480530e3c57b8025160a009c57f81a915f20ad40e58859050e2c0c28a831305de124c6578fb91c7e30a407188b502f2054c6c686e306b62104014417995f20ad4647827e82a732845498d7709a2404c6cd898115ee0094582802715fe06a44ef8d7f1a7e072c57c82b5050e34ac4b18e75089216a47208ca70fd610cc33e8e491b62405c42c80e3116a2c0c24982ef0626269465c886d011e0e14597804502a6369c66787770d4a00140bc834282a73c3c7668ea5160623d47208f1f12f217dc79f8152871f2bfc0128b0515f20ad4581831d092614c464c435b8dc62ab4581851515ee124c65780d31852038c6c48cc1116a0d6c60b84410e8628943ca86f886b72bdc2328797115a106c57886331cf5010e57b859f12b62ab457c89a906ae09c452c865b182e02140028e850086261c32b905912890d5e31986e881df3a9400b801105fe279c2e08f311e7e03ba11cd02f023900a60698aad10222b2c373872f08ca261c0148b031da6145433d88d51ec1043e5818b7f15f5010e0878043083905ee74c8be51d5a147a0a9cf0101df2a9c760908d0a262f92013cb03004e2bb4012402795fe2c145818027160e0fec28082a7160226547528f1f02f6277c65c8af91d1e3c3c0128d77202635fc54984d11b36260469f89a506263eb40778afd1b161b8c6ca857f0b5236e43d78d2b0866054c6cc8e4b15822e6c3828f3f1d9a20c45fd8f1f1aee328457b81531c962e6c5f288311b4a3cbc79883391b12289483f891f071d03be582802506262c040138b0315fe2c1c1fd850103b213bc57c82b501de08e473683571cb60f5a1abcf3f01de3c3c0138b0516062bfc7528b01132a3a3c5498d7709a2404c6cd8db91b8a18d46bf817b13be34fc5838af90f5e34ac4b185f915821c1428083fb1d9a009418984931f723eb41538f1f1c8240dc4188f2f1e6228944ba90a281df2c140138b0715f23b347478ca1152635dc26890131b3636e46e286351afe05ec4ef8d3f0f5e34ac4b185f915821c143f58b01132a3a9478f8cb91e1e2bdc6c68d5f1c962e6c5f28da506723cfc83f88311d5a3a647978f310d762e02054cb0307f62bec2d88a1701de12540a1850103b205fc14780a882f7009c5838b0515f61ebc57c40f986b60d5c07c40279606009c5768024804f009c3718aff004a05ec5808b0516062bdc1898fad09c9009e57f802702f629b457c8b010ce225d46ce467182f600945828aff15fa2be415a8b03062614c443d4027804e2bf43718cc8804f009c5808e5b160219c40bd8af915fe009c15a81d915ee216435986d2804f2c140bd8b0115ee2c0c57f802506263eb401386e309c9009e3f58ecd1e1e3a3c7208d771942404c6bf8db90ce2277c69f8b0502f62be43d78d2b12c617e47248cb915ee2ab4581850107f6124c012831315fe3eb43758c5112f22e0474c8d8d0b0e) (ReplayFast.packedGroup 6 0x289a146cb05093a0a3462e45f9804a2bfc0c584b508fa10242fc46bb94d61dc43b78e311036138a27ecb9f09f9196e811865a8d5f1db43db8c0e803f006400f430f85d20c3a078cb510cda03c22f5cb070eda3f0a2cdcaf715f61f645488965183217ac2cd8d728d572c1c548876d17051a3e4338cda8d07074c690467d97761b5c220467b960e2ac43b685308b372bdc442859a8ce716445b746718e921d3449244a18942404a332cafb0d9e235c36a8c671535198e1898c488bf317e40124047817a011a32dcafd039609041018af48c7b37744e7460f95fe09fc05e8f5a8bf32bfc582818b12fe05e22e9caf70fb2167c4ad83e08b9f256c34645b5960e0d5c7d3430d861a11022c9cb07133236ca2bfcc4d03760bca298cb070a6228aa2b9cb0715620a1c7eb8cf6837b06f47af456795fe16ac13d89d30ec514c65ee8a188337008c0cd44fd8d8222d214fcafb1a061f644ba885f1a2a306430b84fd0d622e8c41e86630836421c14f88b4823b186408e451f8bda34c2289cbc304f513de6458d9489e71f6436785d289cb308481344cf960e2a3449b44bda0e227d2257cafd0bfe1ee43d644a39496210c59e86d908023c5c7d14495904a2c0a245c3b31b4911ee256848b1931116e27b84f288a321d457d43e195ee178434743d789663c7a1d9c82d15bd0e6e3e187c4871f293459e42f982e62be2157c4110826323c12fcaff1ada2f2a0b9c2a516e1009e57c8173004e2bdc5838b03160a0fec57f82510a962c6c3ef80bb0766092e7168b0084730ff44a64231855e2bfa0bccaff1ada30d20b9caf7004e2be40bc8b0315fe0a3c0b98239049625542b187df0c6618c413486190461092e0138b0107ae2c1211ccaff05760a1c1418673160a07540eb80bd200508c60ed81cb03b2346a0cdc01b04be358a0c1c13b03aa295a0bccaff15f20e6c0138b0315ee2c14249817912aa060c2b187df0c620944690886b10ce074c4ba86310c661f7c582818b15f62c0c7648357043a210c22d89e9208e378457e825305560a742b38911150e1a0c822860f19320f841f986690ec2290424b863c83072be40138b0515ee2bfc5818287186a1f7c05d80bd13ba2c6c71641799a562be40138b0515ee2c0422882871a42219c434886b12ea3e9457f85430a9232845498d7702f20e6c7208db90d3613444bd8d9b1b8a329c748870516060bbc766818b09263b2434f821d15fa36340e5806103060e3c0cd41838fd62ab44358a931aee05e434d84d112f6366c6e28ca70e0a3cfc7878b031e3e060c200824b1456173c11e889908360aac33741839e3e2a4c6bb84d112f6366c6e290371c9205e434d8ca70e0a2c0c1778b0509263cfc7878c891caa173c0c18d3905f108768358fe483073c3c5498d7702f21a6c268897b1b363714653870515ba35ac72e8f1f1e7e2c1465c8af91606120c06984af022a140c4c58183109e3a64844821d046208e2228cb0515fe30d405d83b2885b2c0c1f98cae87af2c0c28a85db169e0b9c1ff89dd1ada011a1cdcaf7004e2be41cd8b0487672bfc0c58b03186a02f44ee83b28737256c42f868d12ea0a1c4a287df186906a64b18d7712f635fc6ca81a887230a242da438f960a0fcc644426984d22bfa1c5cb0309263bfa179cd771a5625ec6bf8afb017e140c179435b8526128a191c2870cca0c1458242f39c3631ec6bb85f91c363e6c36242ed80362302118c00304610a1e6f58afe80a72c1425d818b00a506a677381a880c335dc65c80ed1afe365457c8ca100c2386c6cc800504c23c244c54269851e3812089c54b022501860768d7f19422bdc6ca8e1b1b323684030425195fe152c61a42399e1e2b746b58f1f16063b0c10e8da311e9044e1fd8992804f2bfc0138113160e152c58241a999722be46508af70cfa11442b9417b95fa36343f584330cf900e665e81cb0071044e0898b0482f313444c04167999e333448f86ad0d5d044e57f8b03004a2d8c7528167132a009c57f8a931aee13448098d9b130205e47208abf1b7237146538ecd16be153c7d28af9004a26945818d7f1a7e2ab40bd840107fa0ffc5138f3f1ada06a425e8afb1a56277c4b185f91c9236c480b823902262bda11ccd5f12f217dc7808be50a3e3ab474c8e8f11ca225a0d4c02715fe059c2a78af712aa2bf4336825082f72bdc581802709262bfc2a78b5f02ce009418981a915f20ad40bd848283532bfc0b3802715ee25542a78afd0cda09420bdc42d0a61059e581816707e62be41ff8aff07fa35b40138f3f02f22c040d489df152635dc26890131b3626047208abf1b7237146538e910e0a3b345af854f1f4a00944d28d7f1a7e2bdc7528239097a34ac4b185f91c9240dc0898d5f12f217dc0bd423995fe059c58183f3160206a457b811315f9059e57f8b03004a2d8c0128aff160205e47528a931aee13448098d9b1b7237147488e411afe06a44ef8d3f0bb634ac4b185f9206e39244c08abf194e1c140138ecd0a9e3e944d28af70226357c4bc85f71d323ab456f8f3f02ce147a0bcc17915fd08c600d8230843b3c3c5818dc714e636946a683391e262bac60a88f882f305e458241bd82c6057c319880482f7059c0bd417995ee009c4ad854f0d19059e78f8f0f16063ae475d8d39132a248c17c8e91210100a60b387730d2d009e581802515da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284c42a8703125a1b643018c6909dd196e5828b0307f6124c2808a4b1086196c5868811124b0b94214820f0b4123fe57d8a4b16022bdc4aa8a9d0ea2284c49686d9124a30da35fcb0115ee25542f68b050f2a2c0c3738a9d1bee21443a886cf142624b460b88ff0db21be43be8e0d1646106c5cf86be93271ebc58246cd8db2284c3a386cc8a5b072c1cf8b04870335b40154101961a14b41c08acb0e6e124207dc0fb02011f063e086fd0239118e7978f310e46118c4bc4991908220e24c5c6651ad63b7c245882c929f2bf415a8abd129d26165838771145d25e6582831315ee11942f385bf16e921861fd84ff10c22c344f9490f9f0640dc48749719902231412f48f194261b5a186cb03163e2bdc57d87d9160a0c4c54689990a1e2edc1c7830c84e3256c13848778cca0f22116c97510862bdc10382170bc2074a0ffc1ff045921a657b881b1ea914be15a8af702da05c42978d6705523c845978001011e3f822dacb07155a2bdc7658d150c31134e5838a9115ee2554582817f047221ac4ba8e2d09a616d457e4239960a253411c8b07160a172474690688d832c1c5568af7050e37b44348d2089a72ab458286c102fe134c7c580bd1d191b063b38319062e2d5c81846bb960e031c5488ca50d76164a30ac2b515ee255457d87d9160a152c2f6816d02e214bc6b382a91ad2185459788c50322023c45a84150d823c923e2c3fb12990ed657483b48ddb1f543e28ba48c7b0c4c259863c8c97270c4dd87108ac32c042f686cf138a13321cfcaff051e05fc5b8430396022c1c57b895516062a2c4cc85ed0dce1f64325864d0d9e19cc4788ac7158a106c79088771c62169c516861d0ac20e7c18186ec92df100464c464b96022c1c4cc8af70dce19cc325482d867233d44164965899e2c0a1f0cca115ee386c4558df307c125865828493118a3ee4021823984720ffc6b6494b92aa158a043c81b010d098676f8261109d0dce5838b1d1ba109061b98392840b2bdc57d87d914962bf40e582b5040a2bdc57d87d9149626645468c8109e6317c6f28c92840b15dc52780e3040a22d46f2824115762b2a49bc27f1eee0a0c05d80bd04222774211437596022c1c5488fa706ea186211cc239160916e63828ead17ca35ac6a685b9092b3ca424a467395ee2554339492795d220b63fe882d2051125649b89271e3e1adc24a47e78fce18a23dac7b50fc231ca269c3ff07fa134a495cf0315d61f3c495857892932c1400b8bc0924f2ba449344d397e6134a49bcf0315d61f3c2c1892b8d6a20be3fe882f11c6302a434c86910ce38c2493c7cf0ffa41f2492caf712aa340c59185e30b8a21344d6880e924710044cc8b789147228c44d894492433b341e4490f97ca0f22275c6e309d5242657b8d0311e923e657b8e6b1f72320247bc3390ff923d658282c91f55239658282c91c61238e4128f0e8017237400548e18ada002a46ec8311b09235620c8d84815702ac8248d9e918f23845db48c1909e1fe2458cf271157352c8048d9884c3008c00d826090672f941d989951065229e3978a0a911331bc10587408a5f05bc6378bda895331bc52942178a5e229c10b84a8910b2c0454e8b3d0bf920e65f48fdc83df2bfc0f780bb04f5100e6c48d34862b100c18a85c1111115ae4ba856a8ce718cc33944eb8f722cec41c8aca87eb13fc1fa8cb1086e13aa43bcb0315ee25542f488d890eb2f4c022844090c30fd425347b78616351a3d9c9950f651dae512842086eb2bdc58089550bda23c42e28af70fb217b43b583750d921edc3c8437595ee255431883750b4d105e72a84169093255457b4761918e11b2287cafb160628e446b86d50a1d17de2fb8f710ec120f676f8f711a8d20ce7488ede901f2bec60b8fd908810f266d285bb15ce1f541e48ba4876b1ff440783b48f8b3984605882e8a3f147c57b46659d4a1f12224cf27089115be54984a11b0226043d18abf1b8a329c7c187051d723aec69c90371246356a1e4c3390ffa39820cecd77033a0bca17bcb590cca2c0a151cf0718a2392c2b741578a9607640ab42758a962bfa0b1c3c905460bda014cb0702c600a20b2c16502d209d2418ca93189e404a20cce7720ae1062417cf391ec920b679b8a8e901f3cdc7e547fd9e6e3d923fcce4b1b611f5679f8f6a8f9f3cfc49340b981722a9a3e2cad9154d1c163828aa68f8702e456d47b395b22b723d1cc8b0fa91e5e4e387d4897f12fc6ae4761897e3a6a2fbc5f71d35159e2b38b04833b1d840ce457f8ec215fa331c54b0cc50e3e259838e8f2b2ab47e445ab8b562c12106c20d1a1d1dde3b88f968263005c09847618942398a121c5a91d8d055e57e82b50a4a408437580f7191e2dc412f815704851d360c78c8f1ada3e1a399c54b15fd1c7e4ba81d312791c6e4ba8bcd15fa27cc220883d0e1f1da425746f1994225ec4b189c71b2a3d1c6fe8929209d08860db8fbf027a0882375c38510d91ba657f8d6d04d10c161828b048ce719cc57b43e1931e25ca139ca9d15ee2c044aa8afb0bda1f6436786e70ed21e443db82730b3232041f08b9e828f038c0a344c989922c02331c4070cc51b9e5808a9d17c10de6487897112c20de2105c20b1d11196e57f854b080e2bf40f282b50a4a2ff427a81cd01ee097c6b6865a8da735446a981c10f9d1b165838a7f1546) (ReplayFast.packedGroup 6 0xdd45bf454783b209f2297cca7121d0fde1fb8b0689a72bf4557876d10be0d844ba8843149618144868f19018217ea24dc6e3156225d40638a4b108641ac81f8619114d10a621e827c87ef2b440ec8191031e2dca044cb070322063c2e083f70111100e371906b06c233221fcce771a7e2bec69589df1e923b5a003c00715fa0acc582818b07f21972139cb0701f2031c13942399b4a06c65828d6b1059001e8428239210a2c1c0038b010eda2a44582818b1606124c1ba8aaf1f4e03e46f685c915520c6418b8bf11a1a246c0d88e8087f302c457c43d1a0d60d821bac4011f4d0d8606386188687126c5824303861612fa14fc86b1279001e0038af8840f0c0c58341e79856225a086cf1f13150406582892b1e523c7c35b892681f33824583400781620aec582818b210a2c1c0038afb052e2fbc62d81e70a9e3e4c58180f903c2078c103875e81f32c140038afb17de153c8428b070e6a269c10e8afc80a73c844008804800f02c4582818b210a2c1c55680f900a615ac525897510861a7c7648007210a2c1c07c8aad01620aec582818b0a9e1d146868aa103c61f2c2f8810d156a3fd2003c73512a610044cc8771046a2c0c4fd850707a2001c24982ef063610ac1a38e3f090610d4080410d853e2c12003d085160e2a0c5448abd108625d43e8885f0b6e1ce4392871d0d6218a40868625000e1a12181ca8d0b250a7e4ee830280a72c1407c9085160e2ab40c580530e6a10044cc8c891605081e5838975018e1a7c4f1823512a5014e15d8b050316153c02981e31a19014e0588b0503164214583854f0e8a2a8414f805308023fd207cd085160e2ab43268afd0dc6081c8428b0715fa03e439a89a70439081e5258975108641ac0e988db040e2f3439c8e00843b2c1c063821c81f3421457e84cf16062c1425d8b0701620aec0c5854f0eca25d434f809101f10c0e5508da885ab2c1c55885ea853f02c415d8b050316343455081e31f6508e65838ab1133217aa105c94b0c621a0a0a1cb051602082c5838aad15222be40a18afb0ce608e42a782731bd908e61058b0115ee25545838a91125a17b42e28af902862bec181829f16c63c7c58283130ce60dd457e82b505aa404c69f88dd1a56258c3cb800b20be16a46c68c170c9a1f644ca8e8f12c208e42cd856103223904787852f194e36e42fe87231b5a35d481b803f119e0d0c77a8d3f160a328465c87010f6e371c2c4882d1d9a369214fcb0115ee25545838a91125a17b42e28af902862bec339837515fa072c58283030926305c3ec8ba7155a210c4ba8a4b0d762af425485fd0db21b247ef80d31596289449f8d8684e71dc44a94143960e2a445568af70bda2c1414782730a9e37b46848de10efe1dc4581861906ae34c40a1859484e714b4269896515f9082e5808af712aa17b4582854b03b22be414f831306c22bec339820b0d7e0844581850109260fec7d68b63129a3ee40c78403160a0a7c189854b15f2082c1088b0307f625340c784930a020d8457d81d907f209cc36b8a25124a034a139cb01160a2be4105836115f6152c33986bf04e5100e57e86e308061b5c2a88a25057e034c21482e5041e1592201cafd160217f42fd87850f1223cc20182f101a50fe6582854b15f20a7c105821116062c04752831307f62d8c78f84931f7239b4787836115f619cc35f8d3f194234ac4b1901311ba277c3cb8af70fb22654747800b1b1a417c2d4827302ea062460c8d750e46390401f8cb9194e0d0c7c18ef501fa40dc5f283f915223b341e443f99602255461d8d9284e72c042fd889684232bdc582831306c22bec3ec854b160225542f68a9d1bee2144367892d1c3a17f460b86d90df21f1c1088a4d1f5a292452185711462151c1fc8f8084232bdc5808955153a24b4582831306c22bec6fb8c170bda17f43678e1d0db21be43be827315fa347442886e70fb2152c1088b0506262bdc58085ed093e26b45e888848423151c1088b9f11fa3832105caf715f22c1414f831306c22bec3ec854b160225542f686150416166457e88030dc609cc58183fb1f5a3ee4444427396022bec339827286c31ebc582429f95f20764582854b16022bdc4aa85ed0ad6210c4ba8a4b13262bec3ec84a90d7e180c57e86e30dea281414f886b16fa40c435882a906c21d1c36b8ee9144a2c0c0698501187610a43c2820f1c5d0a7e582884315ee2c044aa8a4b12ea17b457c899315f61f64254860315fa1bd43718a051a2a152c14f88c5173e25343738b02853f34fc0058af9132634ac4b1901311ba2bec4ef87970c062bf43de8d8b1dae36ac1218af716022554525884312ea17b43ec84a90dea1c8c2b58d1511ea2c143718a051972152c35f8e5503b2265474788ff053e2c0c7878e410a0239b474b84ef1d4a1bc42238f8317ca3c7c4904603960a152c2b58af913262bec57b8b0112aa292c42189750bda1f6425486bf03b2180c4358f57118a063c4f988ff0aa21e8432d4603960a152c2b58af913262bec57b8b0112aa292c42189750bda1f6425486bf0422180c37a8df50f42307a301caf9160a152c2b5899315f62bdc58089551496210c4ba85ed0fb212a435f81d911fe2c0c24983fb08fe242c0c7865b0bf5084615a81d9160a152c5808af712aa23144b080431ad22dc40f78b03017a2dbc1088a9d0ea2)) (q (ReplayFast.packedGroup 6 0x2be40f083f3060e2ecc44185cf006a03640cf80dc83c3016c1e5829700762be45818b05028e150c2a480711f4a0a1c0bf849d03c22be45828319062e07b4038840315f9078644184a506823aa40ed81e303c239c416a434180e2100c57e4307893a0f2c14b803b00fe21ac18c8317060e004c59a8d2100690c1e43585f11a42170a16ac3cb05aa100439a42d59176217c5258b0500e23264091830710be000416a4307882a34146c7883f05ab27ec029842b08ba03620f6cbf31d51067e2848fb4828f001c5258b0502fe127401d829700e22be40588cdd0a6e138415f8afd028e2c140bf8af901620c6418b8e02828f30bc23f8401155e1b8c16c85ad0e7a1a1c0cf40f987e610d421589fa818329345dd405d81ee0b9416e405b80e22c045488b0515f202c402d805d160a2be463a80c080bb2bec32e805c81830304580807115fa1db45b3807115fa2ac4003876d16022a4458285a30182016c57c80b103da2bf45588b0115222c143b685a30626266466286e3158a2b1c07c84931f1639b47d68fb91c22153c1f740f995fa1b8c4788b0115221db44cc8ab1095e2c142d186cf0ba2305c220806b160a0c4c25987e517a2101c7bd88c50fe21c444f08eb681832c1457c8c7516022be402d8b0316c602c4060405d80ba2c0c4cc84cf15fa0ad429b8c0118b50176058807115222c1407c82870a6e0dd457e405b95f202c40388b01160a110c0a38afb052e00ec24e865d1922017463a805a80bb2c140a38afb02fe0a5c4ae8b0280b72bec0bf849d15222bf43b686ab05aa33dc57189a3134237c45548f63013617c402d8089064201720a3caf9160a31d40a342c98c9a0b24063841a84772c1432682c9157a031c11d841b075621ea0a3c00713be2c044ca84431a7e32e446a8af9188201c45488e8f160a36e40d68ecd15fa362c82887bd0eda2ac46e285a31d8e10fc69583f91c3641d44678307160201c40038afd15f21db45488b051562168c221843f01622b440ec8647118a186415f8341028d0c1e53e830719463dbc10384d2860f2c045488c390fb2340c4aa85ed0cda1abc18385fd09fa106a0a3c40716022ac44ba8b03092614045df8003167e389c3ec8955174e051c45a44d39e1e35ac5808afd0eda29f45488b051562168c25789951caa3a3c20b8dc71b4a125426989db1a9a390436b8cc714e51976582854b03d9110e57c8b05160202c463a80c1908601c40638aad000e39c45258a91160a2bf43b686e31d7a047409a85a31606345c302890d0802124c15f80c10bf630945bb8afb1f722eea0f6cb0502fe3edc0f640f981622c1432e8b0500e21db422180f9080207b232ecafd1afa0ad407c81db18b50d065258195068101260248aaa8c432bec6958fe68be73e0c55b83c88bd72f941e4407180e22c122cac975177d15462ff87a887ef363457e83f91a9502267908e2c80e32c1c0448411082601c41fb8afd15f2151e2a5903d04bd0fde5838089080e0fec0358b0280e30fdc583854b01121044209885715fa14dc20383fb16063c340388e411b72001c69f8d2b09aa2bec4ef8fb11b0a17cc747869d1b8a2c044128f1f1d9a26542a38ea50a5d0fde5838089080e0fec0358b02807b0c4c0f283cb0a9602c40f582b518ca0ab45e59015053627bc4628c8f05c60d1c1a2803d190d0226583854b15f20fdc0444547800e34ac26a900513be34fc6d6896287df283c4e08a0d07dd122e7308489904a1ff21f2cc1f177d02260448afb160e1d5c0f6408981122bf463a8af8875711642f84089800e0224462875716022c1c2a583950dea299415f864681131d5c583854b01120a4413e408983b22c1a038c85f00e22bec583859480e32c1c038854b0c4101c61f28489075612241898afd07ca2c04583854b09260fec177808906de1b8c614807112990eae5818a3316022c1c2458311032a207c1d5448b960601ac57e43ab95fa23c42a5855109162be426583d5015d01c65808b0709fe0bbc1fd84930796152c0c8818f0b82412c03887290756370c07a8abb1d3912262448b0315fa23c42f54489960e0fec1f28b010a960fdc57c43e5960e12241f28e2089132be43d78afa83db152c0f643e587ca31d457c43e595f202c45838547091225d40038afd160e0fec2a5849306263ee45258bbb15f202c468c836306ca2ae437a83951c8e2c54532879907c9151e5838f590cba152c57e897515f6292c42186f5204a22bc36487470dae21fc44086d10e220a94462854681132c1c1fd854b0112311a244c31307f6124c2a58afb02fe19cc24482e500b519ce0be90068b3b16747a5465d87f6152c45485de8cb73d24458462995fa1db44b587b50c0d15862b08afa8c4b2c1482a883310ed165657c80b10a961652311c97510be25444a34429960e152c1488f8503b210a2310caf905222fe230cc70905221f3230acb0703ca40422c4c58916090f265828f1f104a0f22301c28703b6177a2f5c97510be2bf4431856b15721c3c31045c595fa17fc2578bc31d0d166e3a588170b4a3a9a0d8c30b0f6e19940d8459583b2177a2c4c4b30d25159652286228ac316747be448b8882305c2ce848b01622be22a8cafd0bfe1b8c4318ab915f22f0c25780b119ba076c3b490152075122e51986cf0bbe30cc38888c516d506c624581b08a9f1f8435c43759cfa) (ReplayFast.packedGroup 6 0x2ab45828af7056a072c2d0827f041e323c210808f165e1a944048a4310e908e657f8b07155a07dc30e878d0f16081c1438af707e22d8c582849306263ee452580d3116a3b2443a41f7840e3c3c57f8b07058e050c143835b0a2a2bdc1f88b63160a124c189840114be26a44b784271fee016c525857701a638fc25b811501c6083c0fb823915ee2bec3ec88b5155a1b8c68a811d1b1216446ba905a8473363457e8ca1050e2c1c57f8ff71a560b1c69f8db915f6277c7c788dd0f46371400585a915822bdc3ec8b05062617240c783570926109c4b784011d9a2b140a183f10b421c040778e910bda2e741648a1f16e903be57b8afb0fb22bfc58382c7116a0d5c0a18b631e3e3a944d287f91e8e1c14077859f1c82118c0d840ef95ee2bec3ec88b5160e3a945568d750e2a13143a48be501de08e2164caf70fb22c142f68b9d0a3e0e3426342c7960a12ec1898323092625bc5f642ad9e1a2c0c72a907517ca36946088edf1d5a353479481270faa122c09042a195f60a8401d8b468537001c57f419f8cca0ecc0cf429785ca38fa0f9cf83028d07b66fe88351e8d07a62a284b71efd079669f862083c7001c57f4147a06e30445f28edf1b4a3ab46a6814683c307a478b8860835b065450541478b763c0c5748146833f35ac6d28ae70672051e3ea8146815f23ec05741478ffa3984090c583050e15e2086c9570ac503e615882d081cb3b94060c9a51dbd01e640e8b0680eb41ac164403d960a3c0c01e40718182326202dc47b160900f601e8aeb11c61bb2020c7c5160900f61da8b04806f2f9425e8832806b2c1424684ab1471001e01a8afb00b62c14072886f0a9600dc1898071000e1934556803d15fa1db43718af9095e0104581899911e23e4c5628ac700ea000420882e301ee0c4417f8d910d32280c2208c171486232c7f88a0f0c521c44631858d1c4501d6038803d15fa1db4003805b006a2bec01b80e50c9a2be455684af00822c1402480b10dc621bc2a58313099601d426c80911786191a03ac4cb0a962bec0038855191e3eec6868b6b1c2e19fc68982bf03e61a1a020cb05009202c43718aad0a960c4c177848f09262d8c1fd8e6d1f5a0dbc4a68fb9095a12dc0c785c10082017417f835f06ba14f4068845d15961c1c3dd4041960a152c1fd894d031e17042498fb909fe0bbc05883cb09963aac22c807900ea04747c6859b1a1603d201ec071155a00d457d805b160a0394437854b006e0c4c1e581e500822c0c546899915f202c402481eb17962fe415a82ad10aa23140c78c8f054a0a6c2e082e316320bfc22d80f91472143c163863f190e2fa43868887130e0d1401e855d18ad03e625684b706be0d74749404181ca07940388aad160a152c01b831300b60bbc24783fb1cda253425684b70322063c2e0804115f202c40f582b50a8e32ec18a82ff06be14e2073c10b0212039c65d851b07b9039601b80e5099e2c0c5b1840300e1039657e8b0518ea2be204dc599100500de01b80b115f100de01b803515f6016c1e58b0500e2001c4ba809b16060bbc24980f916be23140c8818f1496043473683fb0b82034409081470926001c525848f05de01c41e581e510962aec2918ec9162a2be4072809108ba0ad4239414795fa1db45588bbb095e051c2d9819f07f610c4217805d0aad067e73884eb212e0472086c071021a100c582809b1606124c01b810d00e20fcc64c83d1086a10ac7d34147977619dc16b867c821b2bf45828c7515f1039642189750cee230c072849081f3026c5818037160a03e42a587c481f301c40868403006e026c581810d00e21db4582849318ba0d0c14380f8821b2c1457e8c7515f1026e003803515f62c1403882910136152c08688c5028e1db45588b51033e152c5fc8af8833f12bc0318c1703b2191c30c82bf088216b42eb414781362c142a5829115fa2fe457c410d960a026c2a5829103b209f2031cab112ea20dc0318c6303a5026e2678b0515fa31d457c4037960a0c5c18c8bf1013601c4582876d000e00d457c8037050e2bec1488c6504fa2bd446282bf0dee126a04dcaf9160a31d457e4063906e33a201bcb0515f200dc031809b0cf631d457e406395f22c1408680630cf600da086cc7515f9026e02d8b05062e323c03c8459031e001c4628071063221ac01a8afb07aa151c2e084d915fa171c04889750c161db430c84af1f2a195c5e787ad08820f641cc8bbb1c9a29442b2406395f22c142a58ad0806f01c457c8b05062e016c5818037191e067c031845900e20d84602406398ea2bf201bcaf9160a078414880710eda1ef4582806308f2051c02d8b0305de3c3c0d68db9000e00d457d89df1a7e34ac26a8fb11b0a32e47a487971b8a3b1c57c8c41062e0c645be886b1caa0f2c766809b1b160fe470d8bc90d562ac469085071d22328c38980371c7e41d47b78e3b1dda197c772810c83c331d457e419f862e323c03c818f06320f2c1ea85470b823e346ec8afd2096245c04889751b2d026e5f98ef080c7051c02d807115f22c1418b83191d1a3e7457e819f16060bbc5828b7d00e22ac40e385071432108c031809b1b51067e148827c828f2c1457c854b15a1037631e8b04806b00d40588af8806b00d45828071028e3e9414389990e6900d602d8b03160a051c2a1828702fe127401d82970796))) (q (q (ReplayFast.packedGroup 6 0x2ef43a388410c6d00ae0158af8807f141457d86cf03b22bdc3ec8b05118a06440c788b50b822c5c58f8dd315762ef422c8feb10821b643a386cd19ca1df45f3402b808a002c0ec8af715f61f641438181008a2bdc228809f15f61b3c04787d9050e002c58281f7093e19fc01f85910b32044c0218abb162e02f40154043801607641438b05008610442098d6d005621543758f8715fa0244371851280872c14189828700161f943b18b791c2e0e3c1c18feb08ca045422f8043050e002c5bc8383022a07645828e6709ba083c6eb811714ae0f6c1e182e9070e053c025841c8087010c57e86e30e5a17720fbc00b0a0a027c022808f050e2c1407e8abb054e2ae458b841108262bf40c8825e83032c040a182110bda0c144aa84e51acd045e58284b70626375c1c883c3068904561c0903282270644237818f1e0903f60058b0506262f4457b8afb0fb203bc23f8a470822104c526838f01fa2c140058413082235b412f8afd0dc6171207ecfeb190225c437d86fd15fa1b8c68a906481df2c14005850503b206440c785c11ba61bac0358afc80f32c141fd8041087a01e204fcac5001629bc5308045011e0a1c582831301fa044c005808f008a29845378ac501fa2be457b8afb0fb2023c02286cf08a219340778aad050e002c582831317a2027c0b7817511e20e3c1868afd148e10443758c8e813f0a1c0058b0506262f4457d864d008a2bdc2288a6f155a1b3c04787d9022a2b145638aad050e2c141898af70dd603ec462809f116a010a04fcb0506262f4457b8191031e323c42a85c105c62c6417f809f1471045657e84af0dc634546c887c11bbd044e0a18305116d03f657d864d155a1b3c57b87d9160a127c585867f141a283c2c88599163e237c3e4829904ce181c3bb879a81f711fc5e580bd10a903be0058ac5158e29bc5308aad050e2c141898af707f6124c020887b15da0fc47d688f90322063c1c785c101de3d3482d40ef95fa010c07786eb15f103be58283130082063c0c88aed10f6124c1fd8af71d56370c17f809f86962ef44138958808b023c0058af715f61f641438b0506262c0c08983fb092601045768795028603447dc8a4b0322063c43782ef008a2f4c45a903308822984537864d0bce237c13c8043067d023e00581d915ee2bec3ec8287160a0c4c2008a6d119234fc0a1886f16f20e141c18ecd1faa323c4a6847f1f762c0c786867f0b222c8c68a8afd1cce2be4695896315f6277c4bd8a931b021e5c57b8d1520be363457e84511c8220945828499096e12b408b8ca1152625ec6c089630f2e260455f8ca70fd62c142598f1f1d4a269465c80fd131a1cc4312830b1b72213a005cb0700162c0c4cc873515f2002c58184cf15fa081c5838aad13322a344c281db050e2c1457f839f15f60ad43c0877d0efe1e0c5628ac7160626645568af70d9a023c4628b9f03023ddc8138001108235b47098bbd104e17d43068599125e1cba047cafb16061b343b78ac5158e26645568af7116a023c57b88b515f62c0c3668a8d13322ab441389cd13a2216c516809f05161a8c350857a813f11041b388151ca618da047c0430bea18342c88931125e35544c88e3080872bdc790893b1272210441c8b3880172be457f8b07058e050c28a8af707e22c14249831300862fb42008999134e25bc1ab85db1c7e2bec3ec800b0dfa2e7c7188d150bc22e1c2e98afd067e2dd404882b506d20d441a680fa80172c142498313160e2bfc0218bed12de12dc200805b15ee0fc44cc80d3011e150c08a800b1971023e57f8b07058e050c0218bed1332100457b8b0509260c4c4b784b707e2034c02d835b084e045465c800b95fe2c1c163814317da26642008af70bb62bec7668ca11a7e34ac4ef8db913523e3c0058aff160e2d8c201400b95fa3634380800b0ee21a0a005caff160e0b1c69f88dd02862fb44cc84010bb634ac4b1901315f6277c3cb800b1b7237142d48ac1160a124c2bb80e31e1e2bdc1f885151c7e2ab448c8a191d222a24077404395fe2c1c582849306260a1c0fb876d15fa0ad404780431f7202ec741408f95fe2c1c0fb8287160a076c1cf8afb16c62f145568a6b013e1e043be877f15ee22d404786cd1d921102047caff160e07dc3b68afd056a29ac3b781db058e050c28a8af707e22d8c5828493155a023c3ef8f21127624e457a88411672083c5de876b1071023e57f8b05160e2bdc1f8828703ee1db457e82b50926076c49b818f03220e7c57d82c716c62f145568a6b013e1e043be877f0f062b1456381430a2a0c4c19f823907fa27746b685a10592023c1078203165e379421086a51442305c74f423995fe2c1c16381430a2a2bdc1f88b63160a124c5568a4b01a638fc43a827112f107de103828715fe2c1c1638143155a2c1465c81f70c3a1e24168823902fe0b9c3074239960e2bfc5568cb903ee18743c482d1050e2c1411c82d307fe0ff46b6804285a72bfc5838afb0c9a2ab465c81f70c3a1e343c7878b20d2081c5628af707e22d8c5828493062622d41698aff160e2ab465c81f70c3a1e343c582c715ee22d4582823907fa0ffc3138207050e2b1456381430a2a0fc45b184930592100c57e42d3867e3c8449d89391266210459c8659177a0d9c41c859f05a60ec42b4875d092d0b4615f82b518e50b2657f8d6d160e) (ReplayFast.packedGroup 6 0xdc5258af715fe18c431987df15f6210c5828505121200fc57e8ab900b60ae45818065160e2c14581849305de32c4203854b07ea10d41c18385191e11f2032c3fb09260bbc03c8b0d10d61c6a025cb070c9a0d5c0e98ea305e201945838af715fe2be431887df00162c140e582b5157a160410782030096361c267842c80cb2bf437184cf02a63bec5818455092619a4069405586ae2c1a01fcaff0a0a076457c8b051ad21bac04d8191031e17046e4403795ee2be431886330fbe2c1461a8251050e254a015caf715f6002c582856b149600ac583864d006e124c1778075006e0bbc582849315f62bdc0158b070c9a002c525856b007e0154371806480ab2bec57f802b006e00fc0e582ef160a124c583805515ca10dc21c894f15f1015657d8aff15ee1f6402a802b006e00fc0e5851505de2c142498b070c9a002c4218af9056a2af449b88c50322012c22c85e10ee227742ba820480eb2bf437184cf00cb345477d866920820472025caad149615ac4ba884303a619bc36c826a807f2c1c556800b149615ac4ba8843040e38c43be88670d9a09aa01bcafb0016292c0158b07155a15ac4ba88431606081c718877d10ce1b34135402b95ee2bec3ec8aff00aa002c582803707f6124c177803f15fe2bdc57d87d900aa2c1401b83fb0f2a0bbc249850503b2002c525856b12ea210c58a8be9012200ac32688f511ca08b422c85e115f2012c5828af9149625d4421805b1332055c579404b80ea0ad42028ec504762314102402b805601e201fcafd1a2a016c484840500f20c64819403795fe141457d8b0510de002c57b87d900aa292c2b5897510862c0c02d8afd006e17b44aa851f1f222a74254803f11ea23944cc84590eee15d43638af90122234c51b870302ae026c102403f83b225d45828af72022128c2fd899f0c5e2084132403796062bdc57d87d915fe01540058b05006e345403589090c2900de0058e5515ee2bec3ec8aff160611447208a931a5625ec6c089df007e34fc4b187971b72371474b898104863a440ec8b0510de292c2b58975108636b483a8c110cca00dc32688f511ca2664546822d0bc21ddc3c884f315f202443e98de6806f2c0c78681d900aa2c1480884a31d4a00dc766804a80b7002c525856b12ea210c57b8ab91a2a23c4591908710ce09aa01fcaf715f61f6457f80551606002c525897510862c140c58db500d62bf415989d90d12083c098803f155a19341168376807f2c1401f8af880ab25d45828af7050e152c4a08735160e10044cc8361155a0c6c6578b030bc231b43608cf916ea32fc10a8141042634f4215805503cd00fe12f80bd082240ca015cb0519a20e0c177849307f6292c421886b06320782005cb05001600ac3d78af880572bdc01587df15f6002c5828aff0a9618cc3188bb115f230d40a1803f15fe2bdc01587df00162c142a58af9186a050c57d831300f22d8c7d680410c9a06440c78f2102a617040008afd10da3f8201fcb03007e2a74591808f00b62bfc57b802b0fbe002c582854b15f230d40a18afb1ad21bac0c8818f0136323c81980010c9a3c8202dcafd1e3621a4830403f95fe00ac3ef800b160a152c57c8c35028632e40ec8b031e1a023c01f809f15fa1b8c55c85ff0b8a12bc5e18191031e1db40558b728057016c0158af712aa158a02dcaf915fe002c580850503b22c142a5802b0626016c57c8b0115ee2bec3ec800b160a2bfc2a5802b0626114403282ef00f239b40208999151a3e4c0c8818f19c61e0c2e08afd16ea21b41a58dc280cb2c0457c808f1b72328454981a71b02260457b84511c821a6c4128aff00163b342828e911a562c141898f0d00ca05d40c28f9b13ea247c65c87a31b8a027c57e8d8b0dc62ae43dc85ff09ee1eac5e18e1b0eda02ac732838507063a947ea83d70a5d01965808af9011e32e401f405b96060a541fd849305de39b45b1805b06b63eb43ca80410276083c0a0821301a212dc0c885c11ee60e9409583c319f22c444c382b115ea02ec6b6831505fe0d7c4088065165203d44828111098502ae0058b0515fe152c2088413080e03bc1e6409f9b7234ac57b8175030a247c6508a93034e36043d18dc51602023c4fa84511c822bfc0058ecd1d222bec4ef81d9160a152c18986eb0136232469f8ea51f1e15bc81b8be51d92012a04dcaff0a960aba047c00b15f62c144378af70fb22bfc2a58313190216643a588c50df61c2c04d87e51f76109c208841304be2bf455c8d150f8203f201fcf0d1b722a4c0d38d8113022bdc2288e410d362bfc0058b011d9a14147488afb03b22c142a58313163e023c04f800b15fe0ad458281e916021bac7868db91526069c6c0898115ee1144720869b104a3b347488afb13be34ac0ec854b0626404478f8ea5007e100449188c909ce0e0c69f8fd5191e097c4b184ad16e23ddc52b8797015608dc6e283f70a5d027e57e8d8b20a21ef455c88f11b8a27d42208ca710763ebc4648dc907f20e141c18ea51c363f547c19037096617aa047cb1f00162c1457f854b00560c4c5568999151a3e4c585877d17a2023a01fcb0500162bfc2a581d920221bac15a8b1f15f60c4c01f868901f602f458588550f123c5c047c6cd1fd5012e80883c8808b3d1c76f819e8057002c582802b0f5e2be2015c02b15fd010e57d8af71fd6)) (q (ReplayFast.packedGroup 6 0x7ca0d1c011002a21540aa8aff1b72292c0ff8037134a068c008801510aa055457d82870daa07fc525815715ee2c045628ac71516235c43d86c719021f5c10882fd0425068e57d82870daa2bfc76681d902ae2bdc5808b6911ae21ec7c081fb00020fb41f58df515ee2bec0b8874b0ef20b140d184cc83f707ec64087dd15ee2bec3eb800b1aee34ac26a897b1b02366c6dc8dc50c6a277c57f828716d234fc4b188b115821b545808f811e1a235c4aa8157000228ec567857d0c2208543a584cd007a1b0c2d38f210836163c720873103e62bec57b8b990fae0a944aa800b0e96133407186c31e4200f43308e8b15ee3c844aa86610b4e106c40b859b13fa27ac4638ea0842b00ac58041fb82ae2c044ba8b90807b07ec3bc87410dc61fba01bcb0115ee25540ab8afb00020a1c2598037158a2b1c4cc8a6f071e3fac7de85991e42084c35387d714b100de58089951d1e002c6bb8d2b09aa25ec6c08d9b1b8a18d457d89df097634fc4b188b115823e0c4d284b304023d1c5f28ecd1b4a16ec78f81d90022005442a8af712aa07cc01e8f0d1a9a140475684ef006e002c6bb8d2b15f6277c69f896300d6357a01bc7b71c8225d44218b451a063e8c3938235006d084e4cc8b01042221145048a0d141e157a108c0f713322c045458011002a215457b895500ba0b741788bb7201a1f8a103c17515f108066bb87f900d6357a0ffca4b15fe3b340058d7702aa34ac26a897b1b02366c6dc8dc50c6a004400a8855134a00041438795155a2ae47868afd1b1a1fac5cb8ea51c362b0410084b3097607fa100c00b1aee34ac26a897b1b02366c6e28635157236345cb8afd0fd6386c5608afb02ae2bdc5808287054e14646fb8c170f2a3c345568ecd134a1b54681820115662a9457b819513ca3e0436388d906f216643618f210112106c44785a70bc611b41808d3084032da40ffc1f3086623020aac28715fe05545818c2f15f214b40358afc83fb2bfc1478aad02fe0a1c60e81db16e22be20aac3fd1845051e00680151eb904c6103813115722c14061818b1086152c0a38207160a152c0618af90822104c0bc4147828e05546da8ebc82ab41ac36d86e102b9051e526847c82632c142a582070186076457e8c6b03162bdc2728af90576210c4ba814710d60c642f88e2d10aa04c40aa8b0103fa091478b8ce6828f081c57c8b050a96030c0a38c3483e72c0474789950be5051e1038b050a96030c0c58af703b213945eb8e4103fe2a4c0058d7709a226048298afd0fd6363457c852d1a5625ec5cb8dab048631ac14482930576210c4ba8e55017a21546dc8b251c36051c2928c9b040213ba0a3c8551d4a20947668f1f028e2aec78b8b5310522c047478e3b132a07ca0a3cf1f18222bf442a8e671d4a3a5c76689010a7a02443d286e50a4609146b1820103fa41546e9840f017217045808e8f132a051a0ffcb050a96081c06181d915fa31ac1528af90a5a062c272884312ea26640638aad1b6a084405e885508fa29344ff8a09059a1a7c4f98af31fa207fc10b86df137e08bc271421195f2081c0618b050a9630d2103c0cd1602081c5828af91ac20a440ec80b10a9609f43238c75118a0afc57e8395041f1bd453240cd960a2be4003829103b202c42a58505010606bc13e818f0322323c2e08855079617c41718b1919de0eb4066887c840f2c1457c87af15f5030e0058024812b25d44a34093874e30346a28c8480cf030c114806701260254161420596063e041c78cb4840710446478cb483ef10042038a4b167907a611185d1093e12e20f3c6530caa320a0f0c24f07362bf20e7cb1f0363305c22086d92031068e2d386c3192d067e15f86468303073c51e40719f7201c202dcb0300b60504212412b913e04aa0bac1731901055e0b6804a82a72c1c0d18ca4829f0c4c24e803881df2bf43f58d8d1aee415c268905301dd050e18181b0827f2c1c5458dbe8257063c00780130a963db208ecafb093a22ca08bc3130b91029e6ee8588814302840534115850e2c1451c8409013904460768d3f13be196a07eca331b7a0dc207ac0b11c9d03be076890281af347c42e80d6814f029c10c40db8a8604fa068c287205902ae0ea8934814b28cc45c859c813f35dc82b84d11cee366c69f8afb1a56277c7a48448811f22cc2f8407d80fa041406d4079857e2bd203ac50119a901967d285de80b7029440940278016009a025cb0115ee25540058027007f05d40c284c8806f1b7c5a6402b8016009c57b85550ea2110445e88bf1ddd002e015800b006e050c57f400b80562c0457b895512ea2c14818803f00562c0457b895512ea2c142a6800b16060fec57f81431636251201fcb0704e61aec55680c7174e2a441438b030b6a2bfc2498afd02862ad47d482b3031624dc57c400b92ea2c140158b0115ee25542a68aff028636d40158aff02862c0457b85ed12aa214448a800b149615ac4ba8b050a9a210c0358afd13b20a941478d6715f62c7c2fd86bf1cd100ae015803f050e012c01f8b050a962bfa025cb070e6a10044cc85da807f00ac4218b05007e00ac58287af15f100fe5838aff02fe0a3c01f81db16e22be201fc207059e176c2008af9026a14b457e402b960a2bdc0158aff007e0a1c2a580550e6900fe0158a4b15ee18c43198afb10862c14025800b0056) (q (ReplayFast.packedGroup 6 0x1b8c1438b05062631640e281c1004e2a5461784b703fa309c5808edd02c6036a045cab90376002c01281528013277c57d800901162c140138d090f5e2be2045cb05000e277c04580d70152032409840d7980e2fac0048b070bf625d482340c98a962bec0bf8013028d022e4ef8afb01161ebc57c408b8192002404588ea8193277c57d817f051e257458140c59e1e0404581408b93be2bec0bf828f12ba0c4c01d80070012335c7f680c50192277c57d849d02fe0474189828f12ba2c0c04580091aa6354401087f501ae3fe458388d081af0da44ab8afb02fe0a3c4ae8b03093a0c4c06b882317ed035e4c182f117ed031676e80c5160e076406b81e90a3211ac55c8afc8193277c57d849d02fe0474189828f12ba2c0c045803b097200246a98d51019200840d087f5032e277c57d83130192127401d836906920b7c0ec854b13be2bec0bf811d1985065e58389991516145c74a40c993be2bec147803b037e03d457c40c59606266454581e88117277c57d803b00120a3c5f58c07079639440df846514f60f2c04180070692341c1ce885701c2022c6bd8d0880132c0410489df15f60024582800b004a06640048b05001608240128313004e277c57d828f16022fac6038d51155a266406481db032e277c57d80c51602002406481db004e2664556820913be2bec582817f00160094189849d051e354c6a887530eb2335c7f68af9056a373451386c50a322a147058b330c0e0ba467c89e3068d065e57e86e3019a084c10489df15f6002c01280c903b62bf4066802713322ab4582817f062612741478d531aa21d4c3ac8cd708ca17fc0df85bf15f22dc408b8a270d8a150c2a48cbd1f8a2a141e181970c0e1b4c59b8cf904c614d46e642139a22110458f80811076282c08b8c590a8615245138519145208840cb8fc483332c1c2a5815315762c5c0be8af882a7277c57d8027160a0c4c583854b18b2198c0a98b07160a152c3718afd0a5a2be20a9c8430a79036e29e8e11108a285418740d7880239aa066cb050f5e2be2064c027160a2ab44ef8afb15f21ebc29840c5960a152c2968af8801300244ef8217160208d45824009818a2c1c0048b010106001c4ef8afb051e2ffc5818ca50a320f2c70c82291c3203ac47740c580122c0400389df15f60a3c0ec83cb045900265808009070a0332004cb011aa2354c3ac874f0ea6277c57d81c1051e020c5828235042e00245838999000e335c65281530d8a146454289d510ae065c0cc80c50c0e035c1e5886b01c2350c4e540c5960e085c1478ca513aa065c54289990d8a05fc041860710c6035c43289ed15fa327c57c4009960e266458280db02fe001c00080c5019603246698ca5155a1b141178a8513aa28ac30381970332035c4f1847f185221946e68213057e11a40048b12842f076410b8b06846b020c0038afb051e2c0c173851501562d3c621422f81622be2116cb010a0a020c45283a701d608a66a281be842f076c0e582170a61024e04988a4844f17fc5588bce84472c1c0ed81cb119a085e5588afc842b076c0e5857315f9084e2a585491ebe2c444398afc842337e42098148841306ec4ef8afa83ff062c49589271e3e3ca425a83431e1907ee57b886b12ea347a0eecab103b9079e148828483bb1a4450c41bd9a422bda08bcb0715ee266443181bc822b231413e40cf9602255408a803f006e055457d8001050e033c5808955022a00fc01b815515f6004400a828710aa045c4628ad115f1045e0d181e70e8e1d4428c8a8b15322a5c72981dd09de2aec6fa40cf960e2b145638a8b1bee1d4460b81fb10a2214c42682f1022e23140d1880f08de32dc51685710fae076c57f8291190633942638691019e2bf46598af4822f005c0088015014e045c59e87db040907ee57d81e703e7178c5cf41dd83b22bfa0d1c03f16022bec42889110bf6203c36a838f135a26ac42641159602255401b815515f60a1c0b681710b32045458381a3182e2bfc1488af9016213740cf88c503ce320c42887dd0fae193c2d6873f0b9a0fa41d485708347004400a8855002e1efc57f4115806e05541438ac5158e04540008b010cda2bec2cc817102da255460b8b51173e106c0f38c830b4a21443eb864f15f215c42e6902d0752166a08acafd1ce62be201bcb0102aa2bec00a828715ee055c4aa8037160e2a2c4cc8aff1bee305c08a894907fa124c5b188c51472292c1c787510b32192c2d7411582aa2bec57b8b01006e2c1c5458df702ae0a1c4cc8aad1b76255400a81f303f6055401b8b07160236ec0ed8aff15ee2bec00082a5022a068c1548f2115ea2be45a88de283472bdc0aa8afb0fae0a1c5808157006e36ec5838aad13322a2c6fb8ac5158e07cc60b81db12aa00040d181dd0bc62bec0ff80c7160d07fe20d86df207d077657b8b0110a235042b88827044e077208ac15515f62c040ab8037160e2ab44cc8af7151637dc4aa801518d22c7c676849f071e1b6408a878683f732046348b1f19da127c1c786d9022a1e1a0f9c1db15ee005c0088001002a23141298b9f014e08142d385e31fd6082417c8d3083472bfc0c5817315f100de75281ff02aa2bec4ef8a4b15fe3b340058d771a5613544bd8d811b3636e46e286350022005442a89a5050e00dc0d18999032a2da443d8d3f1e1a258c4588ac10402) (ReplayFast.packedGroup 6 0xaf40218e7102ca1b8c328816080872bfc0ec8fa5002e009c148827d031e0644323800700962c040218ed0802f2bfc00b8afb1f4a07641cf8af880872c042e085050106028c1e580db074a01b41d1841501d6295443e8066802f005c0018afd1f4a2bfc0ec829115f202c4714811501ad005e0018afd13321b8c664800315fa2bfc7d2801715f2030c5588b0106220c4c3f2874d01222c5200bc00315fa2bfc025840280072bfc0018b0115f20ad40ec80651f4a2ab405a84fb15f6005c57b802702ae2124064831313322a2c02180031602005c0138a8b016a0c4c57b80c915f221240ab81d9056a3e9427d8afb055235a4318863310b2231460b8c810bca132458f884d03461b6436586f90362206c26d809b1c461e4c5d6404380860fec2498c291f72305c59e8ced0b3208940ba864b054a063c5de85a1108a0172021c0031602005c0138a8b00ca266405a831315ee032457c884902ae076415a8fa509f62bec55680870006005c05a8af9056a019406c818f118a009c4cc831302ae07647d284fb15f62ab45808ac5158e29bc01b8fbd191e35b422c88591682089402140d9802e000c58088490ac5021e0b9820519da16641128d6709e2178c35486a7010e2b14563803703de2d0412f80fb0136127c70b8d22810f33ec123894303920adc4bb841b0fda021a05acaf9056a005c057cfa5004e030c098818b03dd005e63a8af880072be47d286eb002e25d4001401782622c0c01383fb13f200444ba8016812f2bdc57d817301b2009a012cd2b1a7e32843fb8db9109d000e0328aad1f4a076457c82b509f62bec375806f0626210c7e98be9015e266404b8073072e293400180b5004a3e9457c86eb13f201242088016804b2bdc012882b01363f5407b82e0812f3e940328aad0626210c480809103b22be415a84fb15f61bac4cc853d06ee1a6437280970006323440584db05c206046478af71f7605cc06c40af9f4a2be43758b03004e02bc1fd801713f103662cc8971026e295a012cafb182e00941528173166e23145664025804a203c04d88d6816b080c36a40739e862ef2012cd730136235a00bc3cb0106141400b80f7004a0c5c58c82e3108a0eb448b8fd280cb01940398b0120860e1407b8aff191e3e9420384b308f901ce0258afe80df0a6c005406580ca030c57f804b01ce0a445808eb52086064405b84de80cb3e946da8afe80972be403784b1149a012c7d2840700ca21ac5ca80c3000e0a4442f80350a7e3d8c57d8bd903b202c408a8073160614044a680b5191e116403b81d31372033c4e480d915fa2ac471483e481cf004c0e68131160503664498510819f076437286dd1bc617ba039cfa5080e21ac5ca80c31ec62bec098845903a62d4463a8afc80df012c7d2840700ca21ac5ca80c305223d8c57d81d90b5621ec5818131002a11640e98b5115fa168457c404b80ca21ac7d2804b047e2bea025caf900e6198c5b184b300ca21ac0ec84071f4a407c2d58bd1006a1264037806510d63e94259840711ae012c331815312aa036418880cf081a03242b18ff3025d03667d2806510d612cc2d5840711ae407c025866302a640046b6811d01e22bf2037caf70522001c0588dcf00de2bdc058829103b23e9406c858080df3f5403b85330212042c28d8163025a02c427c84d701ce01ba096c0a317423cf46bc85d50b82052417d814b025a0f041df84070ab233c429082bd07b9058e1988352823b07647d282b51d6a21640648dfa80e7012c3318b631f4a101c0a990010966019443581d900e60db41b5804b0cc62d8c7d2840702a64004259806510d6076446b85ab17a21264195832f065a10346b6811d1f4a16ac6b684071faa0764148800700ee028c0708af5057a130208ecaf7001631a43a58c81099a0a9442c80e305620af444f81b71de501ce2df801f16a2407c46b85ab17a20cac197832d081a3f546b6845900e6070c26b85c105ee032460b880f099a32040718f2a8097019448a8af902c63e94032886b17a212642038035096616ac80f891502da14a475a804b023a225463b411d81620ad448a8895023a0244345416395fa225463b4153896601944358fa510f62c0a08ec24d1d9d019657c815301620a4408e81d91f4a01943238c75022a0afc06b8afc81b30af4189853f01620a440ec84071f4a03dc0dc901d0ab200d41988335197603620a9c11d15ee009c0618f4f0cc62bec0a98a6f1f7a02220a9c9550c1504767d2818b0c7502d62038fa5062e03dc02e887b088a2e82032cfa503b22bec032817f1f6e02d408e855a82032bd4686818f10ad036e07b8b48811b126464e401b8046006c04640d7983e126a066cb01122223a2047c5190a0a2bbc13b86fe80130024582402596021704805400993be023c0668319002200340048afb004a180c0bf849d0376301c1438d530a6e32ac13f8afd160e0afc558809d1be20a34526833d0e2e0b62047cafb02fe009424e88b3001202d40478856819b277c57d817f004a12744598009050e051c701808f811e0552012c02513be2bea064cb01151637da045c18b050e10044cc899b133a11f458384bb02620034009801508b23c840da81d3049500960058b0500120a1c0dd80250626022c200876681170024143808b0a5a2be2045cafd0012354c6a881bb0016009404580cd1572))))) (q (q (q (ReplayFast.packedGroup 6 0x2bac4178120824f0c740aa40ab8a3231c470f408b9e52049c244812080eb01bc0558afb16062c141fd802700ea022a055c027160a02ac0fb8afe81572bfc0558b0116062c142a58795112e24440ec8207004e2be463a80b115fa045403c820e83ef358457c40b780de35dc57f8db90f5e35840fb40ab804e020c5818b0507f62bfc114854b03b202ac05b8136840f009c1488afe80bb3b3402e42039aee08341138c1104c203920fbc20315f507ce2498d3a839b265479641ada06e233a05ccea5017106364ca88ce82f73a945f241758a962bfa0b8cf1f16063c34412823a81731f0c05c899520b905be7488ea50e0902ae14880aa82db1314770413b82761092078cafb1a56135480289df1a7e258c793817a81172bec15085b080cb2bec0bf895c807b1b644218a131f46065461b402b804e210c0018dbb12ea022c4ba806500062bfc582803d0316292c01588c50c26210c2d988c31f41022e045823d01e1022e032802700062bfc582803d0316292c061802b118a184c0458065004e000c5258dbb0c2602bc42182ab1416284c397408b8836296c44d86810611019657c80030c26009c0578aff160a00f40c5884300562bdc462817f19021f746848a4b1cb20fb40b687d70dde2ef41438dbb03b60afc42c817102de030c0c78d6d0812400444b86710ae21d842fd403d8056009c0018d09050e36ec0ed8aff15ee01942cc8af902e6031c1b98afd056a409c13d8d310bc600f2032c97500ca17ec0018843039900f601e802b004e000c68482871b76076c57f8613015e210c5828af7018e2c744aa80930136106c36182ab01162d0c57c408b85060a9411c87f116ca282a032c0270006184c057884314261b645258a0a807b2bdc4358e2c8057009c0018d09050e36ec0ed8b0515f60e7c57c4003960a05d457f8027163a25d45828af7047e210c0018a4b0116030c01e82a91e421b7c37d89c9005606446b48e5715fa1cec4488f1c8057000c0458027163a2bdc01e8f210df6292c36f89c90bf6117c0618aff03b225544ba8b05047e210c0c6888f1122347c3f4874107da0b6c0158137023a0194502402b82ae00ac580417595f61ebc57c403d8116030c525800315fe2bdc4aa8975004e2c144af8d571146223c0d6817f118a06440c685990e96320472c85cd0fba1f5c1f68175007a1fcc56941ad8116030c57b895512be223c4ba8b050626000c57f8027163a08fc3f2806b15fa06b457f81d915ee25540138b0515f21ebc0b9820703e6359a0d6c5550bf600fc57c8487179602f408e418d95ee25544ba8b05047e210c01385550bf63c7401f8afd090e0472045caff004e2c1411f808b0262003400980151f822be2045c97515ee2c1411f8aff03b2062c272895520620634464841102f22be2001c02714261b2c57f81d915ee25544ba8b05047e07dc0d68003031613944af8d5716363f4404588d880072c140618313004e07dc3a3816f15fe076457b8955163a08fc00182a91e4210ec37d85e50345000e7478db9001635dc10490131b36371431a8b0501860c4c69f802714261b6436587470df207dc5258aff00122bdc4aa8ecd047e08144ca877b1146390471b82cb1a5623144b1894d0fca3c9c4558f0d1e3e3a9400141ad8db2292c0138a131086128c78b81ac847f152c57f423b95ce23dc09040459e8e01144c542398bd2009a01bc027063a00da111c00b0bf1045e08b802682db05bc0b68378828f004c0a38afe838b076411141af8522001c0d74121824207143e74237890a0a1c14f8482846b256c12b4003960a000c29741e380161202025c04b15ed00e60f18038845f418c0dd40438086009a116cb3115ed053e003814e814f029c582410182022bfa114caff000610a20d4c00b0351016e02d8026807f05b401f421596da085207ac29101e901f603e8af6822711c40018112844f15fc0ce410f8016043a0f3c1e715fd067e143819e81f30a4407c40ab800e02aa112c015129101860058060805f0a440174221800e239a060c0c1082d039607284168427001c61842039a5604420cecd3f12e60672090c2030241001e003800a83c7078c0054209801635dc54984d0840b209401342038d6a000c73041fd844e2c1a0eec1dd160d07be5588b0683d3000c1564045800601120e6cfd3160d07262018b06838f1d6c58341c580061f520b2c165160d04d609a8b068387113c583403380662c1a0e0c00309e906d600181b4837f206458341bba08e2c1a0dcce71160d06de6798b068363000c25341a1838e2c1a0ccc00309d9065e5c68b06818f031c58341819f7a2c1a0bac0031475058e55e8b068133026458341618cea2c1a0a9cbdf160d052e2de8b0682933a54583413780062dca097cb51160d04b60018dd2823b000c58b410b8ff62c1a07dc695160d03de3488b0681e318b458340eb934e2c1a073ca81160d036e5438b0681b329ac58340c98ee62c1a05ac775160d02be4cc8b0681532a14583409b958e2c1a049cac5160d021e3158b0680db000c274406793522c1a032cabb1725000e0018b0480bb3a944ca8eda80972c040418092808704140838f9e802f0bc420f8c5480072be40018fa5002e12ec1898aff04a202ec05e885516d1005e57f80031ac20aec057400395f22bfc7d28017004e000c57e87570c8e38a400380a903b2) (ReplayFast.packedGroup 6 0x12846958d2d172e277c6c68d8b1e4e04bc4b98aff0c1234fc0bf828f05760a1c2b980b51b9a1c7a008ce1b1b420f82001caf900262c140018d6115fd000e0098b050006062c57f400380262c140018b8f0822104c0bc40038022000c58085051086292c4ba801300822bf416081d115ee01d401b8175160900de31d847d09463c5c03681b31f460e0c39b872b045e09ac5f483270c023f4404b880e8023004c008908b15fd00460088e4100f626940378d7704123da40209053157e2bf43f58d8d006e2e5c6d580b91d9a004c0258f0d1ad63ff458284bb0626074457b8ea500ea05c46d280ad00063a4481b8be5011e1bcc582408f830e1d8c70a84a3082225c44fa404b960a0fec644404180262c1403a806b04ea18ea009c075016e004c0358afc80270044720807b0026030c4d2806f1aee34fc470856d2026366c55f8b051972033405c8ea50fd602dc766808f00962c1400980c3062601042a58afe811f3c346b581711b4a36e40088e4100f601bc6bb8013194202dc65c8af700ea000c0358e911b1a023a066c06f1b8a083404f40b9994e1cc405c40b78096004c58280c306261f942a58afe815b2c0474790370399012e00980c3160a012c2598407062602b457f8113193102b60018b008097012c57f408f9a7e15b48098d9b1b8a40dc1d98be50f6e187c771405d9d4a081a025c013160a01d40ec854b031e064402585050b8204b4375806b15f9012e0018b00802736e4582806f0026012c0088e4100f6004c0568afb13be01bc69f8d2b146a0c2c6bb856d197239dc6cd8dc50e6212fc34e8ca7007e328c582807500ba065457f8c750a9602c457e82b9011d012e580850507962bfc0ec854b052202c40d78c7d15a2012c0c785c080bb26540088e4100f60c2c4ef8c4100ea01bc6bb8ecd1e3e01ac57e8d8d0fd605ec2c38da50b7617dc02e81f6815b1ebc582408f9086292c03a8ab90dc61bd4693403f8f6605ba009c013016e2c1403a8aff03b2152c14880b10262012408a831310aa023c259803f15fa01e405683111fa902b657d8b01072a083a047cb0500ea01ac63a8afc807f2c142a58e72802732e469f806f1aee15b473b8d9b1b8a02dc01f81df002600345828075011e14142e081eb15fa1ccc0cc806a811f116405b8afb160a2c044aa823f019a228c716856310ce074c44c8b9f015a067c31c403f95fe25d475280ad03be116400a8013001a2bec0088e410d3a329c03d8b0500ea3b342a58291022a03c420381b516023a3c066899512aa40dc0d68e2d1ade00fc5f281d3033e36942dd80cf0aa641bc1ca808f03d103c6582854b00ea01ac7398afc819b2c0403a8955007e2bec32186410c8a051c42888c51222376a05bc7af160902ae76f83b31b49024657b8ca1131e067203dc07b160a2be43d78afa80f72bfc57c8b050f5e02440558ca100de2c042828b050a96076465c8af900ea35dc695807b1b7202f405d811100c20bcc08e812d0262062c1188d8b199e3334291851d0b820c4c25d8119025501ee582854b03b201bc6bb80b700ea01ec845806a80f7277c0558d2b1a7e06a403d8d8a816f2bf45ea80f0815732e457c80b71609024665c8af9160a02dc001408f83822bf203dcb0500ea01ac20381d1000609d40d88b00806f404c7fe81a68023004457c87af1609004657f803700f600440c88b0480232bfc008800f03b2246c2a58b0480f700dc57f8af7160a152c0c8807b15ee01d44318f2117ad01ee57d807514662bfc0ec86c3020100de57d8aff00ea023c57b8b0510c6033408d818b01860c4c01b808f160a2bfc08d818b01860c4c0c788c5019a02ac2a58af700ea2bec51981d900de1b7c3618d2f0ac204a40c281570a0a047409b8abb0822215403d821f03c22be457f818f0a9607643a68d6d012214d42c0412995fe152c03a8441163e20ec2a08fad0f2a282a01bcf21006e215422c858b169900de57b807515fe2c140c580c3031e23142a58afb0b3e256c51981d9026e2c040ab8823025200dc6478459100e185c445412980ea244c5808aff160a152c57b88631e42256c57d8a33046a355c4b386b30bc625dc4b587d703461bbc3aa8b1282372bfc0478b050a962bec57b859f00ea28cc0ec811b0d8619fc0b98af88237023c57b807510c63c844ad872682032bec2cf867f02e62be2066c08f00ea218c57d8af70b3e28cc3d88f2117ad02ae047807510c62bdc4ad899d1e421c9a047caff011e152c582408f960a04045808951011e021408d80ab1ce62be2055cafd15f62bfc57c8d6115a202c44628e29041d023e080808f1cb62c02047caff03b22bec03a8a330522040458088230156023c7398af8811f2bf455c86e300de191c15f8aff05222bec0ec811505020404580895100ea244c519812900ea2c044a88afb0a32023c0668c1714961d0a094c21b01c615840948189030a03342aa8e471532220409940ab80ea01bc10f89b9015504a657e8ab90dc601d457d8a330ac2073c0f0855082032bfc14881d900de06bc768822702022c1408e8129029a2bfc1138b05023a07642038447026e063c23e414d8456191c114815b07f608440a6852a845702c457c422795fe152c582410180de2bfc14881d91da22c1408e822b1a1a04040c78411026d08366db81d10a960ad427d420790660bb45f241f79e06)) (q (ReplayFast.packedGroup 6 0x17665c8e7701da0624695403fa0aa00fa025c0b91ad5009600d8091001635dc1048f690d363b3465c8e55036e06e40158d2b01de3a4457f8ca7206e2d8c0b7891c803702447668cb915f2002c6bb8003041208140138ca115ee006c72a802b1d222bfc0048b631e1a06dc695897b1b36371481b81b915fa0ad40e58129149600f42e58249098a263c2818d5f0f6e0ecc6d28cf502421ff47948d4d1d4a3ab200dccb915f2004c0058d770412006c012800b1aee009c10481891a5625ec6cd8dc5036604647488061182240dc02e4025a026030c6cd8dc51d2e06d46088d4b021d006e00d802b1d21006e7668da519722be40058b0519422bdc00d8da11be61fac262898f1b162bfc01284b50312062c69585030406012c1438c3508fa25fc4e9404b95fe3b341028b0503f6068c6a68ea51d59009657f8d8b1d9a32e40058205194234fc061897316c6080c7868cf502421ff47948d4d1d4a3ab200dcecd1b4a002c6bb82091ed21a6c65c8af9002608145828af71c36304400d8d8d1b162bfc00481cb056a009457c802715fe0ad40e58af71a7e062457d810103620a1c0b8809d0d0500964188d9b1b8a329c81b8025004e2bfc57b81b1050e05c4014809d0d05009606189a516c63b7c7868cf502421ff47948b7b1d7e012c1438609004a187c75281ae8097009c04b800315ee01d4014809d0d05006e7668da515f22c140258d3f096a029c69f80131c3630447668af9004e025c0018205160a07ec03a81db018e292c0de8aff007a219c15d81a301922bf409481591d4a192400d816c80973b346d28af9004e2c140258d2b01ca3b346d2804b1b82004c70d8c11001635dc65c8af919422bdc4d28edf03762dec75f884f1dce25cc30f8d4d1d4a3ab20ddc20515d204843fe8f291e1a2d8c57f40e581ca030a0dcc1b715f62bfc5828e5509660c4c063897510862be4001802702ae0a1c0d985ab20d6292c01e81010132106c41c80011ada0ae20abc0c7004e025c0ab41b795fe2c1472a84b30626031c57c8027012e000c21f817f139e0a1c2048075037a149c43380c915f9010665c8af9001635dc0138ca115ee258c4cb8d5f199e333483b86e30d4a0102048ccb915f2004c0058e1b00c236846f98d2b031202420dac9a520aa01720abc1bd10ce055a030c0131c36287403041b3960a12d40538af883632bfc582818b096a2be411183130acd029e1438223186a2bfc18980bd0176062c2d580a68313000c58281b118a6062409b840908161ba457c41b195f2009c58280e595fe088c1478215008e0a1c70281fb01763e22025c20501ca2ba409087fd1e523c340258b6315fd012e57c8b0515fe088c025828703f5039676680e500122bfa072cca112c6004c70d8cb915f2002c6bb8ee7109e03945bd81e30711020658080812069061e0c38e3903ed000e001861282a7000c0a941af800616e2033c00300cd045e00181168353000c65241a7800607f2062c0030189068e00181fe81af000c06b8b06827f000c09f41a1800607720cfc00303dd067600182d1160d050e00181428333000c3478b0680c7000c0318b06832f000c0e4419580060dca0c4c003038d061e0018494830b000c3f38b068303000c10e417b80061b120bcc0030b2505d6001853082e3000c2b94029800600a202ac00300a905960018164826b000c09a41638006070a0b0c0031df62c1a019c0030065056e00181be82af000c4f6415180063d14583414d800606ea0a5c0030371052600181b6826f000c0d041338006065a098c00313322c1a063c003018d04be0018180825b000c7f2412b80063b2458341298006058a04cc003013104760018c028237000c0b0411980063422089c0030295044600181488217000c7074101800604ba07dc0031bd903de0018bc681e3000c53140eb80061a5a073c0031839036e001884681b3000c46640cf8006042a066c00301f5032600180f6817f000c07540b78006406a05ac00301cd02be00180da815b000c06c40a98006032204ec0030169026e0018666812f000c0574093800602a2047c00307c5021e001809d160d01ee0018a2e80eb000c515406f8006026a036c003012501ae0018a18809b000c043404b960a030c0c584b50685010658f80368027004c65c40378006009c05786130f39004e0018af9001635dc013804d00062bdc0099077004e333c57c8ccd0d4a2c7c356800b1aee02bc309804b00062be43098027160a01ac0018af7002641dc0138ccf15f233343528b1f015e184c020806d00062bdc0138613038e14c40ed85cf006d01b64ba88431496282c01e8737123e30fc24840418006004c6678af9199a1a9469b8d1115ee41dc0138b1f001635dc5828d3f1cee2e5c7938d8d1e921b8c6968aff0c12084c2b98041131d01ae58088eb050e1822025cafb1a56069c4ef8b971e4e36347a486e31a7e2bfc02582870ae63294362879f0f2602a4715891f1076195c5dc8a0a8097000c57f81cb05822c140c586e3004e02bc0258223108604d2026cafd1b162e5c07681a71a5a04bc0268287087e01aa026c003004e184c57b8531016a1a0a025c003004e02bc3098b05062638442b3878680831e4c715403780062c14189849d1e1234dc16084bb009a071c0a88cbd12ea33e415482688027000c57c800b1aee009c5828ca1017e) (q (ReplayFast.packedGroup 6 0x2bfc58083cb01ea00ec57d8031052202c403e81051d9a2bf40cf810100723c3428a82ef18f20114040806917e209b407f8001130e241c6818be2807335ac57f8c7b1a7236e47208e91000e35dc6c58ea517ca36940458d4d1d5a1edc42781e5197100de581851505de31e4022808100d209b407f8987029900660018e410d3a36e46c58aff000e35dc0128b97004e15b46c18dc5194e3a4469c8c7b1c3606b481b8b01079603d401d8031052202c4082802b1d9a006415882bd0082390457f80370072000c582831716020b8c00a83cb000e020c1488515091e0e4c119849318f225f46a2811f162209bc091848480733c346b5803880832fc4571804500822c0a00cc00300322c041e58aff01062c141488afd033e19ac390827f03b60b8c18b82870a9203ec0ba851916060e841c9811f00d203fc597871907be0144027404780062c145808291011901160018b010796001c148851505de351463c404180062bfc14880b116020f2c03e80f500762bf40cf8175013a2bec0808682807f32e40f2403998f634e46dc8e9115fe001c6bb8d8b1d4a2f9465c8da503ca213c3db8ead1a9a022a01bc003160a0c5c58082e3002a0f2c0418b03091e0e4c119849318f225f45d780d28057000c57f8b010796020c58280b115fa067c0c582bb0f9640b406881e70e42076c10b813705c60c5c07d8b030a320e4c2498c7900ae22b41de8069165a261c0a6402780062c041e58aff01062c140588afd033e34fc0c582bb0f9640b406881e70e4215242a181db042e04dc171831701f62c0c65785190726124c63c81f1149e015c456811f00d20ee40928103162206ac07c402580062c045828aff0162009469f818b05761f2c06881e70e42085c1738d2b01da32e2012c419197100865818a331602023c4a88b85014a0444220401b9bba3262009c0bf03010046010801d16060bac1c5400b907a1fe40f683b2800700e47208aff0012006c6dc8027001635dc1048ca1006e404c6cd8dc5002234fc0128d2b12c60804009806d00de0a1c31a8ac1018626947668cb9012e000c57b802b1086292c0a880411d222ef401e8afd1b1a0c2c3db81ed02ce1fac01f83b30b0e36945bd85bb030d00e600d802715ee210c0638bd7029618c4590402580260a1c01b80c315fe2be4582817f02fa007e0938f5a80272bdc0098631003e05ac341401f95ee004c00d814b1e41004e01381a90a3204645808037018634fc57f80091b722c14009801f02ae30f40208afd029e34aa00fc013004e06a4049809702f600dc69f8aff001236e400d8cb9001635dc0018ca115ee045c4f1853b1abe25dc0128972802736e40058d77041200dc8098d9b1b8a00443fc802702323a440d4863515822bfc00d8f1f1d9a025c001820515ee210c2e78bbd1c8226f400f4011806e34fc57f80091b7232e457c8013001635dc0084037804e00e408c8e910352002c6bb82091b72328401b8d2b12f618d40308d9b1b8a2b0457f800900363c7c7668cb9040a2bdc0228a11142626f448f8f0d0a06173c0ab8e411abe1cc40a140458036009c04b800310862ef201cc0371a562bfc582818b00362be40138097050e30d43ef80bd017601141898b7d0be200e478689dd15ae060c372809a808b2be457f8b05050e30d405d80bd0fbe01b4037818b006e2bec0238bf11fc205cc78680450036009c04b800315ee390467e88431fb5011e57f8b0503160a1c57c82251e1a2bdc61a87df008a2f5c72040459b72002c6bb8209194200dc695897b1b36371403087310c6a2b0457f800900363c7c7668cb9004e025c001820515ee00ac42189751d22050c02288430036009c04b8134808b357c281907700e500e60058d77041236e4650897b0c6a01846cd8dc515822bfc004801b1e3e3b3465c8af9040a009c5828af71caa00ac4218bd717923a44720814318220114494850302a2357a01bcaff15f20aec5828047006e0a1c2c2831702a900de57f828f15f20aec582818b1b72006c78f8ecd0026002c6bb82091ed2009c04b8003040a2bdc08c81a903f601d410b8b011d2214646e6839f0a92150c01b8aff160a2be4013828f03160aec04b800300ea37340d4851902322c040fd849d12ea33e44f1803902ae2bf201bce550b9e30f40ab8e4115fa414c34d87eb169622346e28e1b1c76329c74b8c11008a3c341208220804b247c7a88a431679007e786814280372bdc00d8e41004a006c7208af7003e06cc2e7401f803639046dc809115ee009c4318af9003e045c143843f15f604047908bd6804b030c0d985ce803f006c7208db900162bf43f58d771b1a007c57f8af9160a05fc0be8527002a037200fc433109e34ac57f82091ed201746cd80131b5616a45b18f0d134a009c4318ecd040a2bdc56087f9003e34fc57f80091b72009c4318cb915f2002c6bb8ca115ee0a8c6678ccd20ee1a9458f8bd7006e1b7c790401f836a00fc6d28d6b19ea04843fe8f29003e009c57d8a3315ee167c37d811b025e0a743d885611d2227d40608d4d1d4a3ab200fcf2117ad006e6dc8091004a304400d800b1aee08247b4869b1d9a32e457c8b05003e055c14381b304462bb421f809f134a3c34025401f95fe00ac748800b1aee08247b4869b1d9a2be457e9053003e0ad40e581291b8a172c6539037049205bc71d80ab05e9) (ReplayFast.packedGroup 6 0x96462584531c3610cc0c68c11109e3b7c75f800b1bfe36942dd8043008a2bf42d981a4808b00b402280d3089a0592022cafd019203aa021caff02be00b4062404180062bfc148894b021a08b201cc01d15fe003c5f882e503aa075c2f881db0032124c57e819f032e039c4c44037800600742498021001e2bfc058829115fa0c4c0f985d5006e01e45f882e513060d3c1aa8706806f000c01b84010626007401081f30baa2bfc023849301622bf45b18c9900960d941b18ccb019900de001800f003a2bfc023802101620a4457e803700060c4c24981d717e2277417283591a3100de03c8b63026a22840d2401d9606007400c8afd0ad60652012cafd033e039c0ed800300462bf457f80b1052201e40cf80db032a292c1438fff1e810076581800f0032000c57f8023003a2bec57e80b1033e00940ed80e6804b000c57f829100f2009446286fd15c600b2012cafd072a083a011c00315fe02c40c582bb0049008600c8021004621e443f88b915fa2c0c047819f012e2e142ca401d95fe2bf400e813101e1008e00c8023050e188a011c00315fe02c401b803907e6008c46280428047000c01c8aff008e124c010888110fe003c00c80b115fa067c02088b900460afc6128ceb05ca16544b4898880472bfc02380210046006457e819f1172307c2ca4043828e36a2020c00315fe02c40108023001e00641488afd033e0c5c5f880791172307c2ca4039832e2bf2010c00315fe001c011800f003202c41488afd033e254442f8021008e010401c804115fe0084023885f0032254457e80a9013a010c4118a331116165c02f40438006008457e802315fe011c058829103b601e402583f30082006400885d500862bfc0238afd1a0605140644043808a14ca01cc07b01b2146414380370086340c01c804d15fa067c1f9849300f62bfc023800105ca044c07186bd011101365f8841508b201dc10d80e30d7a051420d404380062bf40cf801901b20a1c03d808f0a322bfc02384930046003c0588291009a000c24980b105220fcc02280430a6501363718a4b05721e1c16c82bf00f233ac1fe82e501a6044c23081f51e2100e60018afd033e0364143807b015e02d40478aff008e124c0b286e314960ae43c382d9057e1f8467583fd05ca034c01c8a1b1e422032020caff0042011c00c8041015a188a020c021012e100457f8afd008201346818afd20d602da026c045032d012e0b185b30349011e001829100c90116001849301620a4400885d5066608b406983c707a611340fc8af48083000c00c80230042025c200849315fe217c4a880b115fa067c0208d0302a606143718a4b00ce015405b804500a625142ec8459118a063c036896d191e17c481f854f05ca034c4c48acb019e227473f40458802217c57f815300ce02dc0298459050e00dc6d44041800610042498aff01620a4457e8e270a661754083801105d6034c3718a4b1da619e2010cb03012e000c57f8b0302920064411808f10be2544058829115fa067c03d80f10c062bec5198fef111614cc60985d507960014010403995fa067c033804d00f6038c08940238072006200fc003000e0a441bd837f004638ec0cd850b0baa381a00ec28702fe007a007c003001e17540018aff03222aac074800315fe02c4148801d04fe2bd401282870a862c0c22b849305d600c201ec00315fe0a4457e828707ce0692016c08f15fa04740b481a0801f2bf40cf8b150632000c57f8191016200b457e8605003200341488197007a01041438ae303b62bfc0c8800f0896003457e819f1b5204fc58140418006112c57f829115fa0474008841d1a9e00a4105403d95fa067c6e583f303322c0a01cc00301a2188a01bc003052207540c7827c806b000c093817680632bfc57e819f042e04dc069402795fa067c0958a4b057200f422040198006006457f8b0101062c14058829115fa0f2c013803100760ca419d833715f600dc02080390a660424025828701a2011c0cb8c5d118a01140eb8ddd1a3200d47da84b1075e14341d0404b82b6060457e404580062c1457f80b105222bf403c80d68083000c57f80b11602020c14885d50a6600dc018803b15f6006401ccafd17ae056c0808f20806f000c57f803100320cdc58083cb010602c41488afd033e2c0c28a803700062c041e58b030a2a020c57e819f0326225a01bc87d0102225a018c00316020f2c57f8083160a02c41488afd00fe21f401b800315fe0a4458083cb0106035400c8b0515fa00c401c8001062e05545eb8afb02023c8201cc00300322c1458083cb15fe020c14880d50162009c018828715fa2fc4571839f191e2bec22c81011a06056c20d40378022065a018c95b0d19009e0018b0107962bfc0418b0501620a4447d8aab18fa00c4070885f01d209fc1438d20804b000c57f82910cd609fc1438216803b000c0588549057a09fa00cc00315fe006458083cb0522020c058887d003a009458082e915fa065c01b82fb004e3b6450a802a806f000c58082e90796020c57e819f004e0e8428c80c702f241ac4218161149602a4509815c8057031c8358160804f2c0457e819f076e225a012cb0515fa00440cb4019800600ac720869d1b72362c57f80071aee00945cb80270ada360c6e28ca716020f2c74880b11a7231ec0828e1b206e06b400c80370006)))) (q (q (ReplayFast.packedGroup 5 0x12c42558fb5078a186c681803300c6110200cc003160a003c5818aff000a0a440038b010106028c10b828703ae075400885f118b9005e0a1884f007d00460cb8afc801f000c57f80050522001c5808083014607540088217050e2c1412e800f03ae36a40018aff160a001414880070106028c059814103ae323c24988ec801f000c0eb81db0162003a008c00315fe001c00282910106050412e80a303ae076c58280b100220a1c0078caf160900460018aff000e0014148808302822c140518afd033e04dc657400f93ba06440ce827e801701dc0514005960a000c00c8aff01620a4457e819f001e008400e8493000a062c15d80d1205a079c39081c5026e076c18b82e501f600c44c1811301e607d42ea8eaf00aa0102002c003003200740028aff01620a4401c8047022a2bf403c8c1f033e1654001801d000a2bfc0238afd01620ae2002c00300720064007801d15fe011c058829115fa0a1c5af800b10d60c5c23b80050baa0044047802d01e2340c4d9822d064a037a008c00315fe00740238afd01620a4401c8079050e00640078b5f001621ac18b8477000a17540208037003e124c0d280290b66004457e84550055004606982f106420264318822c800b000c57e8aff008e02c41488079003e124c0cf82eb000a012c01b86e301ce292c0d282370f4e034c2d6889d15950016001800515fa2bfc02380b1052201e40cf8011005a03c468186fd135e26d460f81330b2a025460b85530b1a255c372871100762c3c09c400b80062bf400c801d15fe011c0588291007201e4143801f092600840cf800b05d6260c07980d3005a326437e8a4d183e2eec2ca400b80062bf400c801d15fe011c0588291007201e4143801f0a861754020800b05e20bbc01b804d002e2bf404e80a90d05005e299822d010a255c785800300322bfc05882910baa001c1168957003a0b940078af5008a023c00b404d8006007457f804715fa02c4148803900f20a1c00c85d5008200dc007801f00160b9457a8543033e03ec0ba8519008a18c46818afd033e02dc03a40458006175405882910a6608b403b83c7082a113409d4043834a16cc05b403795fa059402581a5019a00a42d98f98803f067c20083f300960362005c003003a124c010898315fe02c400c82870baa010457e80470016340c318812d000600742498aff00320a1c0108983001602c42ea80410c6205ac341400b8006006400e8db915fe001c6bb8d3f0ada0a1c05885d5202621c46e28d8b172e0084720869d006e3954148803915ea0af41588543003e2b545af8afd00f23b3402384931c4e14cc116841d01060f1c1be80591d1e) (ReplayFast.packedGroup 4 0x1c14881d70015002624982968003000c57f80050522001c58080830146075c0078b03042e2c140ea8001006a2bec143802308ce02c457e819f12ea0ae4421872f005500060018aff000a0a440038b010106028c0078b03042e0a1c58280230002127457e8afb020202c403180268003000c57f80050522001c5808083014607540eb800f1606085c1438009160a008c00c80a10036000412d8219027a004400f8afd15f6040423385f118ba06446478ddd05c601c41d080630ffe069c220400980062c04748800515fe0a440038083014607540eb80b31e5e003c7868b051606008c10b82870032028400d800104b6086409e801f15f6038c23a806d1b7202c457e819f063e0074371809700922fc47668fcd05c6002406583a11c8203f464c8fb90776304c70885610e222c7c7298e4480132bfc00380051be6362c6bb8d3f0ada36bc6e280091a5613547d88b971c361cc478f8a9f0b522b0400b401f8796000a00ecb050966021c2048c988037000c12a80f880330f3c001400180062bfc0038005160a003c58182911602020c0518217050e075c0ea801902fe06446478afb0002000c5828aff003206440028291000e2c0404180a303ae075418f80110966006a000c0111bba17c40018b0500462bf40808001000a119c57f80711932)) (q (ReplayFast.packedGroup 3 0x2c457e819f03162d7c15c85948013002400180010a322bfc058829115fa003400a845903ae1c8457181e7057e010c07b40098012076c7c58b0515fe2bf40cf81db03aa168c6d440098006079c00180010a322c1457f80b105222bf40cf8ae300f203dc035809d0085001e58085151606008c04b810b00f6076c3018ae300f22bec46280d680032c140028aff0002002c0128b03001e001c0048c8e800f2bfc582800f000e001400080251606002c57e805b03aa36a414380130389003e0018aff000a000458280251606050400580b105222bf40cf8b8907fa27740178c8f15561f2c2db81a5007a04dc03c400b8006) (q (ReplayFast.packedGroup 1 0x31d457c400195f2000c0008519160a2bfc058829115fa067c00380010a322c1457f8afd033e009458180470012000c57f8b05004a2c0c023800508ce) (ReplayFast.packedGroup 0 0x58280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008848000040080004000000000000000044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008848000040080004000000000000000044020000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008848000040080004000000000000000044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 158, 175, 186, 207, 210, 215, 219, 231, 234] 0x48008848000040080004000000000000000044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
