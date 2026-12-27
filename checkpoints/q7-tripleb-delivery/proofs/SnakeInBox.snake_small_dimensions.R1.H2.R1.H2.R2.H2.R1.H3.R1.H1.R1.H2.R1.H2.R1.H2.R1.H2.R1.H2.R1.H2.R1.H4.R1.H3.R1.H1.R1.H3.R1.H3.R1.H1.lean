import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3bc758af)) (.fork (leaf 0xf61cc3583b) (leaf 0x146685286))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe05b924c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3344e88d)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x87)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfbdf03de)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xc357f2fc)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12fe5827a)) (leaf 0x1d6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15a2744688b) (leaf 0x148860))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xecdd2254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xb2d5e2ba)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x139842)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7a0d416825)) (.fork (leaf 0x13a26c4681d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x10760740c)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xd2d9e33a)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x1f63bc7586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14624c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c678c7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11862926c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1025fd260)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xcad8e240)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f8ce)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14224447889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf45e1258)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13b8c6)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10d613424)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x14167b284)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f63d479873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xe2dbe37a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622bc568ab)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11562326a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f725e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xc758723e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13365f4bc)) (leaf 0x10f1e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf05d9256)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13a8c4)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10a60d418)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xd65a5348)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13de74282)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(bitC h 48 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1922a444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1298a2)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11c63126e)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x151872))) (.fork (.fork (leaf 0xb615429843) (leaf 0x131832)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xced96242)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023f46e8bd)) (.fork (leaf 0x12e25449883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf85e925a)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbfd782ee)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12be50278)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf61cc2d853)) (.fork (leaf 0x16629451883) (leaf 0x2b3))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x110619268)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xdd5b324a)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x143856)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x114a27)) (.fork (leaf 0x1f61ec3583b) (leaf 0x148689288))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11462126a)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x6704e)) (.fork (leaf 0x1aa2744a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12f82e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11f80e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13e84c)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19a2744888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee5d53a8)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12263d272)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x10960b414)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xd4da2246)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be704de)) (leaf 0x1d638c6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15224444809) (leaf 0x14685c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe75c738c)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63ac6d8cb)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11a62d26e)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1322240c809)) (.fork (leaf 0x1b22844c889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x121892)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13766727e)) (leaf 0x1ea394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1a224446889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x12d82a)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbdd742e6)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x129e4c276)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x10e615428)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x14267d284)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 15 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 34 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e638c59873)) (.fork (leaf 0x20220438841) (leaf 0x1458da))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe45c124e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x116e2626c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1005f93f0)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x120810)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1346614c0)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14a864))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf25dd256)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb8d6a236)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x125e44274)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10c611266)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13f677282)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 37 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xeadce252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x11e635270)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x105e04406)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xd0d9a244)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x139e6c280)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16625c49883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11e80c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12de54278)) (leaf 0x2023846e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e440879)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2bb))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x145683286)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 35 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1f61ec3985b) (leaf 0x144858))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xe0dba24c)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de33c5788f)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x113e2026a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x4f01e)) (.fork (leaf 0x1aa2644a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc4581300)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x130e5a27a)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19a2b44688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xeddd4254)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x11a804)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12163b272)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744d81d) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x108e0a264)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x123896)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f4dc)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x18628c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe6dc6250)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13783e)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcbd9031e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x136e6627e)) (leaf 0x1ea3b4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63cc758bb)) (.fork (leaf 0x14224446889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf55e3258)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xbcd722e2)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128e4a276)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xba16c2684b)) (.fork (leaf 0x1422744c821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x10de14426)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdbdb024a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x141e7c284)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 3 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 41 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f63dc798b3)) (.fork (leaf 0x2022043e841) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe35bf37c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de3ac578ab)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13683c)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2744a815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf825e)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x133e604be)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19e2444788b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf15db256)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb7d68236)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125643274)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15587a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10ae0e41a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x124898)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x13e675282)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 40 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19623445883) (leaf 0x14785e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe9dcc252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1388c0)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105603262)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x122814)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x140850)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023fc7d8df)) (.fork (leaf 0x16625449883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf95eb25a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc0d7a2f2)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12ce52278)) (leaf 0x1141df)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xee1cc33863)) (.fork (leaf 0x15629c51883) (leaf 0x2b7))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x110e1a268)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12689c)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x144e82286)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023c4768d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe25bd24e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da394568a5)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x72064)) (.fork (leaf 0x16a2744c895) (leaf 0x168eca592))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf625e)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xc658523e)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x132e5e27c)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x149862))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12b826)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12363f272)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13a2544681d) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x109e0c416)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xd5da4246)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x1418d2)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15226444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe7dc838e)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11b62f26e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19222424809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x103e00260)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xcdd94242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x137e6827e)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x110a1f)) (.fork (leaf 0x1a228448889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xf75e725a)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11d88a)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x13c848)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xba16c2a853)) (.fork (leaf 0x1c22844e821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1348b8)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xdcdb224a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x142e7e284)) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14622c41803) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1288a0)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba354668c5)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11762744c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1308b0)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xc9d8c240)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x134e624c2)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12c8a8)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb9d6c236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x126e46274)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10ce12422)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1428d4)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13a2444688b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12a824)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb1d5c2b6)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x11f637270)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x152874))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x106e06262)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xd1d9c244)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8)) (leaf 0x1f63b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x85)) (.fork (leaf 0x1a626c49883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc2d7e23c)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x13d8ca)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdfdb824c)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x145e84286)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1de3ac678af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x146685508))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe05b9370)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1da3345688d)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x4e01c)) (.fork (leaf 0x13a2644a893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xc3d802fe)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13065927a)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x19a2744688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xed5d3254)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xb355f2bc)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x1398c2)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1328b4)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x123816)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f280)) (leaf 0x1de3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 17 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x18624c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe65c5388)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a233c668cb)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x118e2a26c)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcb58f240)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x13666527e)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63cc758db)) (.fork (leaf 0x1a224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xf4de2258)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbc5712e0)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x128649276)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844e899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10de14266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x14167b4f4)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043f841) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xe35bf24e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3ac568ab)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x115623444)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xff5f73ec)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc758730c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x133e6027c)) (leaf 0x1ea3a4728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15e2444788b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf0dda256)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x11b806)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x124e42274)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2744681d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ae0e264)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124818)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x13de744e6)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x11e23445883) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe95cb252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1da3ac728e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x138840)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1318b2)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xcf597242)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1386694d0)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13625449883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf8dea25a)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc05792f0)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12c651278)) (leaf 0x3bc3f8700df1b43384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x20238440861)) (.fork (leaf 0x1c629451883) (leaf 0x2b5))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x110619430)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12681c)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x144681286)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 35 4 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023c4778d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x148689510))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12789e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x17a2d4568a5)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x114621440)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfe5f525e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x11f88e)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13e8cc)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeedd63aa)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb5563234)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x122e3e272)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x109e0c264)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd55a3246)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x141852)) (leaf 0x1f63ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19224444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe7dc8250)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a8d3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11ae2e26e)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x15222414809)) (.fork (leaf 0x1b22e44c889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1035ff3fc)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcd593242)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16228448889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x12d8aa)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x11d80a)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x12a64d276)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x134838)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xdc5b1360)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14267d4f8)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 15 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 34 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x12622c41803) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x128820)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc5d8b3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11762726c)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x130830)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x120890)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x134e6227c)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12c828)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb956b236)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x126645274)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10ce12266)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x142854)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeb5cf252)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xb155b2b4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x11ee36270)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x106605262)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xd159b244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13a66d280)) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x5)) (.fork (leaf 0x16626c49883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xfb5ef25c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11e88c)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x13d84a)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x145683504)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de33c5786f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe0dba372)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3544e895)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x113e2043e)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x6604c)) (.fork (leaf 0x16a2744a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xc4d82302)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13165b27a)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2744888d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee5d5254)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xb4561234)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x121e3c272)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee19c1b827)) (.fork (leaf 0x1422744a88d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x10960b264)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd45a1246)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be70280)) (leaf 0x1f63ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13224444809) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe6dc638a)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac678cb)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1378be)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x12222408809)) (.fork (leaf 0x1722844c889) (leaf 0x150870))) (.fork (.fork (leaf 0xe214426849) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x121812)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x136e664ca)) (leaf 0x1ea3b4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf5de4258)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbd5732e4)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x12964b276)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x10e615266)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xdbdb035e)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x141e7c4f6)) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 15 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 38 4 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 3 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 34 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x2022043c841) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xe3dc037e)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63ac5d8ab)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1368bc)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2644b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xffdf83ee)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc8589310)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13466127c)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf1ddc256)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb8569236)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x125643484)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1338b6)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13ee76282)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 40 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19626c45883) (leaf 0x1478de))) (.fork (.fork (leaf 0xb212422809) (leaf 0xea5cd252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63cc758e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11de34270)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x105e04262)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x122894)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x1408d0)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625449883) (leaf 0x14c868))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12e82c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc157b2f4)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12d653278)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c440871)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b9))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xdedb624c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x144e82502)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xe2dbe24e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17e2dc578a7)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x114e22442)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x73066)) (.fork (leaf 0x1aa2744c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xfedf63ea)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc6d8623e)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13365f27c)) (leaf 0x3c43c8730e41c630851062))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023e4748b9)) (.fork (leaf 0x15a2744680d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12b8a6)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb6565234)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13a844)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d264)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xd5da4346)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13d673282)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 37 4 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19226444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x129822)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11be3026e)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x103e003fe)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xce595242)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xea1cc31853) (leaf 0x137e684ce)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1a22c448889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf7de825a)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbf57723a)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x13c8c8)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14e29451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x10fe18268)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdcdb2362)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18622c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xe5dc4250)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x117e2826c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x101dfc260)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xca58d240)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13f84e)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x11718f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf3de0258)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba56d236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13b846)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10d613266)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd9dac248)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x140e7a284)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a8a4)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xb255d2b8)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11fe38270)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x107607262)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd259d338)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1de3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x7)) (.fork (leaf 0x1a62cc49883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf025c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xc357f23c)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12f65727a)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdfdb836e)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x145e84506)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b6e1978ed987c60ef276bc7670eda2272767c7191d9d3b5618482f31da70ae415d8e1e9da33aec37e8ecf8e3a3892766c4e111053b2e1f1808d03453b2606680cf1c453b1e46d85ac9d8b20f441a83c49d871b2c3678e209d8306b446381a89d7f0c244414ebd8d4e222275dc88b0df237fc37e4eb99d663ade15a82b11c3d3ad61f1888e9d67092c73c4eb1851a0a4c7114eaf99de33fa735ce6b16993ab67358b4a9d5739ac5a44ea99cd62d1a753ce6b1689396e72d8a669d4b396c5324ea39cb6298a750ce5b14c13a7e72d8a5e9c9f393c52c4e9d9c9e295a74dce4f14a93a667278a529d2f393c5284e539ca628ea74ace5314713a4e7298a369d23394c51a4e8f9ca628ca746cd9f1455394672889dc9d1739444ed4e899ca22762743ce5113ad397672e89bc9caf395c4d64e859cae26aa72cce59133d393672c899c9c93263c7248e4d13013a0e724897c9d0322043134e7f9102117273ec61d111939ee41a84930b5939e618182f29cef159c48285649ceb220c02380a89ce715a4281854c9ce3353470f4e6f9c52122c36b84809cdb03144424e6b968238b45a14e698d861b1444e4e678f121e2c7104e65910e09cc696827a9cc7153447f854a9c8726d44db8e45892a02144454e53945e38ac5184e4f949a293c725c10b111d391e51e88c3147d3956534852714d5396e52d8e3314b9398650e8a1b13e622fc4fa4d9f9b3e282c50c4d9f9b3e398472889df1cbe274472d89c11cae26cc72a8e471c96393c7298e451c8633f467d89429c87390c4a84e459c8a257a729ce5312d1393e72789769c97392c4c34e479c8e265a72ace55134939864f089f09b3f394472f8e5d140a281c4f989f513c227b44ee89cf137a26d445c89b69c9339244b58e2712d93926724896e9ca3274c71889d49cbf397472d89be9cbb397472f8e511c9a39244c88993131625fc4c0897b12de367c4b64e5f9cb2268272ece57135d396e72d8e591caa268a72dce57136139664cc8e2f1335395e4d38e29135139567238e511329391e7258e471309392e7278e4b12e9393e7298e4f12cd394e7298e5519f633e44a04e559c86253a729ce4512b939467238e4d1305391e7258e4712e5392e7278e4b12c9393e7278e5119f233dc49f4e519c862532727ce4512b539367238e4912e1391e7258e4712c5392e7258e4d19ee33d449e4e4d9c86252a725ce4512b1392672389611c92392c6798cf11271392e72189469c9339144aa4e479c8e392467a8cf31275392672189489c8f255c722c87f12a5390e43d89449c83002447e800a9c7f002447d800a9c7b002447c800a9c77002447b800a9c730024479800a9c6f002446f800a9c6b001445680069c67001445580069c63001445480069c5f001445380069c5b000445280029c57000445180029c53000445080029c4f000444f80029c4b220443e88989c4721fc43d88969c4321f444088949c3f21ec43f88929c3b21dc0054e1b90ea002a70cc8710015385e437800a9c2b213c0054e13909a002a708c84b0015383e406800a9c1b202c0054e0b8ef2002a704c7770015381e32080069c0b18fc0034e038c7a001a700c63b000d37fe31c80069bfb18dc0034dfb8c6a001a6fcc633000d37de31880069beb18bc0034df38c0e000a6f8c605000537be30180029bdb18040014deb8bfe002a6f4c51b000d379e28c80069bcb145c0034de38a2a001a6f0c513000d377e27b80029bbb13d40014ddb89e6000a6ecc4f10005375e27780029bab12ac0034dd38952001a6e8c4a7000d373e25280069b9b128c0034dcb8942001a6e4c49f000d371e24e80069b8b11fc0014dc388fa000a6e0c47b000536fe23c80029b7b11dc0014dbb88ea000a6dcc473000536de23880029b6b11bc0034db388da001a6d8c46b000d36be23480069b5b119c0034dab88ca001a6d4c463000d369e23080069b4b10e40014da3886e000a6d0c4350005367e21980029b3b001c21880049b37001c21780049b33001c21680049b2f001c21580049b2b001c21480049b27001c21380049b23000c21280009b1f000c21180009b1b000c21080009b17000c20f80009b13000c20e80009b0f000c20d80009b0b002420c800a9b07002420b800a9b03002420a800a9aff0024209800a9afb103c0044d7b87da00226bcc3eb001135de1d480089aeb0cac0044d73865200226b8c23f000935be11e80049adb08ec0024d6b847200126b4c2370009359e11a80049acb08cc0024d63846200126b0c21b0001357e10b80089abb08540044d5b823200126acc1170009355e08a80049aab044c0024d53822200126a8c10f0009353e08680049a9b03bc0004d4b81da00026a4c0eb0001351e07480009a8b02840024d43813e00126a0c09d000934fe04d80049a7b02640024d3b812e001269cc095000934de04980049a6b02440024d3380da0012698c06b000934be03480049a5b019c0024d2b80ca0012694c0630009349e03080049a4b017c0024d2380ba0012690c02d0001347e01580009a3b00a40004d1b804e000268cc0250001345e0028023000d34560028021000d344e002801f000d3446002801d000d343e002801b000d34360028019000d342e00080170005342600080150005341e00080130005341600080110005340e000800f00053406000800d0005) (q (ReplayFast.packedGroup 6 0x3d644e2500b9436287427484e51c4940265d78bc3178a2ed45db8ba911d62e7a803c07900dd4016443844d0e9e3cfa801ce251c62388a800c8870e9e221c226864f0cf53ffe223854e9ffb1d643a9889c9ff738147124ff990a61fa43e74ff78faa249c3e74ff5891a16b27f9c77d1fe31f943e94fef9f9e3fa27f6c6490fc61f4a7f5c2ad0d66221a7f4c65f0cca0bca7f3cc7706be31e27efc5611fbe3f966da8e249fc722343d7891f0f613f8637b888a9fbf15746f085609fbb0abc1548e229fb7224440d892d10453f663e789150fad3f5e7e4888c9fab0f0c4484fd391123ac4711804f1e013f463bf87811c413f3e3248fcd8612221a7e5c05504fd3f2641983d311213f1e18f82f49f8b056c0ae8e1e9f87101c17a4fc1870a0e2444d4fbf89be220a7dec8bb03313eee0d980f703353ee62f280ac9f6f3b24711804101653ed60b7813b080e08140eb4fb387aa06dc0cb4fb1820e068a7d7c887070a0a9c13d4fad82ba01ba7d5c1b302b603cc0cd4e198cba198c7104deb9c1637ac70c889c9f530cf419d8e1e9f4f0e1c1c5889a9f4b22241428289116a22127d1c6c10d8e38927d0c88b0c321d1c36a8f9f905e3e6a7cec88b0dfa247c37f4d51911e35446ad83549f371be44454f998f5a223278ac7151e2a1c2a7cbc1b303553e560d181a91aa23e4e0da8e229f231cbc3988e249f1f222c71284851d9e1bfa7c6c7e30ca21f3a7c5c195116e06627c4c05b08b622227c3ce251c6a3b227c2c4eb09da22727c1c48909b13e062c3858511393c263768f089eff193c7104f7d8e561c947124f7b8ca21e243e74f799dbe19f27bbc28311113dd65508ab69ecb2bac0dc8aec9a3303244424d1d9a3a34a468c8f649ee713fc4464f718e02222a7b7cdbb1bb23882795c71512121c4a6e9c8831bf2374c26b4dd1910637446e684d69e433c8433e4ddd9bba3caa7b6c5291ed713fc27c4f69994e38ec6544f1f8bca17c478f8f6791b207627b2c885040a032a78acdc91e293d8e2f282031e3d3d8606588849e4f17947934f5f9c4a184c3804f5d910a22f40624f5b903e246c4124f5385ea23b41784d1d9a3234a468e8f531cd93d6604788849eaf2f645f64f558a4a200c3248f429ea722f44424f51988238e46214f1390061f62785ccc91e153be647783c49e0722241d082829e773cec6694f0b9e7633426dec6530cf53c661e388d70779376e4438e011c0a19e26f7c1db11aa075a6fac8871bea37dc33c4f1b8c3622327a5c5491bc6151a6fccdcf1bf13cc629788650fa937e66fc8e249e9b1d943a782f29a3b00cc01a8031110600dc68d8d1d1c5e389c442808f017a3d344488f311e96100c29288870fd63c6c6f78f271de215246f18ddb1dfd37be29288870fd6179477b85491bc637bc6edc8031bb53d2e44883ff1122221c4418f1b1e9605940eb4f4b910e1fac44185e50a4237fc2a48de31e96220c3b88f3f1e3236f4785888c9e970c7c4444df9910e3c6470186789b7b120c6de8e251e8f18843894def863e22226edc8870c923cfc33e87d31dbe376c6f784831c413d3e1e883c29e632214798831f11113cc67a68891110a02f40198035110e00dc0188d1b1a3a389c7988037006a34740188883110e224401983ff1e36346c3f58e271e9e220c2f284d91bfe12bc785888c9e9f05940eb4f318fd6192429288030fa63c1c44387eb11063c6c79f8def1e6205940eb4f4d8066346c0188037110a023c05e80351a3a389c7a68f4f110e3d1c2038887110638bc3f58df91e96075c46a81da9e9f0c7c4444f4d910a3d347a78035110e101c3f588671e053d3e18f88889e9b22147a68885011e02f468d8f4f006a221c01888831c4e340477c85210fd63c4a7a7c1d711aa076a7a6c31f11113d2e44387710fd63cfc4418e2f0bca14846ff85491bc63c6478b86211c4a120c7894f199b9e3c626fcc771110e133c1908df903ae23540ed4df98e9e14846fc85489e9314842f9856b0ac93d1e3f586491e8b14944018f438fa624dc3e84f418ad615bc44e4df98ade15ac3ab875b0eca1d8c44582f31e3a0adc6fc87110e4e227442e85f9100a21e279fc8870cf6248c33c4f3d8e4e227279dcccd1c7a333a79cc8f105f13cde2d385a51c413ca63738f289e6b216c43c4df98ade15a478e8df91c493cce2d185a11c41370e6e18e209e63220c2f28ef709b2376c2578e209e5f05cc0eb4f1b8e9e3c6a796c5250fb13cae6eb85469e531b947104f278be23c960b281d89e471574488855e9e431ab4357889c9e3f17c47714dff8a8e24442a24dd3910e374c76f8e251bfe19e278ec83f1086227278dc75b0eca222c15982f29e3337fc7124f178e2624c43864f159c0e3892789c8030c92219473387d89e23220c2f28ef29e1f186441787ac9e1b24347854ed19da2222a785c88709fe3884322860f0cf53c263758e209e0f101c2058f058fd63c0e29288030c921f42780c8891e02238c1414f01850e222277fc31f11113bf6285888c9df7082c0ef4ef98dce12bc2d384809def17942978ef09deb183433d4ef391061d3c25b84d89de311343f585469ddf091c1218e1e9bf31c2c6fc87109ddb38ac2cb84fd09f13bae084834e9dd322442cb8ee7906a2072772c1eb02ca0772771c15903bd3b86441808103d602b276fc6b10d56389276ec4dd1105) (ReplayFast.packedGroup 6 0x404c6724e5f9cbe33b2757ceaf202a404c67150159cbe33aa7b4cf69194a405464d4f699ed232ba80fd01f1946405464c501f9ed232b2741ce831942405464b4e839ed232aa726ce4d202e30fa726cf5118953a16742901718793a167a88c489c87390c80b8c389c873d446224e919d22390c8088b6a9c87406c5bc4e91a0322e1a74cce991d2240445b44e91a0362dda74cd01917093a6e74d8e9920222d9a74cd01b16e93a6e80c8b829d473a8c74d901116c93a6e80d8b729d4740645c04e6b9cd63a8c82a8b309d47407459f4ead9d5a3a8c82a8b2e9d47407459e4eab9d563a8c82a8b2c9d47407459d4ea99d523a8c82a8b2a9d47407459c4ea19d423a8c7498a451d353a8672a8a70a01b40347508e991d22290a806ce5514dd3a1e743900d1c863a147268e83203d44d62278e57110544ce3c385010b2e42ea898cc2b061630a2705c885064e1dc44444ecd906220a47e4882b105e064c44e888b010a02044418ecd1c16136277fc6530cb2192477f82f09f5b38a40468faca25f38ac098810301e141961829064a25b0c14445882f20c944ae7148485090138fe71f885310e544a6714807500dd449e7fb87d5074e22227ffc56d1ffd4496714808d00dd448e3f2850b0a993ef60d980f71f7a3eea890c16f040a101c09d81e09ed738ac7b54f9781fa3e5a88fce390e5a1dea79ace2b025e04140784e419c823cd27c1c883095e3e0a88ec88f108e3baa88dc1eb1dc53b6e76d88909cdf12e42c98e6ea233220c26d89071d99445e0ec88cb03b944561838e3f07120fcc2064d1991220f1447883c09ebb3d7468c51139c62028a888c3c51121443e1de8890a21b0d3c447510b85a2222a716ce2d0c11442671e8850a20f38d432151058d462222881ce3f081944060568882a1ff136444150fd89ae220a87dc4db110543e671884aca1ef1bfc44550f58df6222a879ce2d043943c637e888aa1df38e43bd50ed8d06221a875c681110d43a63548888a1cf1a9444450e59c5603c2871c2cf11154386169888aa1bf0b5c44550dd9c720cb286dc2d511154366719851ca1af38a403750d58162220a869c0a9110543460558882a19f02bc44150cd84e6221a865ce27005d43261388886a18f38d412050c586a2223a861c359111d43061ab888ea17f0d5444750bd9c66046a71dce3b075542ee71584f89c6f38dc10c50b98502222285bc27b110d42d613c8886a16709d444350b18f5e2232857c7b1111942b633c8886a1571ecc44650a98cf6221a853ce3f10e5429633f8886a1470a2444450a184fe222284fc81f112142764118890a137206c44850998f56223284bc825112142564108890a1272074448509181862212847c0c1110942361df8890a11738a424050899c821042843c35b06c2226a842c5250fd6152a811c88d0fe63f247cc4e57808e11444434e939d26395c5128e61144e282c50789f913c2408a72bce57210a421c72b89e1204627ec4f18e87201a390c7428e4d203e3a0c4bc88b112f5421e72b89f513f22784811508593e627e44f09022a1070564840c20503c13df66028f7d180d41fe12a825d1c3d41f6187874705e941ee54d857115393c3e787888ca0f339041fd8410a0ef031c44250759c4e192c22c843aa0e71f5449287cca03f407c4c64e5d9cba330a838ce5d1981395e72b8a149c87390c4dc500da01a271a81ec24b049e091481e87cca0df222c30c875d0df141b633e8886a0d7058c8035069993a327c1d3888ea0cf0e8c1cb889aa0cb222c184830f110e418e30c8700a0c32ed414a8bb6a00f38a415a9006a0bf2bac2df8aeca0bb301438f8c06a0b7221c1398d6704e9416675b830505f1415e71a8e22a0ab2c9c1048b24a0a72be457d8aeb15da2b7c46e8ad6a0a32ed43598bb6a09f09dc443504d8152220a825c10906ad39d6443827b115e09da75fcebf1ce9412676983c8a08f1f947fb504588060782821c2f711ca0bc2820c889048a0c7c7e9503f900638643e6503d9006222281dc71b0e2e227281cc6cd0da23b6676c8890a06f220c05888af015940d60d881aaa0670e840918382a063195c222867aa05f14ac2988e20a05b07bc0ec502b82fa05ec70f4f199e322242814c12b03b1409e4438dab1b6619e2812c2dd0e3e222a724c2851111367e2a085431c413a361a9888e9d17389c21d4e518a7a14d47104e53910e19243f186829c9f1b5c3698e209cb71f8c3c18fd89c8f2ed41528bb6a04340847238e5b1c9e3a545258e531ca2278474589e91d1a39844fe4e519d1a39847288a01142e367c5164e479caa29d2810ca87150a40847238a76a0433a545238e9d1d4a396672a8a729d2b3a5472c8e57142e40847288a029cb328a472b8a0b1425395e81089ff13c2408e74489e4a0433a2474589ea9d133a2481090231cae396480f8e48a047390c4dd5021a01a272280fc88513123e244c5501d966638dc59a501b96da38d45b7501996f640645bd824f16f94066443901916f6096c5be5019911219345be5017910a30d41918c36a02b223464987f7192939764468cbf1f9232f2809ccdf1c7e338272fcce71c8233a2728ce8b13de39448068e5f13993a2e74590131c863972809d00d1395390e4da8e431106020c4db5011a0222d845af822f111d40464448b5f0c4a2d82807c8911e663c2440d500d9386))) (q (q (ReplayFast.packedGroup 6 0x3972912c0892449487e101921e9c83210c7204dc98ad2389290ec70b243a1c546e48e249d2b3a54730900ca4d3395c22690d2a4cf09341249240a4cb397c72b8e86a4c72efc930cb931751497e54d8583153939ee2f68e7aa4bb31dc3dc8c789a53440469490d2a4b72a6c0a78a9ca427484c2a450e791121ac48735259911e3a3447190c0a4af31746365255902620443e7520fa41e152a929cea51d2549465618aca9b9b1ac490052478f12491a7c8cc051f22301a6eacdd51b9a43c2720c7ff1c81493e3f587cea49b3dc46e78f9aa49722343be92498c321f8c8f852478c1a38b2922c25904a6387a921c16f02e2387a920c16102c6387a7aac7eb1ea948fe5a78f1b16a148f61f4888ea47730a48cf8c2aa4731c546e4870aa46f18643da5235911a1df43f185071e1d48ce84a8937213d48c648190eaa45f122c710522d943a286c07080e71c4548ae85d8e20a4533f447f6522797fa30426dacdb51b52159a912c07121ad3f7e6cb8d931b523f7a911c31f110948865a791d716a1487e09a81d6a43b222431087151c0643a290bd2171d9e1c4290dc2051e5d48664448edf1c4a18848745217921212648fb5215860a0bca6d6c5471b5a1532909c7df0fd22272908d02f0f9d439e8738888a10b4214907c90b0a914836630920b98de31fa812d0251c4548268a590171e7645347528f0b1d25481e2de8e24a40b0814442520385ee23a41794ebd95962b7a873d0e712423af2900c8870896480275ec88908ae200c75e52018fd647fe836891d2149439e44484571006439a8fec48b211547ee70387129ca7221c76f8e250c2a394a8fcc4910e0547de7678e250c421c528fac487211547ce18282f6a3e33e646f290aaa3df075c46481dca3db112c8368db50a9147ae710843f1d1547a644387e30c32479e8548daf21d93d7e4458ed11d9e12447af51e5912205948f1c3d121194786445861910763e6a8efc887089a1fcc85451dd8bca473a8edc6bb0d7222728ecc88b107641ba8ebce7d044a222a8eac887071a011486651d3834e23140d44e0f82e6468a706ce0d1c1e1f428e8c5e1239f14842ee51cd9c2222728e5c4431d15472629b85331c41471e0938e1ea38b1ff42b78560a387080c0f051c18a5a14a471051bf8f1a224419c888ea37b03d48ddc10521c946e63fb8e64a36f14a47b551b5911618648c851b3911a42ac85786150a0e3892700d0af1c023e628d8c5e10a5e17728d7c1eb02b20782897ce1f1f8a44ba8d6c8312125391672288829f930f447e49092a35714bc3f287d8a35305e40bb8e1ea34f0cdc19a8e1ea34b052c0a68e22a347080c0f7811f03c13f267e4888ca08f14bc82351a1912220bc3be9092a33f0c543ae888aa33b097c1308e1ea32724044418e5723261d1c86980811115466e3c287871c4146663c291978c4638b28cac16b01ea064a8c9d1930e960c4c44551938ea2221a8c8c88b0e8e3e6a8c7cc5b18d5390e6288c2d1c8546366048c1aa3172f845fd518997c22fd28c3cbbb17a146165c78ba4a0372e3c5d5501da03a406a72acaf1160944e65788b0aa28344dc56d4ea7958e2b6a751cac715c13a3e7478ab69d3f3a7c5494ea994f62a4a808ce9f1519451653d8a8ca293451c8a48c0aa28f450c8a38bf6a287450c8a28be2a28741548a18bd2a0ab406482a8bbca03340648088ba6a03340647548ea31d4e2d5a80cd01917213aa689f8ea922822c7289fd13d227e2c1a89ed13b227a2bca89dd13722762b7289bd13722722b2289bce8f226e2ae2747ce971d1e2a8a74bce9f1d2e2a3a74fce9f1caa29f28c1cd031a02389c02a8eef005d460670587729cbb38a403b817100dd400e15786b50d7a0aa48014f6d9c561e1c2d28f6ca02717f422f5015901218aa744c86d0c513a5674a8e88a01b3a54507900d202a288a74fce951d3e404c5084f699ed239728a7cf69229d452e8a5914ea2ff31cc642517d98ea320a8bdcc73190545e662b8c66a2ef315c6325175984a39328b9cc03182d45c66008c16a2df300c60a516d980230528b5cbd917dd45a65d88bc6a2cf2ecc5e3516597662f228b1ce91173539ae5888e6aa2c32c4c735515f95d22bf28aecae715f9456e5748afea2b32afc569515795822b52810d021155d45568108aac9d13283c74f4e959d2a3a244f34e9593c627ea757ccd71d5d3a4e66a8eae9d3b335c66d4ea599aa336a8a9d153152d39668a98a94a043454c8108a989d433a8453f5153a2a639647528e9d1d263a5452451539d422a0a8a8cea115013abe66c8eae9e77332c79d4e5d997639728a7ccb91cb941c665b9070a29b32d48384f6999223da28a5cc8f1ed1407e646901ea02f322c80f4e8399123a0a726cc331c993a166188e849ea330bc7a8901718753d467a88c46a2932fcc8a3cbdf228b2f3c8a1cbb920ab2e8c808d01917193a465ae8e909d332d6c74c4e9b96b23a6a80dcb551d454066753901920362d4c8088b62a037406c5b85019a0322dfa735cb231cd53ab65908eac9d572c7c755501d96363aa2753d1411d4e407458c90551651407680e8b36a2832c0c89fcaef227b2b6489dcac522732ad489bca9f1d1f2a2c74bce5514f13a7e510900c9cab405472a8e9f1d2e290450f8e8e9cab39545365015941a404e4f189f69d0f25ec7434e5f92f23a1a757ceaf1cbe) (ReplayFast.packedGroup 6 0x1b3444853ab88824c329d4c501217548ce9198890a74f1d5487753a58ada158a9d1c2051d814e860b281eb032d4e7e2c79334a6d322349b4930d0a623f429ced36911194e6e21e8e8aa7330c7c17d53978c32477a9cacfd11fb144c68989176a7273e4c995539197162e4a9bcd3791fd6226a9c0d38120ba222a7b0c88520ee22d47b04d359a6a34e40cb538f910601ec81b538d981a4e2e9818c1d1ea14e2668a8d0d1f26022c8e94d4181ae221269fcd3f1a8a065a69dcd3b1a82065a9c3cd151a1a08147ca4dc98ada37229c2c59d0b3638829c1cde91c494e0660282e1180d4dfe50e8a1b01ae22129bec839214d3fae5da8feb176d4dee7e886111c594de65db8bb5053e0aac9bbc88920a2221a9bacbb511d62eda7f5cfeb054622228c6d18d247d3dfe32a8f7ea6e71d243a153718606222a9b7c0d509ca220a9b6c1250252387a9b5ce510f994da628487e51f314d9e12d824f111219344435365889a17c42a353639ada388a69ec1931a7a0662953cadf15e94af622692bca41b405c980920ca01340249535361837e388a7c9c1b31f25430615983d1079135968868d6521814d7e44685051f314d762b4850f0ac94d6e3fd880120754d6644883e302be34629abc6dd0dc238829aac13d1a02094401d934ea6a7034406990871d914d460ac8fb2a69f432c70f534d88b24d2e291934988823a2a9a3c365113541d62919074a5cb2bac9728aeca6174c2c447504f910e413c47090b2a68b4c046304fa181023e829a1d289111e4d060839258a67f123c712533d86ce223a99dc4bb097238828c8c0811c8a46428ddc13123754ce677e9098a66f167c99ac845104d3c6e24486111c41475e8eb8f1b110d4cce02c8f02a663013c7ae4e4581063912997d2891c5e388a996c04125594cae0d588bd034d4ca602c8884a64f03d40f98192a64b220c0208311219d4c8e3f587d8a643034471b4f11910611347884dc381e603e48724df39cda34dc8474da39b4637cc6e1531f973e22245df8bc120a22e2c8c2531d860a0adc9014e03a1da479c7018e24a637224491e86df21294c6654d8a9d02aa055c71153178326355c0cb5315910e088c85b53139c963a32988c0d101a6226a987c0f301f64392986c5090fca151a985c625045e2222984ceb72429390e20191a0a2eb221c86488e7216948261e8910aa02338cc7124e7d911620d473e527f911649fc87a52659cbe2a24441926513ea404483d8f74a0d341a49045131a26245d291fd23f2262390a741d0691d053d468988f50a2a3397c8a8501da442407274dd2211d3544f672f8e87227a2c2a74cd2211d31458e91091629cb3397c72c4ea19cbe3a8274fce871cbe3a7a8a9ce5f22a5450e74392211cbe450c5fa50199cbe48847439018a283397c7439140a277397c743913aa28f3a1c9108e5f228d41567438e5f244241545e853079d0e397c808513f9cbe3a1c89f53059d0e397c89e8b049d1f397c7438e8e9d2f397c7438e969d2b397c7438e94a26f397c743913715c145668aa9158a2af45548ab514ba0d2452a7b4d0691ed1453e834914ea03f41a480f5017a0d2405a8bcd23f22f145de91f91769d0b44c47424e4da262309c7265303a47e314a980d23f18a94bfe25784b31c414bf63b190a6a5f70f9c1cc832104220fe484452f9895e12cc73352f7820e439297ac20522354bce09781331c3d4bc644792ef821206aa976c13b027a387a975c53f207d4ba67b28af8a5cf1f6c3f0889ca5b33ffc223856d25b14b962e285c31c494b8e1c08c86a5c34ad486e889aa5bf43d448e90f0a5bb35a471152db8a9e4b664868548a0072ed48018bb6a5af220c184803b21a54b5644181eb206d4b4e4438293008242d2968d127111d4b3e2058865222d4b36124824d1c3d4b2e448859f108a426a964c4990e1d4b1e0f59116a05b04948164eb3880e3aca962cefd0a12066a810d19b20423882961cc6918d94b0630b8e24a57f110495ec5ed0a8d4aee63b928918f14ae610281dca56f3a1c72f8e9720f63dd295ac28f0522226a959c76b0e854ac6758822b21454abe04080831f354ab644190d1116e433a955c07b036a066a954c59502ea080c0ef52a7974222245e18bc5254b41845d48b8917254a8e5df8bc120c22e248c252959e7645347859294a5431fac908529f83d6100c88b529d8c921f4a94dc369111d4a663f187d6a043223441792938c223e6291dce0b0ed63d4a8aace5f22aa48ec544925b2526408291dce592041496e92d8a76a47f31348df8c4e9cbf28f477e8a3ea0d341a44448803193d3a1e74391351cbd4886910923f110d44c66158c29252e44c491d8886a52f49bc441529599ba3aba949cea122a54a4609491faa51f04ac1cd8382a51b3b7c7d18f00a517012c68e90caa5131ee43db8e24a50f04d409b87cea50b287406a8a1aa10b15b42929084a3f701548fd528390c61df441351fb8072432a6fdcdfb23f546ce44688871c4a46cc30a8e0521d94a064488845246539f64458e7d09263e6a93fc9071ee149f61ce8382a4f704d493cc20b1bdd49de3fa888ca4eb1fcc2848dfea4e71f9c71f506da0da37f48545271845a43ca937d26f0eca0c4c443526f8ec2222a936c03d219536be6d98daf21f949ae2b4850f0acd40362b4850f1ced48c691890ec9cc30a6c7114e5d811a)) (q (ReplayFast.packedGroup 6 0x2e82a7ac88f198a0fa466354f3979653cc5e586d1179953ce44582b71799455ea778abd22ad414e5729052a6674ccc4445223a4463d4a6d9c887204e36cc49290eaa9e3072c0e38e22a1e3222c364874921e153be558816715654ba656b8ae325d137166e28dbb21e953b618482f2a9d7467c4434d2f9a5e388aa4acc6d181a5252a58c9e1296153a618494caa9cf010c149904ea9cb102c2019096a41b304490654e3a68a31baa70c65b0cc238828e3c12d238d537e7de94d6a9bb1494a5454db9caa4072a6cc4b50cc24d32a6bcf931c4601fc0cd52a795863d9456592a6a9ab08148f754d3840a04ac0f7840103c153460f992aaa99f101c90f54cd863e0bd2a65c31f05f153264f0888514164a1474b4e2d8e1e24bc38653579c424d5c71654c7857a0bc29b8c6e90dbe1b349b882f8a98b3e4c0d654c393c252c2a60cacd15be51d2a5fd303175952f6445875b09263f82906d3c7241952ee2ec8b00a973194432b8e20a96f22343f190aaa96b16442c98e20a9673ac40e192b4a963282c74a54af91160bd4178875d0dd23dc2a56c88b0e8e3dc2a55ce45010243d2a54c7d512521f4a78dc88b24fe3c6c7ce54a788064ff279ad1a71e69529677e8f98a94704c409c8ed2a9430c6418082f4a93f04b40938ed2a93b22441979358a93707a40b29028a7ff0bfc9ff51cb896a472a7eecbb51fba2edaa4cceab15ea2c22808cbb520222edaa4bc16508060762a4ad38b18b93b8e0f48ee2a9270814a48c15903bd523e4458493291d3d468a98f511cbe48847439149183d3aae8a98eaaa03b454c80e4eada2a63ab28b0d15322c139ae8a98e6aa033454c80c5055a2a64152a47c88b106a3e6aa46cfd7212d522e4018e510fb15226188888a9fd3192444382b306063fa2a43c20303ad521602990caa6d7200c9b553358dbe4cd2a41c1e923855206441875b089a43fa84fc891106a1b3484f5009975e4022773c8910daa3b9aa3fc7812751494657c905320be4942a3ec781208d373e6e786f30de2380aa3dcfd71062064a99ed33d2536388a9d2c457274951e631087191e5551de5da86bd176d51d67b28af4a65f4a6c99753839b5a4e0c2a65103879e440aa39c6f50de6426293bc38f24ee221aa38cbb5176e391c730546f8bbe179c44e546d88ae15b42b05465a8ca222aa35c56b0ade3b5a997d33d265d4e3e69d938ea8d301ec05954679aa6430aa32d33f1da1501644587192809518e6c48d8d0a3e13fc288943ca8c31e1c7b5538781164e1aa2fc1b70362226aa2ec08b1ec1516e7b790fea257125c895545983660404995545787364b42a2ac889214622d472454538fba1fec3ec54518b2e1664710544f976a3e8c5db544d91120e9402c90a0a89708242fb8ee4a893220c066938ea88f06d403d93a0a88b2244374909aa8871f94446511f89c6447a8a9cb1726f62c528bcd17922a651045485153a2a62aa2a20ca9b153a234454453e9a7d2223aa1fc4b3239550f68cd922aa8770acc90a543983d204ac84154379fae20bc8704d5f8326357c0ca543582b60ccc97b5433810207cca18c19311a606428c9c887214a464c876542f9f9250b63be888ca85708a487954298bc24c32775c88f07c63baa8fdc12d23f5509e4448059063e4282a12c4892115508e385892b0e19508670582f0a83f388c7c9807f283b34ec69f8d352225506e3eb89130f995066203813503c1505e0f78f66a82b08144424f679ece076aa09d0f125be50461858886a81f0c7c9228f52a81b39442ae51c382b2470aa05c8031e593cf63908f3ca81315a4282854c9f133e2444254078102064aa02c61724fd500e96c9216a80338649a653ff860e226a9fec1eb03b14ebe87d93aea7f706649fcc8bb0335437e57581c715d9436e44590db1176437a9fbc6670cd23cca8adc82f260148463f29210a2bf457c8ad8aeb15da2b8c46e8ad6a7eb22344188f98a7e71d1c36a87429b9719a43e750fba1f6372c87f53f183d64fbe0b281e0a39b05cc95c4e1d9c3a473274dcfd7105e4d62980c8912126246484b4e4d9c9a4c028bbce4d22ed3aae7558e9a9cb339645545179a2a62aaa980d30122f14fb69808c629d233d446048c1e9d333a649108e9117394fae74c8b98a6073a645cb4f519ea24c0a742cc231d094fa61d3880711114dee0fc85f111054efe7e893be9b1f363c9bd53e783d649040ee5021a04222329f2c40703d604d48e14e438816390a98dc3e326354bc6422923d25e1491e32892469c1f100c70751998dca46628dec11d237940c68188886a097223c1f1904a9dc3220c1828ee0a79309549e450118d6a3f7435e9010a0eb111483a534798ee31e47f39346a3770ccc8dd52dfa5be222a720c76f1c8147fe8ff88869d53454475453e38b32165c9f0c6690cce38829efc6190fc642a29eec88d105e38029edc84521294f6619883331c3d4f5e2ca9092a7ab480c44453d3905e22429e8c61910761c0a9e7c4b7279b17dc2cf91dca797186444353c9866249c29e3cc211d094f161f490969dd322443c58ee8a787015c86553c183da078c44d53bf9c423944288858b2751433e441803b219d4ef644889290cd2399c84d53b7a76e22429ddc8870fd6113485453b98efa20bc84b53b78d9a20d49dac58f25014ece36688450e214ec6226913521994ebe8368e24a75b) (ReplayFast.packedGroup 6 0x1f641b983772566224479392d91ca6223ca96839b097e37fc44484ff1c31555e1bb8373110a4acc90d8890a647059c10281d6a5674acc36693230b3e555c4465323a7d24acc432888f07362224292915725f24c8c1b98375096e22144439553095e0e641ca837710ca4fa42eb8159210607b49e0945f07ba4cac725888d2356518470c52b386ee0dcca0a8deea2af455c1bb8373110a08146f75157a2ae4acc3a4926f06ea0dcc9e686e905e54f36447915710ca550c9e685e525661d6c1b5837524de42dc6bb8749110e4ec43af87552ab622140ac839d073622241cc852f06ea0ddc1b993e91f86554c8418e0b03da4f04a2f8e3d07ba4e8c9958f591c964e947a48ecf2426210c388555d8116388a909cf412425357e10281d6aabf2ed48ed8bb6a6471924991545b891240ba959c15906ee0dcc959937b0bca0762959c88f2a864acc1cd839507322224aad945b111935ce2d090bb8a2242eaa2dd1572a861494366836b06ea0ddc1b987e525b21df4417952d056623b416282c727624c342a385491dfa13fc2b5856f03260654a00945b105e1f9471f8f1d1c7206dc9e0545ba466425c43287cb27fa54d4a2d555b9ca62232953c44d0fd63d2a729c5250fca5022959d2b306ee0dcc9bd85e503b14ace447954322ae0dd41b9839b111a1b3444492b30a4a1f94a0492d9105e3b3ca9682f320ca0c0c4438e53091e5202959c8630cbe4aca8abc3771122455c1b98f26a803361ca005157912205948ab888e9e3f18647f052c98e3a4b228abc37306e240e4aa1852506e60dac1b8888d25b21f94a048ecf22ae0e6c4448399072a3c7c8f1889106ea4a9c937875b276242dc2a384ff2ab60dd41bb83731fae0f3493f86111ae65514aaf555ba2220f94aad9216aa8b1674aa24d7383b23f0c6b993c0a54f149444887e528124b647678f9d1c8a124c2478e251ca651e4a028e0b0ed21dbc7eb8837107244441ec92a71abe5572953cf41224555769ff82f4a2af0dcc1b891572072223a8abc37306e2478c448954306d60dd4292888f07c6455c762888d280a1f94986940925b2519493793b0a2af2b5caa18a771d4245e48ab8f6522ba54a45618acf15c62be48b0955d15122a4483d8aa52a4e4a9c5878ead1d32149482e8bf106e60dc478f91e317b63064659836b06ea0ddc1cd949d173e223462c8fd70fca502496c94051d9e402ca32927f24de1d6c9d890cd110e2e2c6ff93031dfa1e8c5d6923f18f2459401d8f5713e645b48988a0b18d244e489f9008aabf38649a68e20a01345ec755901d201155761b8836b06ea0ddc1b9927d111d556e70595389e3f3c7c44655598ada111c2a44f1f86e60ddc78f9543112205cc1b983710d9214943f2940925b21d2444783e322223f5c1e8952ca4a72a249294edd9b563b72aabc82f0efa21944228826aaab059c2cf81e903b1554e18d82ff05e955467678712a4c72e84444888717164184931554f9c563864aa6c4b325fe3b0ca9a554ba4de1d2417955498a6a1444a3f5547a056443aaa2c49b2849550e1b99439110955061059044a4a74c1c929553f9d9e123c7ce5521896e5482a9ec6c9242d54ee2cd859d1c324e147e89534aa7349bc3a482f4aa6f07ec0f051978c221dfc8cb55358c22465a94ad01f2529478624991e0aa671d6c30c90a8a4a741ec7ba52a3974222245ca8ba9254554563649514a0132e7c5ca9009175237f498f8be924a554c69268edeaa5f18647cd552da80a5192834c6111f3545262bb857d1c49397e07a94349d0f18448cc5221a47a0f8c84b54f195d653c4576539b88aa367c9cd8e20a4a72ff4a958c1117ca494a872c0f521c9369e6d38db10ac148fe4488edb25ee3b4a8f1c8910566478aa91c7c90f96424a68ecd1d2a4550863b594209ea31ad4712525397f24f1c6069345271631bc62e8c7f18da453c63d8f3b203e494c8a6d14d1e1553be0f281dea9e753cca7789e11ea1454ea7989e129de454c91f92211d0e397c8a48c1aa4cb2784a779264a56f53bc4f092b6a9eb53d48345187a9e6461a89ec9e129de44f28b5d4f322d53d5ea798f569d3f278474f5143a9e62784a779153228545064f094ef228144ee4f094ef2275451ea7994ef13c2454c8a3530793c24c1a89fc9e129de44fa982c9e129de4c12747c9e129de3a3a74bc9e11d2d3a564f08e949eeb53bc7ba5137a9de278489b5159a9de45628aad4ef22aa2afc56a4f3ba9ea3cea785d4f51e1554aea798bd4aa5353bc55e5527a9de2aea6fed4f317ad3c4e29c87e310ca1df43248f12a3c31d6c8f055158cbe54526d7cdaf1d9e38946fe90f6aa4b3b3c79555238092432a779cef305e15486442831f05e1547e18f82f0aa3b1c24a1252078b76481aa8dce1f2a3300f48c1509181164242a8bc03d290954563a4886b096e4aca82ac86b096e17728eac8870612475280cd4ef29e6278480c918729ee415294ad4f5229e4a5289cd4ef13c22b0c89d8f652271544e99e8e312511377e6ec8ddf1f315446a86947aaa1f1f9429787ceaa1b20bc040888aa18b4cf4862550b91221b548d055098a024fd2a83d1391d55541677e91baa7af224441893d6aa07469c1e455018fca52a2a7fc7e30efa1f3aa7ed095126a51129b1cd5b1c45350e6a18d3126c553ee2258e24a9f33fdc44454ad8c3252b2a7bcb9f26ea)))) (q (q (q (ReplayFast.packedGroup 6 0x49347018f70accb1c7424292deacc73034742566184065242b2fd3eb175948ae6078e84ab9f573ca27512582f244928fcc71d23f147268e4922a9d070f3c741565d9c4e3b4ab2dd439141157b624795ec9f0b28747c28a1a9f7f123c38e87029cbf049c72f5635974222245ca963517522e248309596a04f220c22490271f7d4756443824b23a93a4e2c492070b5942367eb882f21193a967528e92acb312247cd56578ae615d444e50d792424b22ac8d59121ad59567c482951e01594e248849921f159468f188f51e9d593e47a908cac9b09149cc55358efe54d2b25ce95228959265d69647978654a2b22c2b32c870c0c179564185720aecae4563f9da63b62838c08d21ad3d3e1598f4e9ed3317c6368c81202e3da475290711d25588632e8e190d365882b1ec0450612434ab1dc3d10102065a741c3cd26213d261ec8f48abcf0494af35541823e5502838d0711d0631f462c918eac732e24b1a55b395862b2c75195b2ac6f2ffc6085635a036565ca95905117424612b19c3e302be4d640c4932aac632b0c89d8f6529b53b2e0bc8ecaac5f0f641e68d18ac5b041c99554b3a966070495a562b9a2a3e560458f949d97083c76556299d9e3e72b13ce451f3958966cc8d9328c955162579544ac473ac478056218a225032b0fcc77265e31e2941c8452505587643193f72669586e81d8f1aa2d70ae49384e999c4a3b3c87c539b8966361c9cd4f398e923ce279ac17b1a0e3cd2a53c165294d518e6c885a128c54d566828d0326a945868b08e989cd739ac74c5163a2c2458a74ece6b22c53cee79d8e9c9d4b3cec7524dfd9bfa45aa80ecdfd17d554a66fe8be89cb33964a945179a2f254a2756cb0f1d59549e55395269b5f36bc44554af9ea652ba84fd09f11213ee69bd8fb8aa5f54bc44555998c925662991c595264555a6ab4888aaa6b1b2ca9a54019b125002a73d4e7110d488e25b9222a9a705cca6954fda9fa2242994c76b1112382c9948f76a873101ca1c4d8f9b16363a9f2c15927c936ce8df878ea2070e4c88155498b1655228f0d1e11115472e32a91ca9b5736ac6d9511f8eaa447a923c6d9248d39fe7c48e7e9d034c2c74055198252546272ace55203948365fe920cac3305ccaf05617910a4c4483b5331910a033c998561580ea4492b09cefd2bed503e1598305240557feaff940eac2330445f88bfcac1f02348475517849a545ab06c0791f59582e0bb817925994e9e3b493a6a3fb126c8fe54f5810e53d29bec75f26f9582608f9482a60b4c1480e5091848a0c24a7488f12999545e09095169a8322146a09090ac0f057c0c081aaac0b17dc2c485dc9a73068c69c81aa9e730c2c79c9538ac072bd4a8356018566576aaeed5dd298157fe0469006abfb2fc45fc55fb856639e2755c755113944f689e8eaaabf305cc1029044abef22343f186191f3143ae8758925215952460f49490abeb12c425a8e20abe70c1475b9202abe30564a6a55efa6ce4c22af6c71d21ed57ae7ba8ea2abd309147e355e782523b4aaf2c20502e647ba72ad1411eca395284fd451213d578e20195e2aae31e74ab855e382e65352a95cbc12a5557869b69080abbf12e49f055ddab9a2bd2aedc30305f15766966926cabaf1df478755d5943a036450d52998efa4a62ae9c6690cce4efaae8d4251c41573e7199470ab9b417c56b55bbab764072ae5cefd1f3157269b681d8ab8f083c84755c590d6570e32f959eab834fb463755bf83ca0782adecbb50d722edaaddcf0b1ca94c7e5c5888711122e848308e3c9ea32ed45db94771ea13b7676e90fea6eb54ac9ba931eab732ea4acb55b7840a3b8aadac1fd24820782ad9cf6515e956c643293e90efa14e4839529184b24a42ad7c2031dc556b60ff9034ab572c3475655a9a34e3c62ad3cc77267a31e2881c3f1060e440aad2d1a726b1568e4438045279956865529526ab3f1f4449987cca85b510ca1687d4ab3b0a3498a559b840a077a872d24121c9456e448877d22b556669b393ccab2f2efca95558d95ea5632acad1451ee9564e0b4816d1c3d56460ce819aab1f2f945fc558d97522c247558b92ab171f4c48b87d6ab1338a4a5c558791a60692ac2c1951182065aac1cf7515993c2e7ba8ea6a0e341c47855187a30a40448c35581972a2ea2abfcbf92afb2efca958be4aaf72ed414d8bb6a5474a8ca95552f905e54ba8a4c619296d4c6654d8a9d263238c48a4557997f24e32abbc82f104d55d65848eaaaae73dd45668adea9eb01cc86b4ee79122514477350b7a16e221a881c1f52205498e931952aa16f42dc45990b4a27f44fc80e520ba2f64d1490594f4aae31e7c7b8554183d20594aa0549783d2525aab7d1bf2adb3fb4446556b8bee4032ab4c619105e4932ab3cc772a2631e2ab2c5690a0a152aab1c8650efa46aaab0c03b2305402601d90caa27307dc18b9102a47f07ac8414dcf8e8e194c3a151d986121f8c41d91d920ca122ca5c8dcea93b223430c87e310763e62909d06117113d261e691109c7b46148c3555b8b1616347104d778e3a4b7a9e6c88706124332aa1c6530fb1555e17a8f53282535760eb8d5d03b1455e4878560a5674acc448837106e6455c15e8f1907c6223a8abc37322ae4acc448955706e205942ed91e3111a550c74d888eaa87550c29793e922ae12cc2578fd10fca) (ReplayFast.packedGroup 6 0x44dea6191511522568456691372bba56cab71c44d0fe61542b70c30527315b7e3f287ceadbb1d6c7df56db8eba0c14b33522f8a0248baae6d13b2b994c1656b9304ab8f221404695c6adb322145059285260d5b5e441875b1f055b5624b908a9f5346fcafb5297861e4a5a6e1c8911e12218c8494df39c3e3f1408381aaa653167c84d533387ea0ff444d56a98566511295cc1eb02b24ae2b62c65b267556cea619151152256848a28f752b662b0c89d8f652a0d553e1c6928ea90b34346878d1120815416976923e9b1f52e46c78e20aa77112c96d560fa38e0e341c1528d84ae4a327cbc8870fe64f2a6a9c891105e354ab40c44d0a91354e8cd90929cc30a947304d599ab2354c0a45079863a0f8483c4d639eee358c8504f21910e19247904fa39da65a52946c88d251a3e8cb40511d9122424c84b816725e15a06442831f00b22244417968107421b349ed888f0212083c88e91bf0662424c910816727123e5cb078eb104560a2a88ec891105e1b34b40877d110a4f6c107888f021222441d09093212e48840b3911d1aca3e5c116960ea22b0f5c88a55219e6e424ab4dc3dd03553c0e116911c9dd73d5c8b6537d8fe24df27d1cfa3110a083c0af83a1111e0cbc08483e31dd635947cb822d2c1d3e8e7d18883251a223478183ff2a2a5a6c197888ead37059444285f7063e5a6c3f2852f2a421794b4085dd2086531ca9d9505111d3c0e1ff8f03065e223aa90c3a1096e2214a90831f29460aec15c82f5290a0cbc4475485910a12cc25783831fa209b4a42954f1c3d3c0e9468fa311063c0cb6285f72d515b1694683a12d8a4ccc44256a98d9255141d085e52d521d24b40852f02ca177409a859b2d462214705932900b2082c1318269230637cc9cc8eb11b863b4a999c31f1f8e098c9994f03874212dc4428059063e548478182f529460aec13182651f520e0a89cc3ef22715a861848ed327313e8e9f88884ad630a3414996b0ad7b084c8444ef384560a34145528d910e4f9444185e5111a18644428059251a221c441875b111a1fcc30c844d1e7e42b477985e51f060c7c1ff93330a5e5af47d185050aa237a4b508fe2a51b224418f888f0a424a32b5ec88321f6488caf64ef391061d6c2f2844d1f0622343f986190da21b2c8e0831f07fe4ccc77986c10d8e123c37796bd1c4958a67c9829d28bd5b3e8d28148a37747ec70f56bb8bce5aeab57d1c12d5d391e2f085090a9952ce24885acad635ac4a59557b89223a4a8f6d1ed110d58d6acb96352af6391ca7894daa32f1b2441b871b2959553692e953f25754e5eb12955928123892819c56d0a955a06b40886511214d7e41a8f5e9c07221c30c882f2796380c222919b26bd3ea68c18fa8ad0321acb404f818e363e02b40d681065e223ab40d68120664fc44425033911e40cc44182572d261f1c3e583a129460e0c442831f00b20bd4a9c888d272e09b413194851e023b4c715954ca067220c12b9693110a0c7c17a9539111a220c2f282572d260ae43e387cb0742528c1c182b3057a1ef4297831f00b240cc9cb969b04da098ca428f011da6465c715959323765414b6791231c4237a42449628ada7221c3ad9396ada3394ca965397a72e221ab40c257110a5a4c18f82f0a067220c88c844720661f2cb4056cf9fc63bf48dd888ead9b4c3cb65c22b1c455b2695f8e20ad8f4e0c857568b8fe61424787541d9f2650747114d41910a3504b454d2f8eb6113479f4e6d911a1fcc27f87871e1d4f6e448859f27b5583e442820f00b20e8418f960f1cda37cc6978148ad8b04d42038382ad8701447bb56c1911a5afe3f2877d1f315aee3ac96baabaf3bf4aeb4f818e2e3b3c2258f80a51b221c226875b0d9a223441787f31f7e42b494696bdad7a2232abfd38b2afe3032b5ec505213237a42a856bb90aa20b485353b9a7722242b5cc3692cf547e636491f8ad6f06ec95a56b59c463ac4028828aad67124487a5231a462221ab58c1c9038a388a961d2c318f55abe27f8546ad5b0cbc7a44d5b9ab63b228dec16923795aae06990dc9b6303fc0a45119888e44646d892daad5304d41c14f819f021522b53c3df07b23f02b52c07b21a9541671384411da654142a356a390d64f843a14f7f910e3dfc8ef56a1a0623f42a0ec07b28395a7e0a890bcad3b3e647b78f9aa5df0f8c977569b871a40ca89cc38922715a66754907b2b415a5e27f8f98a7e310049f8545d910a0334a2e560f910a04e4098960f1c3d5a5618f82f0a153221c22687eb297242a29f8c13504164fc2b49c40510ca22429d4c83b0a024ea424985e31c963b1c0d54ead95ea3ab2b48c5bd1fe959269819648ad1f4a6c801568d9b2a141c749568b81b2388ab41d4c32d05532644189f5299152f649594bcad132f0c6fe568794163a5a94cc6492531417ea6d905f2c615a168288b8aad073aa4ad05681a4ee0e349e5d3cb215159fe30c8684acfb0c24179556da37e55b2b3dd4711c62513ab3ccd931f2155beab7910eacef46fc887566facde5192b3ac88917424184adc5673891e3a62b21ceb72c8559c6767857b207559ae2fb85392cd545ae129916aacdf184c93f4eaf83d249040ec4f3b9e763abab36c71112421c3ab35c5e320a943060af90c0a27b20ec6bb55cdaa0e573489e56699d5a4582a1fc459287d35de2488d76accf)) (q (ReplayFast.packedGroup 6 0x42d2bbdc44d0a8d5de6b9e884522214f7e22193de9f4b08ac7d25353a6a60d741b193109bcf378c6f385acaeef194ca7f4fe5844642d2a5bd33d296d526e200949a9bb737a48568ddb1fc95dd6203840b29fd5dce18292689a5f34bc4435771a4824ff27cbc4451f2d49d62269274aedf3adc18193989f9b365c6c98dc92ab21524441844b1f9941e6103839f20f153eea7d920eaedb1b3498e888aaca7481c76796531c494f0e01d93c2a53f059494f4ee78cce19a4773576b9c42188c9ab51ab9fa246aabb4c129282d5d663be9758aecf200ca36520f8a4a372490757659efa38bc8125763911a14243f28e01205e5b1ab7fcecf0c421b24b7f5761a9a62212bafc0812e055d7644886cd1aa55d6e1308d1caeb320c479057579cce2242b07c24b2c1d5d5612594ecaea7224436a8d529a8328746a08a1aaea3221c3a393ca9c03223428487e51c015d3e87a927f1c8a434a958d2b11c45561eac381a2a7eb4fd4446574587fe095cba253b3a572233497a50d789321c7442286cd21ae4eca7eac8452aed54d632e9534ac9f2244b278fd4aaef1b343be9576ae9b1d6c22687f32cfd5d2e3098684ae9347042a357479f1249b29f7c1e927dd5d1615996e0ae87083c02c8148a47b0f8c91e543d9b22363477e943d11195c8e443972321d95d067848890ae7f05640f592aaae7b0fa4447573b9116364c6cc8ecf0d9a43d2b9cd285110959ce6cd8d931b3259ca887c32f111d44de7c49205211d396672c8a9b22f23a8453b88cf15394ea62c893a8adb70c24b6d51d9a3b2222ab7dd6fb111156460b89590a47b48f44484e038c92380aae6d5cd2b655a8612296a0acdf222c3ad966eac6758cc44855b583c656d2b98c32f2e614c5698a88869d1f3a3c89b53c39a0a4f0ab1ad63511115536aa6888aad1b3674b465027a04e221ab20c8f12c81588634c9620a5071b7c941539b9b164e6ab87d70f1119537640194dcadcb095cb7256adad5a2242ab6c32f2ad950fe29b943eac7b58f444151fd8d9e47f27a7cf4f11215946b2888909e933d2444855edabda222ab32d665111535de6bb888aa27b44f4445566b8b1259aab17d62f112158966cd9624a85b0e34a1652f7866e05dc97b4ef991223be48874f219122427449890929eb73d6c44856bb8ff25aea8cbd19711154df62f7937cac2b0574b0a51fb84ba47ea8b5c33522d5551636795449e6b340c79a5025a04a3012884cfa920953fc62928ff09ba3395c8694ef18fd614947a14e718efa5c1a6b0cd611a4239c2836c77d27ad5b5624196d49f2b5164a428f95208158e6b1c8886a22b07b488a4f9fa3ae08847cf888a9d0b3a146068c0f20ba2f748c457218bca5c62853c7f11056429ab95d72b11154ca69948890a5c738cc7be57298a0a398aa45c8371072227298dd3e90fa948f691e931b126a426aa90d5211121429e2f790a6a17f514484951dfa6f617940ee50dba1b6221c36f86e9190e22348ef8f1311125c9444251df911a1df486d88870fd61b9c36f86e90dca321c8ef90bf09fe52e4a459729110942fe36f86cd21b642fc374888b02b24b8c4438c87080e1b943738e510fd6220c9b281dd040a22128efc88d190e101c8ef825f04c20e04b908884a3bf321c0ac86df080e1f2c407885b10a6436c44390bf0dd21b3444592e3110611343f586e50dce24c47a691df20da3bc49bd81dd040a2212778ce51110e1fac441844d2aca321c96c8ef10a9238943d1856f0ad6374479e9109110a3c84b9452e3990e101c97193fcae6f3bf42808198a393143427d91c8a17f2214a1c8c86a52b31ec6589294a187223c86188c7217d39062fc8e40ae6b095cb8f5733911a1df4b85573187fe0f8c8605025980e4e04812572faa2638eab96c4072429436e36f8c870d9a222c3748eb2a62b222c11193151adb35b486d572b8442442ab94d72511115c9e2f6930cae4b101cb9252e3990e0dfc9719214ae4b095ca8f572392024292b90c2052486075aad6c15f2b59508e24c9422ae3f0c14a655711ae22224296bd2d71c3d5c763be950eae37179429092d8ae331484a045717911a14244188e00ae2b2244b89c8690dbe5c469ed893525955c3e2848831215d5c3603f9584a49f14bc927517397fe45cc898917b22963cec8a6901718fe31bc9a293c72bfa304ab85cfd707a24272b84c15903d23ef2b83c7e31fb15c1683d95a0ab2b2a2453b907b2b29519ea33910ca80f07ac1e88165280d5c0e0b283d1262d37966f48de51cc55c06391872911394d0644783e32681454e1f28845221d450e8a1918d22a641745ee4d4f9f26388c7c58d4f265550ae10f942aa1a3220c02080cf21a1380e73387eb281552b644588870e8e223441787f3295a55a470156ff8ed63caa8e9cf591d8e16b42d791d2adfb303c9c553259106088c7118ec926495beea2a8f77009e015471182271c3d5be687d8dc8adef2224a2c96f59c463ac41159454ade70a5ca2f56f19c8a4c5ab77c1f3280d5bb6084820f035d4fd628493f4a37741fc8dd5379a8e206ec9bc56eb81ea5ac40cc56e9910e18646dec8870fc636f2b4bc88d0cd24f847e896969ddf387c77793c2a83746fca0d89152dbe22329e1d2f32785494656592e915ca4942a80c5272a015b9e9b386531ea550463ae9410a293452444656e5a6ce0914aeed4ff110d) (ReplayFast.packedGroup 6 0x1e2c8e8907b25fe53247ba56a195862b3c8af916324a2530cb4c52f795ae3d94bd55713a9865a62c06c2451d4245e4c0690910806282476a8e952d32605c568916320a62b340f597132b2a049407a92f7111d5c4e09791c2ae0b2214c088ea122f25c1444494b130223a848bc9155301a5c4ca58928530223a848bc8a0b1d2a5a64c0b8ad122c6414c56692b72cd627d2b89cac3159e457c8b1971322f22b0c567925103d622240b282052d415c4e448971311195c1656b915d1eca458c57c8ae315a2530cb4c4d59819a01f405956a188064114b50812f2f9152c6c088ea122f22c0474e981729625a62c08c889048a2224c0694c322a245e48aa98111ab25f24568915f22c64ba4928905315862b34b82905510d24f3c9325055910a4244a7497d30dd25a4cb88888cae0b29dc44897050b1217842fb905524c95c162018ed5024a03d497b888ea2bb2b5c8aa8f6522b9605e8aa8ad122bd35666ac9811302e2194a61915122f24554b82981714ee047c0f7981125526054432975911195c165618f65159e457c8b1925115f25c145718ad7279e27d4c094d5994ee3564442581990ca2114a224d598612047c44481ef008a082c02c831f2fa60fd41fe888f1e0251a46ac5817912260567078a76b027221450592851d3d6046a61915122f2455453b8b011d3a457c56897c9023e5982c07cec901656036c0692911109603612394c322a245e48aa8d0114ee5a64568915f22c6414c9e195951599417e9f087d89e4b07a4792513ba276417ac05c6ad09c643bab06c2b52c1953ae441903729d64402ae3c885063e571ab00c2452c014c169c496c2a43b0c2412582f49b5336a490e524fa49e221a82fd05f260937a62ef8f80ab8f221402c95c6afb34d9c324971f111143ae8758886addf5bbc0f980f71c463b24bec532781024c9a82bd37f2baa415c805508987ce42229bac885040a517278fc83b1e3d47568eb861923a943f672b80450a8d5f8ebf18890a20b220c764807d219d551eaa388909b5336a488250f9892216f438e90f89b57221c2248dab21f943ee441844d21f559d6b3a93752b2d378e6f18de91fc5599e8f896669a4f349c6988f5cb0131ba44484e799a0e340475b8e78b00f0f44c02c3ff065e0f228c2c4012a0954aeacb952b29ee4612c01c3092731600619297ff87464222a44d4892e5539f644586cd1cf95ff6a2894b52bc62242bfdc8312c9d5fe612583ff07055fde20393fc9f6702047d957f5908a3ccc84d57f3a8da243c9d257499b16361c3f984452e915fc69bd85e103b95fbe18f82b305f55fb675284091e754dbe50e8a1b26fe4dbc8084eed8a223bb2bf5d3670e760be2bf4c2571f8d42f692190709ab30e9475896b101ee052c07f8d5921795f9e3f28e62afcb22441f1969302be3d3abf1c32f2f255f865d0888922ca45a49099302afbf4d9c1229707110d3ec61f18fb09cc3398478057dd85325bcabedc11f24f15f5e44383d12fae2232becc03f01655f5e3f193cb11155f567eb9316afa70c2412294cc9df7047c77d57d18efa3fdabe7c40724f55136444831f28993e7e7cf888ca8d30334a3457cd910e01141c683090496416abe5c12b1ecd5f26544907b2ed55f1e92895aaaf8b5cf41d9909aadf35be42a455c983d25722a43d2f3290d5f0e75d8dd51b9136966d08da50a955f0694b9202a35346a476c55bf83fa56fabdfc3950732226aa0fcd0d1a2a507a929d2531d4d5ef6a5a91d0af7746fcb9e83b71eb55ee69b3944306da3f62a84d50911194b8e9719024a4cb282c4428883250a4992bdbc44125b55c06b808c04a37b0cdc8de516787a22234a9a888aa2cb45948b394f717594516a619144ad1b178c249883b2d195ed625984af277d486644486492431359e43597a6a8eb51d4aba53738d924dcabb5ca912b41472636692209b2336246c68d910b4a47227d1c4011f45523604081972c765232b92c6e90dbe5c928e7c5f7239d5d3e4458f7128225d3ab62c4b909765b14bb54d439a863b246b390e29f4339147d057b383f6081c44d57b182b207ac0ee56178402585abd7c5610b66158abd6c88b0d923dc2ae9d5d327294a9e4438653110e1fac95353578c3e182c9ab55c39006570abd5cae315f15a063f59680af533f44b6f57a78ca65c1aadcc889173e4144adc53af8ed6485a8f6c89102e65e4a953c883110e1d3c22692a723da4ebab9bc82f24954ce699c888ca1771e9c85d53f99dfa4fe4b9b4d9f9b3e52e4a7f571d90ca5c72bd2cac31eca44fa97ec5e910aa4bf284ec59f21395e8e7eb950d22155e863f28f30af3f22344179148aa871f8caa153399dfa4ce449a90b0af371b24bcd888aaf3b01440a68148af371b7c37191e4a89b2224116944caf33179482a5239a4723892874c865112136a66d490e8a0ab14bc82a57978992131c7ce57959fae5de2aeed3670492097caee579391220f8c77c563fac7e2242bc8c221216d54ce2219532af1f1414b7156c391123ac41d296c32561584e0cb819b1fae584aa99d533110d5e363f284412e913f961468fe4af17222c04083d12e555e26a5c8e70af0f1fec3ed94a8af0b22245d0947122d15e0e2848550aa0f45047b29506af03088c85b5759aeb22242b80d701180d3bd63ad8ef4a57b1fcc28492bcaeff19dc33a8546aefb35148714d2b9a56))) (q (q (ReplayFast.packedGroup 6 0x34aac1bd5832cd160d6448832f07fe58faae3d5c71c3d34266858d09259a590ac19d59720394d7e44586cd26bd60c6b238b89297d4a0e4189282ad7b0f7c19096bcb05f597c952582d97266052a59d6771da9609eac19826ad93560caf551c1a3825b22927c257249d6056a609814ab4b56944484dd591163754a59582b9f264bc2b15cd0d2c5541565449595260e4152c14c6cd104d54a615983032c9956ee56b8f652b754e2e9c58c5ca54b591c9529528b04f2b7cc12cf652931608e561980ca10b112c84258218d923d7ac0fd12b1b9158e6b3a9638aa771fcca048dc92a763892b52c883019a5a92904c08124114d7e9af888aa9d708242fb81a8a1ab220c81b90d529d6395c9e5515d97264572ac9c8912b2659429bbce4509a253aa7bcc403299155ae290956aa033451478594db173e222471e936f203149f609a927ca1f7221c87d8f78a0372e5480d580587b20f34c024fe59fca221abfdcfd72ff546b68d68890a98b077c46681dc9de70e9402c831f1de55b0e68a8d171112091418f96c2aabb5574a62552f8eb654bab3ec24b2cf93f761c697f89ea322447949710a89f513c7a8888720c22222a38d4711fba4dda8b9d689217237f2b00cb8b1726221c60c88891742498c18f8ba9203a2f94b008cb122e5607683d981bac963c2ab86c1b52e1945ce6349172b02b591ca9490b9a9ee2ea2724ce4911d242e2998c885063e4cc2932c88b0db659629e7d37b0bc2076282ad07b2b053dd63f9977aa72708ac1a6834b2725413e443942d209d51364448d0b1a124914a2655279116393c7ce524fa6ce09149274fcb9ae23f2aa61d4c32b42549ca209144a993082c0eb50d3831a063c8695819a5e607ac8e154e99e16580ab3bc403111e0f8c1268ed304960914444960b26ce200c292888d1fe659dc7f8577381025dcac06d5eb1eca52629c5d38b2eca3032b82d5a124b63a52a58c7450e855a8608f9660b027223c1cd90c2a46f1fcc91b51cf911620ec87a4f979f2e221a7d8c1771f6141361c293c0ade75bcc1508f92ac5356acbf056f3ade658a29a6d50725d13f2e8438d6f2d5541fe444907f1f96387a8fec201037a022c0d450bf87c6057cc0352758bda49d2bbad1451e15468e7ac849b110a08140b981a2acd32b5c7b28adf1d593a5674a95a12a4e5104b255595afca5f22a5ed4bd11155a0e53b907b2d0547862228fd0a97b186441d94bd23c15f1e8ac97c69cd73a8ca83915f25d239aa74fd7e51d3d54a65e29528a03b2f1480e4dfd978a37f28b2cbc320394fae9f59164a9834fac5d75303a60645928aed303175d55d657b95749cb33964567543d9cb22b428aace5922a945e68bc8aceaa0f45e45684ea3a2f2455295bd2b71d453a9e95b8ea69d534adc56654c3a9863aa28a8d4c322a13a5674a8ea8a3b30c148ec5357a6ae3882bc6cd872f193a3e7479506aedf0914bb752b1a56222226d5cdab11055fd6bfa8890a35346a444850bd9a0242f2bf7c4032fdd5d1e12697469b133624a1e55cd9d1e573288cd11911054cd629085f30bbe1772c05c75730155f6632997d89e3f3c7c44557df84ae5f7ac01c24530054fe628093f8a83f344ca0f4ef59dea221abd1c82f2f455676ace8886af431df4bd056ff9b3a5bfa773c9291dcd5db636f976ca787091c9e15635ac6a498a9cdcd89273541b68368890a2571b3c89550f9893243e268ec251027a34726c8c7871b2150fe325943ea0db219483657c7a2be5f1aa65c2b125d94f5e9eb8884af9707bcbe553d7a7ae1df444653d7a7ae4ae4a65888d1062165443493352996282c74a915122f260445c5960515ae4574a60812b026a5f24aca54c1a7ae48faacad59515a24ba4a609668a7af60445c594cb2c0a223436f8401119a10249eb92f4a9972234418981117160c24a6591a32765532e7aa852511124244be9824529965dd420586e90ca242fa735d5ab1cd5468e1849713063e2224c088b8b1e262232be3d7c71cd558162928eed8fd63bb285fc657217d3bb643186530f9d605e4018fecae27092c7e156998a72570ac08d81122f2530c8a85811b0224554b4c98112e26605c8b18eed27ca5812b89d15d1d3a458c58092f715a25c4c8d15699959e457c74e916316024944a6191512d325f2453b8e0f27ca2244b2d888cafcb3a548a851a39122056420194c323455c4eb89965b1119478e7e89046ac0b5c4c5689053159a2214a1c94c32b293bb6c0b8e9d16022b0cc088eed02b216240f588032c0a176c8f1888f2fca22344458ff12a9247f470c56058a5e17840f59605269a46fc184888d111e1f94284947d0efe4d6487e92ff20994d36823888ca3c75a4c29785890bc246fc3e287bb23c6222c8fe888d237e0c2444785091fa24d6487e934d209b063c8264eed911a596e432877d208d605e0f58ac33022605c0ac965b02b23bb4b8991cf298627d483d95a122a2604a776c8910806530c8d1565bacb63bb477d8a7729865a62b2dc15903d6282474a91512d325f2453b8203023e077a776d7c9298645428d1d1512d325f248d18a76a39f21942f08589239e14bc97c84af1dda40fab89d3e52f925c4c8a88a772cb63a52c08d8111d4245e48aa96a130222224a589705301a530cb4c8ea122f2605c8b18ad120a62b349748885112221942fb859511120914a7498190f12) (ReplayFast.packedGroup 6 0x223428488312d7d4f9e44687e5253e22443be93e7106a14247cc91d71e06221c18497bd048a4b4c85793b70d9a04cc465888f02120e9492196752442496469c933caceb34ac465840b2f615ef64448d2b11964a7c448888d0fca04d409b877d1fee102cbd84da1ab823c629f3c137026a4a7c44893e710c622349f1c77d2eb24f8cb6f520da2622f948bd95972296611cc258f3b25c648329f3c88b253e224409a8133025e04dc9f395f30816223428488310efa1f94bac8f992dbe16642cb8ded1c4236842d4930ca7cf2224695812f0266222c75b8f03110e232c09b8135253e2244446877d0fca3fdc20594ed04924f9a781d29f11223c0c4318137026a5ddc44653b5a76a2242a79d14b29e560668a68f3a9e071fac099812f253e224478186570c921944a288889111a14243be97591e1e102caf9888a9e0734ac09a88cb026e4a7c448888d29fe102cbd852439122059c9218f032465571e4448885289a571aba4d16f271a44c462e917f18da3204ba44f69a2fe3da2bfdd8472afd564e63c920aa02f321c80b4dcf98fe407a8f0c88d107618648f05293911a1dfc949536998b2495a8f0d39d23c24da29c8cc07244d373644386491b9955ee5f8982f244e4f1c7268be52af54d8ead380e5268d3d1e38c8f46a097223c08483e3209635949b15165a2ca4e4485c5841ad1245cc9c8d051272155ee62c8bf118d22fe4ad093c729c645fc9c59748a51331a4447922b29c645fcb7f8ea5256e405c63f8c8118ee31e492e8c6d06d23174bb28e909b630b6416d889ab0a361448c4529f9a564a7a9c5cc69111e31fc6408c7718f249746368369271534ae695888ca34b46946d88e22ad8f2fc4b6351c1a2f647028e9d14b23a553cea798f3aa21345bcb1b8e46ae935bfcba44e9f97f2612cabe525b9d2a496c74f520ba2da489c898920aae935d247524f19a2fe3c628bed14b22f95d2680b92b6a41b48348a65091973e22248b4968526055b1e8b88bf92262457c8bd93c72383452ca7191d39e7631fca794e47a2624f1c8bd94e31e33452c63f917d9d4a53ce80b914ca28f451c60794f29d233034748518fa31e31f29f6d3ed22f9383e9f68c70a68b4d148be55a197fe304a8b8cbfd22e1457e5fe8c129d473a8c8af5155a2aa457a8acd15922bd452e658914aa29f32c48a7514d99624532b7fccb322954ade659914cade74a5c205873705ed44f689e888aa18b5cf486250e59a064392aeccd012bb1341e6839308af1b362cbc6567f8ca659fa941c58f25055af61fb96bca4134824445552faa5e222abeed7dd2de53bce1228ef2a69312cc9a44ea99d524ada6cbcd972dfd4f0e68093c2a737198c9cd582fb05e6112754d4c31d515dce0f597729cbb0ad472e5201910e19249008e249a13093468452019dbe480274fce9f2b4152c63b394b09a5734ac707983aa36747c48d95429831e4352695d83b080634ac41d888f0a5e50a472b87e50a1260ec1f18f191c8e46fc3be877f0f024cec0b991d322223b648e082e521a5391e9f28f1910d634ac3648e47107614bc3f285e10a12372cb6f87350cce52d46ea96c69e33223c0848e471a563c64848877d2e924422848d83b0fca1784284852f1b5a3c646958e4721222212884d1bf2c662212848c83b111e0e942849091110e44f48849289246d5d26c1d9749110e4244442574990761f942f085090a5e36b4ba44d2bb076222c2018e47a7ca391cc1d940f1e334f944448f19237e411c435840b0fca1784284852f1b5a60ec447833711ea34ac41d95351f525b1c44384912af60c2408498411b9e0ee471394b51d8e4cac4424d2bb0763c648df888b060a0acc69593e530763c644478889237e411c435840b111650ec15983352cb614bca1495932ff534ae44587e50a1234ac7cc5593ab2605fc1269773110d3c66444983b08064f94b2d888f30760f8c78c82bb057260627cbd29706123e5aadcc887171256e291ec6df10d248f289ec71d092244f478f86d12f8155ee6cd957aabbf0f7c10998009d9704247654e478a7221ac3f28e470ab6155ca54959f0efe1e0433495df2f79576e12295daaf03221c1819780a033282c442984f20314a9e44184b70a5e4a9a9a4c52d269144feacb913f2ce961765c4888711122e7c8289648b0b72e2c93055b9972656e280ec35d11355adeb5b8eb09f1b1dfc7c650b9a2ca42e480e5859943a13a450d58578a72200cacf513f910a282c89f4d099a12564ac22cb9f1112597cc2258559fca388a89fd36f227d614e5ca8ba92ce96146c258e3cb09f2bb40dc8aeab09b345c68a9470b097364c6ca944eb093366c6ce944eb08f34346879470b07f222c767983eb08b591cb42982cb07722442ca983aa0231cac80857d190ca5f42905d3c71966482ab3fc7e30e8e59fa6e7c3091da6373ac21c6890d22567a8e9c5e110d6164c2458e6f23a646c2c20c3371b9d3f761ce832f1fb960e6c1c8ade9d270f6c1e44ef9a37e1df477c5749ae923f44245983f0e323a4ac1fc48b0d9e4b7a7eec1231fb95546767966ca8ef2edca3b868b0d1a5542b67cd392d9d373eb3b82f2ad8f223429787e50a123804b63581baa2e3b4a92fca7724be606a727ce4f1b9d60f6af59824aa5754ac5f2570595225c12c1dc8652eb1609e56b9826b0733aa492d95829a57475c9044d339a66)) (q (ReplayFast.packedGroup 6 0x4e34b318e4d111e4bec9a393ed231a4624729929917164b2a9f6d3ed1a5e092c366882f18be383c63f92952a963b4c8a797ed229a4b0c80f52959ca654b2c20c88d0efa2224446984128c650b441786cd108a209c2d193738efa38643f2940ab0832234c20888910061df48355841b08205642039028b083223444498412b8a2f6c5cf8883111250b44468d2f1eca2c0456193e715962b5c56f9499151229dc8a2907b2b76614c5f2888f22a245e492895ab308a5f1c8488f5726e64a544425841900639e63be906a9ca3101c09e8deea52b3064125840702b220bc1028fb525f61b346af9553298a477c29f813d03c607b496c934720ba2fc48b7963717f24f1c9c68e4d18d2570463f8c5918ba31b494a8e531da6552ca965373911249b4446540998ba5022ba5c75b089a1fac32495ed1dbe5d2c71252999d9e59baae2d42d1112220cae2888d2532218c32f876b2a6a570c9b98e50aa070f441f182b32a054a6644295c5111a1df444488032532102c835529991125714446877d25323064a16882f1006321c4f99151158645e49f38b012f8e4944ad59091173e2b2c544888320f63d547f88d2f17164d9c32e86631cf252fc36695531ea62fc453b832120ba05648a2980d040a61040ee916d03c607b47919083259645945f3922717f24f1c9c68e4d1b413c8e7999280a26f44dc79155c5910a5714444824b0606532c936888ca5972b0c56b9018ab8b50b444488831a5e2232c2ece672fe934be44386190fe634baa16c88f111a2224a16880330ba14e4ae2888b2596479444884031a1322446849644a3cb224444488030a720acc44386492ada567cb4991e4a85b222c9658891080205941e882b32c9e223a965c88d11124b2cb2d985ca27f100cb2251c190d212dca6c8f3723b94b8e50e8a1b25c6036c06e9227278e4702965d2cb111a49b444452cb911e101c9655083973e2b0cc29907b2b754456561907b1e163d94a6d517da71a45f2afdca0b227545f662c8c5d1c1e4d949c5917c9cef3d0473b52cbb0ba22344458889259657ec7898886a59722145ee89f322a22b0c8bc93e724a23a8cc2e888d11123c4c5c59163159621943be888b110e3acc37492cb2cd242447ab8ad715be3d9415882b525da092c7a9911517e230645cf8a891106420caa9832128724dec0f1934714ee5c6c729907b228a3df4785916d2c0661145c99227175244fc63493c717ca39345fc917b271a570463f914f2fda453480f8c7b18da316462e54938a0a5f9ac2ed85d111622440b284032ca2223a94cc40310063fa47f8585db0ba22349368888a5c75754c2c92e2a4db200c3be865f10c61f9479654099c1e474e9f691d2b0bb2224446985d28122214445926d1cf2102c40192990efa07a4445830302b25834a49853f025204949b68ff7207a50b475b8221262a43348dc814129bd42ee201840b0efa211485d85350a7a3ca4a72909b2fea168c32e91990f4a4e5285dc77d1006567c7fb86630cba5fd47998f2921763c82835c7e50a4a1f5273cce7924ce09248f795c920d60ad405e90429cf30c0c17a8e7905e60ac4ae4924126da0584aec80bf1bdd49b6181824b080e04acb898eb31bde0ac405f926d1d5d50264428b9f158627cc9f38acb16022a2453b914520f6603444494091eaa2e2c5c98ba9100622343f285250efa1f542058ff126ce321c5ee915122f24944ad5984530ba5f1c8488f571106056410291df03ba394caac901117ca565cb1c936f141644ea808c88b17e23df4913917118324f1c72681ed03c60c0c17a83212aa659145fc938d1b43223c63493471b41450e5cf8889231a450c6028c0727024042a04c88b30ba0c0c1258885299705642038d5f2c1a532c179585d9112221cc2e8f54a6cb31a48bf585d910a50e40ac888930ba223444194d9110e11343f982050c8e1d3c2038d5f298a477c29f936528123c3425890fab0bb22140ac8407183231645ee9151158645e49f39251160256acc2e88872f8e42447ab888d111622245658a89110653541028d5f2c1a29dca6291df0a7e04f409d92ed20f61fcc226914503c607b49b292db2ab2502475b919d301a15ac2b78f7d05e63d4c7a6888f284256e417e83211e7e374c85f93d918d22f949a391d70c2a1ea488490f32a76436c985980b24e63c7438a4f6998d23da2943d00b1d4d391e18d8fc2a30f11649a45851b0a24b8a814c1e9205157ee12595faadfb4e34b7e9381230e4622954d17117ba4aa47238be5244e565cc2392e2a5532fc48b88bf92b42391a9f3d1512f914a7e4488845253d47064478c69268e4702b30d43d25d14a7e36690949a5734ac94f811f2cc14a569a29294a53f4a7c448888d10624f9c8df92a91e424a7c448888d10621424b6087e527ce46fc9438ded1a564aa40b3859928a240bc6d294cf0ab61f52943c88d0fca4f9c8df92a91a564a1c101929f112220c479081670b3248440eb8d8b06f64e52908d1bf02ce16640eb837b2421422618e83fd21115a7e95a96b72d3d490eb2f9840a55334ac20582032f6146be446939d0c225d8a9f3d29f11224f9c8d781eb255146be446929f112220c48d7877d1e4146be20593e7040646ba864c77d2dbd5ee6bdc90c8aabf557c2e0944ea6e712c49b957bdb0a656e2781c7eb29723f62950c6e70dca52e495056bfa3ae) (ReplayFast.packedGroup 6 0x2b0cc269847309253c498c94e8a85b0564af05083a1062244201942d11095e4e729953faa7e38928b2c8911db6357c15d82b925d950b67a79083285a081444881651ca23ed4c1a888ea85b22348a88ac322f24f9c9288f4f160256acbe3908311220594a16888915962a244419165111e5e4c53b907b30821f942929145301a34243a495c329b2537442b885f1fa21e0424496512a4e1c5c38d8ecf2cae524a684c8891a5e223c60c8d0917b6611429288891a5e321c82e889102ca2e7c10283e323be3164729968f2e96616abc9cf4f2be145964469151158645e49f392511e9e2c04ad597c7210622440b2942d11122b2c544888315ae3d9456f94992be229dc83d87e50a4a4514add91650e921b24a6c94dd111e46fc7e883e32f2644442448fd71d763e6cb129692a2cb41744448b9f2cbe2244697985322ca2e545d48c8702ca3064447965118b22f6cb4756938f363724bf34f4f91062224a16888d1e9e34ba8dbd54d24153d3e4469083112250b444488831e9e55148db969307fe615ca3e8e18a36f46dc4448f4f2ad6148444688832e36223ca1685f721062244a8a8d09287e0cbc73b543f93e64544561917927ce494475191b720f62a2453b9145159657ac6d39161212222244468f4f111e420c4418885285a54546848bdb1eae2fc4aa28a0b183241745cf8c87287e2e2c63494bf293e57349bf95d526de569cb238c592415527e5cf984517262ea462c968e9cef3b3c447815f20723a6ca02952d1c4a1d543af84992cda210442485b91ced46de8418891080646daa1fc539100650fc91451b7911222347a79083110650b444295452a6a14e44018891111e0f8c0af85f703d20814afc812502523b4cb1f91a72c9e3eb48df808d030a06bc725855d08b24e148db8e20abc307a4af0568f98d22fc45cf888921223d5c8b6920b2af631dc63c925d2d1e565a7a7c88f2106220c444942d11223d3c1ff815f2fc6527c2f2888d2e360cbc81c83e322223f5ca0296ad1db65454729824b05720aec4428ecf28ca4bec93f926f23ae4acc9768e47210241341c1549f910650b444790831122057c4448f4f07fe0cbc81c888d2fc60f8c8888fd7280a397c44883ff07c6057c1979111079e3f5c81c96ad1db65f8c401951504960ae415d949f306a583cba392b3072a0e648eb927f0e3a372429c85610ac622141048e4b206a554c44d4f4fa10622442018bf118d2420c448815f11062224a16888f07c63d3c5ed853910062b0c9f38acb22a245e49289669111a2e7c2f290032dae44fc44256d7ac8e52fc5c5943f089a5b5c914513fa8b244fa801c9f322a22b0c8bc93e724a23a8c565966922c24244841889102be220c444942d2a2a223c1f18f4f17b63d5c62c8c190a72321c56b8adf1eca41744468b9f2416489c63b8c7924ba4f1c94d87b72006538c805974917f22f94acb8ba92e962e2c5c996031416494aba5c88910061864324956f21ce1b44ba54da79eca3ab2c14d4051c4944fe9c39470aeeb29dc83d9774a3bb12dc43491dcaf7b5ef45f25083a1061df4446508391062224841913f273650b444698292a6a3cdac14c885285a2234417908310ca60a489f88832e36222422b8d950a72200c6d3888921062234441913f0be617e4a16882f10ca60a4b8d8539107e50e4be887db0fc24b9c81d875509ce43ba6d3cda71fbe15842bd857928725f443f08e412ce24e9c78e50ef8d6e1da4877513f910a420c4328889110650b4446913f2106173c8418889111a596c8418889111a220ca16888f28724fb289fd13f0b4e16949b9513f9e26221c43285390efa40f441788033052081436695352a2a3c84721913f1bba50e49f7959f025204943318ed32a9654b46c8903f25fe547478d4ddd90ca17943f291dd1ca64bfca968f6d097e37729f6c82f10ca1df4c1485f90a721794b2d937d0d9a174472991a12e6254b4a02883f0eaa38947a0912b2fce13fc9b950839112420c9f6984190061494bf953ed910a4fb4c20840b2be14fb684193ed111a1df44448803110650b441795c528c614947f88e190db62114a02849b2cda435c7678dc92925420e841984108160564a0a91eea107420c44181593082102c446856d088e1494a0a91df25b5420e8419841081657c44425083910a57145ed8ac327ce2b2c56b8adf16023d94a4c8883111250b44468d2f151229dc8a293ed1eaa420c5f2907b171645448bc92512b560564c2088631832102c64397c721223d5c10286cd23be394c5ed98451f2258dc8b793c71c9a3d944178ac313e6220c505901923164e34a02900b17e246248a18c692b823da29f6d84108124fb409581e91ecd4fb6442888930824fb4ab891f704121494bb351f7881237bc29f87c12fe555c6ae2942d1106223441788891a5e092c366940527da2114c2084092ae254e486b8e0b23ee372428292cb0412149480652cb9bde14fcbf350d9841a3f02ab8c82f0d9a501442296252a5a372429285050a1e403473185fb0bea1fc43f6903b2cda55c42d790d8a7db50b44418889111a34bc12586cd2b8a2f6c4f99151158645e49f39251160256ac5658a8914ee451483d980d308a6104204882f2f8e42447ab8b9f2b7605641028fb51abe614c72894c523be14fc5f281e303da4b649f6886330814fb660c955317e241748b88bf9244e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ca27bbc7e311221df473886511eed349e6938885110e223430c9807112220bc36688830eb61f8c3be8f0f249647a432b865129aa390c7b78703204e3b3a8e9c77d0a4a605a78cd5c11e32102c8e94d279a4e102c8f78205110947a63be8887105e5b74bcf924b23d1349e5c491b3110640a4443980711222234738864917422c044f99151158645e460c8c69190e195c32896a127ce4944ad594bf22de3a749818acb26ce1f8c3be888f18b22214a6a831f2d2641cc89388010ff6282c693975d1b723704373952f1e424684a1797f52f8a20ac4148bdd2e1a2b5c89f8f851eae569c56f92532c8e4694b63575da3662234c03889120521df444788870fc639c43248657110a5a4c8939367063e53541fa83fd2b6e07a4bc4975d1116524411690a32fba05149fd51a5aaea2f92baec7e311221df47878dd92eb940a620390289c930144724579daf3a4692a48c205292258349b6520d97ba2e4cc168ba927be4834b63549b97f245f27bfc89110623c842cb9788a0f32f949138bf9278e39348be54ef90c65e9a8d9d8071122223444391b30816101c73886570ca25144bac57b39fce4d1cbd994eea367220c443888d110a53546af85272579601e443888d1106601ca5e91b320f210144329651111d46cec038887110646cc93a888ca36741e420294d51109479e8f391b2ad7331dc63c925d2d72565a9e8d84b1ef941e683c93d11efe22244438f1311194f469e88883110e601c446949b24e94f4644390791efe22243248e7111195a3e5f8920aa0f3100cc038887111a220c83c94bc9eff601c7bf8883110e1d6cb4786cd092622349e895e30bc6221c446861911061d6c24992351b563b3ab47c88f110e22344419807297a100cb2855e3abc6221cc03888324ea2232af1d5e3110941e6b28888ea8eb2b7ca3a4f7f911a220c7bf83ff1116601c44282570566221c93a907902565a3cadf888f065e4a3c7d383cb1d253dfe4468f7f110e222c201977728b6486abbbd7772dca5d2c442521b880614fc90d88849eff223c20196511115516e445888728b6223444285392eee5b94201974aa8b7222c2019651111d601e2019806ab43150c32b87ceabfb57f4ad053df97e245c2c03d80727be2224441888b1a5e22329efc883110e601c445875b111a186444793df28b6221c4428f7f26ce194caf34f7f9efe223ca2d888511062234c03960921da0aec15c95e0a3d3221c3ad86190fc647a47fd9722a7bf46fc9ef8e9b20725962b04c88711161d6c3be8865105e1b3444297df2c12194caf35609910e222c30c87e32ccd601e7bf980728b658247a75807911a221c44783e31df20accc038f7f2ca221948608337110a5e9caff50ed910e222c30c87e32c9e3f5c8f890ed2291579ea8f95e721016146b31985124553c962b485050a425b8abc7c5692f1d42060f490809eff516c443888d11061f8c7bf8f250252223cb28888b0c321d6c0f496412c9e3f5cb28888b1db246fc8d394a523de56447228fe112563e6a876c88711161d6c30c87e323d243b47678e05267e3f82792cf2528b54f7e443875b0efe1e0471094b927bd3dfe443888d0fc6516c441877d1efe047c29f956928b63dfc094888f07a2540c03c900723de0674ac25569911618643ad86cd105e55a49328f712f3e3c3cb3391f11c0e52e47128dd7089243ac6da820923dd3dfe792945b8806516ab57c5e5110e1d3c3f9844d2d5e3dfaa2dc885110e516cb6b8883111a222cb69875b089a5ba43f98d2f1112186485693672a3e5dec15e8dff2bda1494ab284ff1b5e36e4a5c56d7911e5b5cb28545b911a516c44590ff110a5dee441820523bd516e44796d72ca143fe4418887089a1fcc77a875b21fe516c44188870eb618643f9844d21fe5dec24484ff215149eec2d927b21055b5e201888d110e220c22696d70bca3e0c442888d2dae4a9cba388892cb65cc44474f8391165b4c3ad8f831cda52e2ba3c8650efa493cba556d7911a221c44196d7110a2234ba390352c1a486c80190830266540c44756d7911639b4c0d5003ac1a0acca8f82592a06223a81ad605110d5d1eb98888eac0b1df4b02560fa6f617940ec581b910e222cb6986190eb620bc93294b89f47095c7d151bda37a606a7bcc2b905764bcc7bc4da99c160c7c6d452b39d6e0c0c17d52878b4e1b9c84d5279a4f204ccb2153c1833e06849fd569ba8be5a6c9e0525f94ee27cc441925f250d5a3e18d968eabb73adcaed552783c6549a9b7c257080e3d4aac7d82f2b1d444e03f81c905be444ab7ad6f511114a9e44185e5254d4ef69fb93bcac6b3d94a4c4ef5910e194477a5575974255d49309634abab2b0caea4efb83d23beaaead5eb1b4d4dfe200927aab9b0734ba5549f881649e273bc31f2bb550fe56b8f652ad75dd4b01516fa2f23a8a98cd82f2632591aac7cb93244e2ea49e395972b1e45bab49c53f0a7256da7bbcfd90cae5fd2693c885009e349c7bb56fbafba5bea75dc1652ca1616e12b974b863e3d4ab47c2fd05f5524e0ac960d25da357ab2bc31905e93e8e09d813d1f453426580982f1a126032a93c1ed25695926b24920ab09b14942f5856b2d014a96b2392a5309a611ca789498aeeb2a24bba540990023e128b7d16f271a44c4a044d09a28a2214af88a76a9d308140ac8d131a2a4e1c463955ca633) (ReplayFast.packedGroup 6 0x5214a748eb0ad8746cc4478803290a14945ee888b1106156cb6197e729e21e84a4c8c5918f2580285dc8911e5a4c8c44291b32176224442281e90efa222c1818245063e54649b88f77260242547eb81670b42168caaa83f507fa5bac9f087e51fb15bae17c95db2dd65a4c8ca5555a5660494aaa50bb9112420c85d97daad270b0485b4f2d91224c8c3be8885111646cc181888f110620c4bac81670b1e16642cb82051e5a224499197590b2e16643be88852d26221444591b3063e54649d5889126461df4bac85990b2e4f84a218fd8a757576c6859490ad272224b49903e9e5b1f942f685091efe3cb42928dff111240f49d591351e523f949108f94ad9f0424122831f00b23bcc1d2937124425b3aa49c205080e222c181949302b20ac40ee818b031a5caa9d8c891108a163c84a5323910a46cc4458407111e4c8cbe790832792524a991d1b30496101c181889111065d64a1c93230a4e0dbcb5f93b12e4d4f2611093c8af073d04bc14eb38dd21b7c7594f2d90062244bac87e50b2e38647965157a2ae158a9dfc65d0cc617dc9df96212105496e92d93e6a467200c29294631c323fca73dc56f11221b34284883509264b4473d923310a6216cbe18e131d554afe95f90209d9b15b42239782a48722245cf9242a0c714c49d552d191221df436691ac9acf2e4c5d495972af6223277acfd126ad53be3be94eea13714447b551b382b246ca84ac891212a426ac03c89110c61df484d51b3a366601c77a983b111946cec0388911dea46cc443888d0efa359c8d99807112222343be8ef510ca221c29c87e32b4239c43288f371e26222496893671106418c7908fd7110a0c7c76690731ea235cc0f4974b1c5614446c493f928f60fd41fe8d3d00f22224b8496faa0e72fc4446980711223bd48d988650efa221c3f195a11ce2194479b8f21105e2f745c489f322a22b0c8b7917925ee458c44185391e26223c9b392d120e62214444831f20c63b347eb970d2f3a4f9c565966926063d5c5d094bf15ae2b7c5448f6525fa20043fd88291f0a31a460c8c871416494c983960326323164906579d9112047c02c820b0212358cbce4ecd8efa219429c907310021fec78988891ce219449b3984d1dee3c4422685e52b9a3bf497f8ecc9e2313fc77b51b3911a46cca1c8884a367220c443980711223bd497e91b3096e1d3cb8d844d0bca3c443f98f250a4240046fc92db2df218546fa96af215a169c6db86bf23ba17e47a0883f1c5946ce8d9888ca4cb101c7a952fd90561fbc97e52e397e24b8a831c8871122222c3ad86cd20c6186441792650fc646849dc85a50e0e52e4a998d8ea36746cc44498071122221c7898ef4ac0b3c4c44451b39dea148444188870bca3c94c038891236658142b696e309fe606a8d9c407110a095cba5560591161b344179298ad3707b4b4d4ef5911a3bd44439807112258148d9888ea003221c3f9860f200146ce8d998071dea40a46de5095926a42526dec889080e224444188870e9e22342268dbd2dba22148eb949327930ac49e451b3911a3bd4c03926d11213bd677a84072366530490f9082a9832234a6088831a5e222c77a840730b62212a60cef529822224203985b11095306814888d300e2244b6e88829deb221cc0388911eaa46cc446980711221df46438ef51eca2c04561902914ee530c5658ad715be52648a8917924a256ac5c48b93298245bc74e930322e6306444387f3110611346af840b111e31a4aba8883300e224444690292dba221c6af888f08161df4442960d289a4bcc7b185252dce41aaabad775309a1494ab2906b2aea20043fd90b917e241e4205877d110e11343ad86cd105e18649be94e51f7e43ac41f8f1d1cd21afc712507998b24832b73c55b2d01357e8d98ef51eca2c04561902914ee530c5658ad715be52648a8917924a256ac5c48b93298245bc74e930322e6220cc038891111a5b746af97752aea42e49ef8525110e11343f995651112321c60c8885040a0c7c8ef96e725b25b4c7be8bdd17e241e26afc883300e224444690292dba22244428d5f025e57fab6ec77d110e1fcc226888b30361d6c366882f0c325b7427f852b246e376c7314ef5a366223444188851dea34bc4458d27080e49ea693d8071122221c7aa8ef5910a2234441980711123bd4203985b1a4d3bd64469807110e3bd420592a191221df4950520d97ba4e2c5f28ba111122e244438b93241a2ea4b5c538b97f24f7cafe9131278e538c8bf938b29e53bd65f88b01171245448d98ac322de3a748bc902914ee530c92895ab2606220cc03888d1dea2f747ab8d2711221df46438ba1110a222418f8c191596221cba596e71a1222244428883300e223469394c9025e57fa684ca8920f6613429297df1fe21fec8a298231a123fe4634885b17264f7cb808ba9244e4f1c726917d17f22f94acb98473096559c62c92a8a0c7222c4179062a543518c9508f769deb221c3f9844d11221d6c366882f0c323bd48188f229a4f2244445981b0d9a20bc2d09280a05340a409581e9080e0762814c887300e224444690290ca6218c7385029a36640a4b509082a05340a469391b3110a221cc038891111a474c18f888b0fc61df444781e929aa56dcb49949108160ff41fa912704a608b485197dd028a4fea6b9c8911ce2195c3be8f771ae6)) (q (ReplayFast.packedGroup 6 0x14e48d988912e9622343be903d111e471c444831f2e22222418f948529d25c247588e23256256c4bc0571191224dc4b8851c79d0e5564448965b1119367e7c68f111b3d5566ba59559110a583444792fb1106224474391c72106148410185e5021222248d9824b060622342038135290605648e18eb30efa5814a05813502120e740268d1d02924f642b88d3322465c92a05c7e524da502c72382f30cba198cb4d8f3729fa60ac1118faeae4b088489753c9889a45d2a41c123080e520a8e3c88d1d0e2244aac91c727922212c2dce1928154f26b06888f25f60c7c44185e52e360e6c8d993c90496101c0ac82052da2616cb9292ed03c2546c3f2971927265cf491e83dd0b4e16942e79527214648ec8e094d929c21e14311935724714e4ec2d8159073646cc9368f2ca147428c780939300aa5b3470f551ba4da52128e3d1b3111e4f2472f88852c1a471cb06951aaab32234743889123663accb88574b911a60ec743c891236627cc8a8888316023a1c205974b173e2214aac8ac3111a420c8bc820b2f9e321c431949f18325f6c097813317e229dca6197c724a22b2cad5909124ea4174366882f02b2477c92188852e96556444888892f9e223493a882f0d9a4a042d19232a4872b5c7b28adf2932490c8b6964317b65014c229227278e39348be8bf917ca614ca6d925f2882394c785900b14163a5a92fcf6529b6220c366882f280a2b5c505925e9e3b1d5478e5643ac8658349665275aab25d2c84188911d0e102c44291b3293e04cc09788631116590cb0692ccaf9f5f3c8415559aab2223428488830bda2214ba588891d0e22448d9893710c6200c72990630fca49d440b88150b32165ca288e192042188c7f8888b1b52092c932527591062234aac927517165d2c5cf8b0114ee530c8a88e872d224d34ad594bf2a0e3a8c74e90911122214c3f289372e2e17b4729852525b2389442d85091cc615bc2b58f3d091a3df4b939135106242bc9ce91d710c63064444880320f63164442840b111e46cc7fa8ec702b23854aaf8dc727463d04b448bf1011a1da48b68f17226242e41028def111a46cc441909f025e222c9669278a1732a248a2982717262ea4acb90b9244e4f1ca498e7b223e0c0c8ed868722ea3fc2a49cbdd29262f94643949aad2322342848891106217b42c79691112222344188937276a1b943739762aab32214743840b2be13b362f68ecc9ce7222c2498e732ab23b42ba5d74b11195b4668694e8ae972244743840b2366220c4318245110a57a4a8f974b040a49bc374888b105e5014b1296d11d0e102caf88884acaf091417f9656a91f1f94366882f280a124c2f685090a4a5c9c2a68dad097e523ca32861128a2379ab68c5251b925f9c282952d02b25b42978d82f305a2e84c0b8b8aa13f1f941018891105e124c83185ed0a120564949909f28a23b1c97856d1a3be4b627e6c5250fca46cc12288832bd20c7cba5820b1df654e48ef8fcd2da13a1e743932321062224448888d0efa1f94b158159080e487ab15c5251fed4c8e8d993231122223441786cd111e456c3be815924422214a2c82052c563ba4102831f02b246cc1228883080e50e47da94c51ca21494959953926f650143f293969dd309143f285251fee515ca4296f4a53f224441a858f253d3a1e44693231d0e224436691a10b32220c44886cd0a123ba43f2902120c717b48314e8791224c8c3668ee923421df42cc8e8711224c8c3668835111e4ec48d9877d244246842cc8167257e2c04442820528725354a8c8f7f07ea0ff4b67831f048a0c0c73b95db0586041c85b932b1a720a4c14693612d6d5b3eb67905d17b627cc8a888910d9a4ec49f38e6b234216643be8f7f17162a24b3095ab26063d5c5f8916d190e46cc1229061106a223c91081671dd2306456b888318b251d48988a0b1c322e84a4294bf23fa591cac792e320a951d6448877d0fca3f62743c8891c322214a1c8e86a0ab4154a3a51fd98ee31e4ad3836523fa34e495a8343068e5152b67c205023e5b3a95fc89126461b3444192bf11224c8c442877d292250e4a218fd8a57f14244488ee923421f942928599257d3a1e743936aa92322443be8ee6a7231c145f893909e5b4e1cb7b5323911a22145ee888b160231a44478891236627cc8a888832646321c3be8f2d158645e40ac960d1eca524453b87e529865f1c9288acb2b561494835907b207a3fdc89387fb100222245d094852fc2418418f8f5726e24f7c44291b311224c8c3be94910a4a40f43f28ff711120c7c9b88bdd1e5a2b0c8a89179160229dca6197c724a256acbf08f5720c22e847ec907b20d62b2c6438c69108a4a849809095171620a441593f7297e3064b238bf1307a20043fd88831f0a2c044f9915122f229dca6192512b562e845c594bf17ba5f1cbf08f572d86282c754583d95124514c1e926317ca4e2a9efcad729d22b7cb7b95a729324884c178bf1105220ac9ef8f852d420f748d994852dea0404444831f040a422429288830ab6509ca2680592fce0d14a438f011dfa0fd4b4f56a195125dd4a6d92a317ca57f45fc96a117e2321c44894ef171661447268f191416451ab50cc19271731649c55491910a08147969323111646cc181888f11225c2477194912d4242ec29f8129024a57741109083063e576ca7795c3216e) (ReplayFast.packedGroup 6 0x536c79c8b95238e60548df94dd183251fc445905d2a9a5a3aad4c17307c63b2c7bc81332b51552e966954aa5d33a1c2018e872e964ba444791b307c605cca2c938711123ac41029485063e09140ee8f2d1e020634b03834900aa041c82452e99d0e100c441888b2e963a1caf885ed092646cc29292e9111a20ec72992d91d9e43c4af4831f048a531ca0952e9ae962c048a88883111e222c74381732be25a0ca8392e92b5639ac29285ed07c644fc249905d040a2f6c6348b9f21223d5cbfe974b1106223c4458e8702e657c429283e30926081436681dd0302581c9d18e4b1eb22234a9a906322665144a47908aaffb223462c883b297a394c96c8b8b1d9e52fc8789647183245945f881dd190e0634b03920b2ffa4442845d08b1c4151fe36494c6affb0d0463b574b9d0e100c8d98e872e962224bfe888f1d9651fc44683e302be042410788831116545460c95352b0e3d645f8945915ae27cc8a88ac322f23d94bd5916f173e41745ed8c691fba29dca618acb15be59a48b090911eae45b49c491bf065e469c8238c59190e596c7138ec329765264c17957b30a6482c88a925d20ae5a1a761d1bf0a5e222c7618f731ed61554bf35389affa223ca3f8bf111162f6cba58ad722a22b0c8bc8f652f5645bc8d98e8707c62224765888d110654540af9389021256b410792ef1fba29dca618acb2cd245848488f570fca14bc2f28c192a6a06dc0dc95871eb25164a388b9f18d23a6c81c94052ba2223cb2d92fb2366092caa98fc124f9574676c8d19057231640c195d1111e3a1c7658e87111e389c79a8e1eaba3574497f82b9111e0e74a51912f2eb6412a97fcc8725fe1e046ec8dad2fce42bc2a38de327063b3cbcb9672a5ff220c2f2888b20ba2f6c97f8e2122321224a4090f517165922ae8c52f0bca222cae894050fca222c3c08f731bc242bc24793829bc31f9444587811ee63dac6d697e70a8e378476797971d313b0e76195d0a1eb50144458c7924ba55347678e9921ea13243d18546aba34bfcae84fdd9fba545c8de965b2b5151fe7438173111e3a1cbfe820f25de220c44584930bc65d2c444888d107654d4a3f88831d0e223cbfe820f25de2234b19888b1076124c2f185950a123b1ab19c1091d9646cca8b91a72c6551fe8318509296a3b1abfece8702e6220cba588891116420cbfe85910b2638648c394b52a6a2232bfed7fd11065d2c444888b0a72420c24985e31d0e223c1f1888d2e36394c41d953520c61424763932b1c9651fc97f8e211d865b54c1457fd911a50e4445974b111254d4841883b0a72220c2f18e87111e0f8cbfe97ff0d9a2194be8877d2aee615c3f087db040a198c9d48e2125fe47d42ee87090be63c7478d57ffae96420cbff8e87111e578419a8205285a023415d90bd030e3b02af0d7ff1d0e223c76c82bb05725782bfed4392e96420c44588892a6a200c743888f07c616542c885932ffa3864713845930ae1734a068e4b265658cc19b91a71da6061c83857ff88063a1a739c88b0fca20ec739574b911e220c743974b2366091418f97ff021214847748ef3111a222c24985e507c61f94831883b0a12057c7668e5326563b3c76390f1296a531c9f74ef39dd2222cba597ff251a223c1d2805923663bcc743820f02120c7c122915114ee530ca8392e911060f8c561888d02be3d94a2c9389260a5574ac38acb1a825ad4a8a8e2f1eb259a498594c718b227cc8a88a772986541c9748ea322c2220c445951518322b5c5658adf17e2596ca9a87e5190e179482e8bdb18d2223c72988031d9e1c4c350868f0d2e282c9a4974d2b163a9c5c591bf0f023f44b0193031d364bfca128dc5305a3d5c3ca95929dd3100c74357ff911a5ffcba58521063e46cc12288830bca3a1c44783e311165c6c10281731e721f9472991c7237e3ba4831883b27523b0c7394ee9911e3a1c44197ff2e965c6c0b991b3048a0c7c4458f390bca394c8e3832f190e31648df915114ee530ca8392e91d4641ec5449145306e458456b958315be148482e83e317b631a45618f6528b24e1cbba960327d63d5c9788ee910ca21ac60c94c717e246da8e3c88b1d3640e4a965559ae4254b2bffc4031d0d4fbe30891ceae973a1c8d9974b27de21ac12281732bcd4fbe9f7888caa9f0cbcaa753ef863e46cc122888f1d0e5d2c29c83e32206057ca1c9519040a579c9f795c32ffe3e5409294851e5a3b4c1cb964d05fe517c99593a306920234a1595e0ae97100c743c8911d0e2194ba5578f91165c6c2f285212f1e4a62910c891105220fc84b574b910a2244446974b111620bc74386cd27b6220ca02888f23661df429c91a1207a48840b385a50b4e5164aac88912e96222c366888d23423a1c3be85a70b4a14e48e39439207d471e44788912e96222c366888d2342059c4178e8727b61df4910945923662224a1c96d11dd15566b8d85e50fca394cc2d8e2511125214718831f28ae4ac2982d45926095d2eba5888d11223a1caac91c72cb6454456191792d0649448b78acb236614e43be903d1112221418f97112cd24584bf08ad715be3d94441971b111e5214ab38ba12f424fa4b8e8c87060653a40ac937125625bdc910810103665cf44179287212a2f746cf85a51eae2e2c9f094bf2b9a3f1c9fd81d518b23554b0097432ad5471e4428e872ab2))) (q (q (ReplayFast.packedGroup 6 0x5724a7a904106ba054c71d4d6797e245b46b3907b3045445e0b29116aa83223444588832a824df42928e8702ca3beca8a88892e9646cc18f82452a725e64366877d105e5014b128dc92fce3bf4282952d25b24dec2f5960f20d617ac4458fd50b46518c417877d26fa1f94292961d20be4d6c7ce8f1b097a4d2a835d51f1f460ec4835819326b6589abccc88b236654544448245063e220c77d95392a8214947438165111a223cbcc951f2bd2595ca6382b924160cbc1cd8fa307063c9c13692d91ca6460ca9695b51fae5a9c888520b9d0e545444491b3048a3becbcc951f05760c7ca6395e91116220ca9c888f2a821494446920b171618647c682672bda3c047c48055234e3b4c7158e9b0fca149422695651116501494c906f2a76122425e94b923d5482e64397991832454456191792a825a0c9288acb20f629dc743816522de3bec445905d17e246cca8a888920c22e845ed888f22c645a47ab916d2416222c8d995151112091418f88831df654e4bcc8e87298e321c7e68fd72bd20c1ca8f82bb05723064447948522a22b0c8bc95412d064944565888d0fca41ec0b2905d20c22e84ba58bdb2e365c84ab38ecf1f3a3914aea95df074a0164a13820b1e02423c98596b104ca3d6438781951dde3524bbc4fcd911641745f88bdb2a2a2e848d9888920c2454456191792a825a0c928916f22c645a47ab916d18322b2c44687e520f6149453b88831d0e059477d97191f9a2c0454495ab228a60346b3520b9602445cad58a891ace4514c11534b88a64d2aaeacbf122a22b0c8b7916322d23d5c53b8c6915124514aea94bf2c8e3164905579991165504441974b111a4df48d995151112091418f8efb2a725e644478e8702ca45948d995151112091418f888d1116220caa0937d0a4a223ca0491970ca66134ba697071f1a472c70687812bea3b5c7275409990e22344418e8702ca5504a8a91b3111e222418f8245111641745f88bdb174241844f9968322a22b0c8bc974b26fa3beca9c979916025f1c8b48f5722da445c565907b14ee2a248a2980d24a256acc17922714161b249318be517f2598c726928923124c7c89d9859040a477c729952d26fa149441b8e9b237e5e1ca04906aa513316494451179112091418f95df00b2445c7bc8f012c9e0f34a93579991161b243f285252a8a17dc25b971b2f321794b9097190b3654fc41b93e12d4651acbdb8ef4aa833a1c4458efb111a5d2caa093372bc955068d98e87220654544448245063e223c77d954103d20594ba594d52366223c7438efb2a2a2224122954f11160c7c4419539220654640b2888d2e96551c3f2852511161b24aa285f7096e5e642f2859b27c2543cbd4959f08824d2c22985590aa214143cc952caa8f47bca4b81fd041a051c09f81251da6593cb2683cd05fe4ffc83392b51c7651541a2833f045a551aa6ad51f29aa57a4b2b82b905760cdc09295c90a723d24adf85f7208a4394833820d1c964ffc95a83911e0251547c483470ace15c471d51cb911246cc441844323965954b3f4efb88063a1ab8cc5e525b25c64a965515911a3a1ca8a81652e96222c4418efb3082200c201937f2f061b3486b882f30515e0e441974b1df66104a8a8e8702ca200c201937f0a4a1f94447978311065d2c77d98412a2a3a1c0b2880308064dfc7d6888f23660af4821964f063e420c0c6820503b95e0ebc182b9057657248ab90830bda5e5c986578391063eb444591b32086593c705831f1fae485c841952d109221042f697970ebe1d54bc151579106222c8d9831f048a54e4a96953f106e20e4a3c876f0ed21a847a091569f5b222c3a48d970d9254fa9bfc5250a0a4d742b4820923de5f9aa9fd53f11153beea8a8e8702ca220c4458efb2e96082c20191df1bde04dc9bf91b31ef2410c705888f02663eb436688451ca6500a7d6c1651f594dfe9bf95150416220c74384031bde04dc0b291df1df6217c42b886311161b2444187490fca3a1c0b2888f1ef21d04b2791191fae54b42828de51e965f9c85784410afe16043c0961aa6ff54541058e87080637bc099813702ca4dfc3f2888f1fee3de43be8facaa2b2234a8a88832e96222caa2852f2a6a176c2ec94011fa2426e84d8e20aa2b5d2c4459515266e2232a8ac88d1106222ca8a974b2a8a3a1c44791b302ca100c823824b2d5a554c93e93bf1006461c8d550479d0e220c445974b08060594aa2852f0bca223c823947d30ae478c8df8e192a82389c9cd978d2692567c77e85050f361e5cc21869d0d3e3cd476791071da638948a99422a4fb092c197840302ca082c1ce927d28325af48265857a77e615a7d6d64f1db2469c1f18fad011a0614b7653378d9a1df44178865266d5e5e4458ecf10765014bcb9652a9ab5464769951ea5d33d042b0574b9d0e100c743974b02e64ba44448525111a081444783e3111646cc44194d51f2a0c7c1228e3528fe3ce48ef92d92f254ba6441888f11165d2c743817325d257c4446820503ba4dec7298f2f0a4e4b645ed8b0122a22b0c8bc92f72b5645bc8b08f6515ae29dca618acb15be52649f58f570fca31a48d995a91106223c445974b1d0e05cc97495f1111a08140ee937b1ca63cbc29392d923661b34417926d2a5a49bcaf490831d963de4097954aab53459462c8c872b52420cbba831f048a) (ReplayFast.packedGroup 6 0x4742a89d3831b5a38c4a8996caa60f591c9835833b06637f4aa096fca7c7218c9f151d1a67a5b2e447925930260404b654db7ab4e559c03e856d0a9607ac6e84e6f898237fa8d8ce45099a37427ffc88b0e923ffca9655d38bee162443587e52ba646c29aac05526a9607653b981ca52722343f2883b0a124a4c99d85e110d619a49f094b51cde36dc8e88f591d8e53aaae9c86b097612e4ae9553d8ed654f2c10c7eb210a6082b22cad72c8a6092c10d82111155ace445888d18b23fc441d94e322fe5bfc75292b722da31e492e92bb0f2a3b3cb594f91a37e3fc44464e9f84125fc28a0cb012282536ac27d84f2931545656b9514a2832214505928522815456a8a9644a2bf2f6cc16926117b6222c913915f1d3e3e42ab9cefd1bfd4c1e6fe957d2bfa5bf2a62c88d2eb2059c0f594c4a7cf4f9c544930720f655ca73ec8870fc6194c41d88870e8e18648f357fba4c24bc491397faacd7395495c8a08a067112c81958218e8e60828fcc83b0e8e18648fc574ba7662212b55c2972d555916aca8a8914ee41ecb259572aa2b4ecc50451bb845a46ea82fc59920bd3a1607a93faa0a72e7cb2f9052a03f3864ab14dcfa4ae373a8a7d4992cbd45c68b8917f229e407c79d4dcf98f6373c8a6518f98b2495ab3ccbdb2f7a2fe4b3c501fa29a407c62c918ea2ab39648aa543da87a4552b82d705287942fe62c90beab2f2fc4acb5541a44e57f482e9540ab2f565cafe8bf91d094da69e39368acf32f6cb3c56859f7a388ab44d2272df94da67269368a0a72e7c44490532d125a1493056fda2624f1cc0c552b859a2f7280dd01b2a556066a719345303159e6b3c8d992df95ef65cf97bcb033452c8b69818acf32f6c445938d2cf25bf65cf96fd111154a641d888caff74f1ca71917f2dfe3a9495b916d202e559cbfd92569d0f3a1c442554197ba55f2c1cd25b30715ca66e497291c494e167e893849bfb2fc46fe509bad92369a9c2d38521355636a5f9647244e45dc8bd96ff1d4a4adc8b694e3278e598c60c8bf910d655f4580958ca17f538c8b65369ab8245fcb7f8f3b256e4da480b51059a264412844c3a3040e4222683cd011a0d5c16aca97e52e09453e640914ea02f320480b501f9902407a8d9cc7f229d45b663f9016a2e3317c63656ff990e5bfa8a5cc87229537f66fe91709eaf3d5c8b85689ad1245b2829cdfd22d9560eac19052ab2f565c5f34dd19ba2220ac2ed85d11213bee8b090909d0f3a1c77d91b3111e0acc85f51b3a3663a1c77d95412a52223444495412a2a3bec74391b30efa200c936964526ce3fc2aa0c4031d0d5456a8a8efb1d0e223c0b29650aa2b100c7434efb911a3a1c4458efb2a2a222418f91b3048a440c44195392a825d2c2f685251ce5440e36494c6ae97222cba5951511125504881966b2366220c7438efb111e0c7c12295391cfa45ac44691b3048a546481592832a3e0aecae4566ba66e2232881d1b3111e3a1ca8a8efb22065d2caa0888311163bec8d9951511123a1cb35831f048a54e4a63888d1106178c445849310765a34834952d2f6a3b72834c88b107641a2b35d5412e9659ac44155419df65454444974b11163a1c44791b311062234aa091970d9a4cdc431882f10a650140b295e9063e0914a9c9043060e58941d882b905763de4ae485251b925f9c77e85052a5a4b649bd85eb23be06640c98209041a5ac47228f011f3a3e249ad8560a32f45445619179111a3bec445905d17e246cca8a888920c22e845ed8e87111e220c18f8245232e3064b4191972366545444482451df63a1c0b295e6ad0729dcb41852520f61f94565925122de1d6c2269565222e22343f2852511061134ab2888b0eb65504ba5885910c25514b8d85e51e225a547c0966f2a7e5a04a5c88371e821afcba651179602445c0b2951f2bd25f1cad58a890576099c1379169228a3c047ab980d00aa45b48d391c7254655ec643839b1f460e0a8e3ca8920f629dc56189f31106471cc2c8a0b2275471e44691c7110545be8a88ac322f25a0c9288acb14ee30648d99515111209148b7888b20ba41845d08bdb1d0e223c5c5916322d23d5c6b38b8b22a22b0c8bc968324a22b2c83d8c19236654544448245063e223ca42888d111641748308ba117b63a1c441971b2ace0594a8f95e92a72531cb2b82b905765c647eb95df2baa321c197839b1f465ab4888838307be3f0413691832b69359e580911702ca56ac5449657228a359c643832f07363e8cb5683831aba43646f755df82ca2224122831f2bbe016410592f31e02411413295272196469cb175695a36654544448efb1d0e0af41229694a32f46cca8a888f2a82223477d974b1d0e220c435885710be24a439c81650a4a440c8cb9165190e222c82e8bf12a8221ac58089f322a22b0c8bc91b3111e3a1ca8a8efb222e4f9c92895ab17422f6c544910314ee4514565907b2bd658d4c17922711124184be391691eae45b4292885f10ae1b244418749111a498c5f28bf92cc639349449189263e402c41b8a0b2c623e1474d91bf2f0d402e83d8a77111a2b0c4f98883280a58946e497e70a0a402cafd51978fca222c3648749232e6134226974d2aca39a4a9f8ecf1bee3caa881c16511120914881949723de546409281fd041a3b4cb26964f05fe0f3495a93ff20ce51541c8822d0456)) (q (ReplayFast.packedGroup 6 0x3ea481c963f1ebe24743388dff26f64f3c68d974eae1f3b1482f865318d25c3c95e505f910e0c2476293671daa417c4468509111e4e7444883e302e63b5444390611d8a2fc46958a771d425f24292907b1512197c33486670e761cd47638fff273a224475d888e9fff222c5ed8fff20ba20ec4fa982d0bc24a4ca5a8dd51b1a1e048d7505f9f8e22129ceced5110e0c247629367111e22343be8831273a475c969905f24ae0f8c0b9877d0fca3b549b385250cbe218ca2b8f2d1109495e7e38884a0bf3b149b38ed5110e0c24446852520be4f8c7e388849d9b14243f285251d99417e418877d0fca3b54bb68ec50a4a548c3e587c32e1e165c82f4ec59d8a495c3f59085111e48141f181731daa22342849255111654a430c8fa9293a6084c1f90991db23f4489e93432cb9495675d888e9d8b495c3f592051d8a149492a87eb1daa2234b6094ef0c2a503c89e94faa4af221c76a92572dbe222c44687e5240a223c1f181730a1236dc82e8bdb1daa221c83083091d8a2fc46958a771d425f24292907b15123ffc4fa941b0a121f94445852510065d9cbd6541bb05a178443590fd2836434c68c5257afa62212c16cba11716221cc089661228a60dc9818eeb18b231a44478ad71602609cc16922722ee4984abe8bf92cc6538c8bf96ff1d4a4adc8b6901718ee31e492b929b06ce3a4491691892cd64c7a6dbcec51daa221c292888d2192218cbe98884adbf3b54447920507c605cc7628525281e223477c96df10c63aea902cec518d248146db92bd912234ac7aa8ba10fd642147be8c1914ee3a84be48a892cc22b5c5f88ed50a4a41ec4468c5930764af43be8b0113ea5a2c73595ab228a2f74bf098271dd64bc4b9c9131244e4f1ca71917f22963a948a6916d202e559c92b9847271a2fe4abe92612b022e2472a97d3141136de9028ed5110e5f4c4424ecdaace3b346db52059122149476293e311193b1676a888f1d8a223c902817307c60cbc76397ef2fc634647eb98209d8b5c3c0b983e3065e503c44590391d8a52843f59085307e3d7cbe082bb05724bb49e791e0a943223c19783e302e6095ca50839b211214944439175243a5d5468c82bb05724bb444693cf2ff254dc3f285091f8243f46bc9813268209f49a7570f82b25c3c3f590851daa2244b96888b26be20d448e96c1911a1424b60572d84ae5cb468382b125da2234c1d93fcaa6f079ca9b570f9daa221cbe98884afdf3b5412b94c5060a5fbc4424ec7911e0cbc1f181731daa1494443830922ea5f8c76d8d1905760ae4976888d279e1f942848fff21fa434a8bac88f22ea095c7635175911620d4443832f07c605cc12b8525111a45d43f285090efa0a4cb60970f2e2e475ca89916b279e04ec09e92ed1da64892a62c88b106a6082902c89110c62234c1d9205298945d644383090a4a22343f285092d82475c73a917506de4f3c87e4d979b2e0c24a7682f5057a382ca3c5599a3ae566276aced5247e221276aced51a56149444488032d665fcc873888f226e3b3c75d983526ce197c331865d1f9e3fbc17a955b057a382c90b94791e56212442092071c4a594c34984912f5e15bc446850910763e746f585acb06b2234444888f306a439cb598ed5226e3aec69588031f221494bf98ecf0fca20ec84882bd20ca22140f58165239e126487c84912cda03547ce9779099650a28e7ce250c2e5014a5591cf1ba216ac98650919112200cc1a888f21ce3b547c8943d82e63b62bd6c6c910765eb4acf51379daa439c4478ebb11153b56b5990e7306a222469588450a4a200cbf98ed511161b3476792172cda382c7ac85b50b6e44dab59c88d21ce2224b598fef057a19245c588870cbe30647e78d2b14ee3a84be48a892cc250f483d8a0b2c9660dc8b0909117e2223cc1a8fe923da222c82e8bdb1dd605cc44282052fe24a141f18ad7173e14943f285091ce636b487e89f51d1e457c9e38e4d18b231a45cf85252ff646fc8699110ad6734ac53b8ea12f922a24b30943d20f6282cb25983722c242445f88889111e60d48738fe923da222c82e8bdb1dd605cca948885040a5fc49428ad718d2200c7c89039111a222c82e8bdb1a562224401852520f629dc54487e50a12567c6d697ad183239cc4fa8e8f308a489c9e38e4d2d6539ce292930d09a639cabd6c88b1d9e1cdc76897ad09224b027f4c885306a2224446965b257147b640191ed1fd23e42bb3d7671d3e36b276acfe91fe62232873d835110a223444488912cb64ae28c7d14d231e405a6bbd261306560d609e813b111e60d46bb83811112439c444813b027a35dc1c08ed524da2232873c88721ce50ec936888c9aef22441c08d771c024edc75c888a9c030e041b78c691d7238026bbc88721ce22244488381027604f4984926d1119439e444864921ce200c445935f106a1b3483e8d771c164862700c88b20ba224441a8d2b14ee3a84be48a892cc22b5c9eb830917e22e7c444852520f6223462c877d30761f94936968b273a3804580951518322e2c8eb95ab309e457c9e68e652122414c8bb93c71cae538cb93920f22fe27d46c9956725ca46cc8a097ed2cf2373a75cc891027604f44448eb924da2232c1ac89102e660d2763c3052fde22127ffc88b0d9220ec28485ed1ffd4f4691393d12a815b8675b96e0a3a34d4c92c5225a44a) (ReplayFast.packedGroup 6 0x2dc7259603255a4e948ef978f2e425c642698b8b1d9e151ca55879b18d25feab85c2b9057648fc97992ed08060594184807b040a3b94bca831f1112200c44697a126b15e5629382bb05720bd443597951c8a17dc29382b3057a5c2c3f2888caf2b5e541f18185111a37ccae18d1f2a795e569ac888d24da5e84a4293e92de954f6b118888a75f200c80697f3275d5c2e44582f52e16200c80697f3212e54f4bca8ed0ae17222c44494852dea3ac49f48f0126ba3e242b0856d1d9e425c7ce888ca12f1cdc39a87d0a47f100c91f4fb9861207ac7dc4fcba10e0c6c7e54fb99f7243f405957039cae1334b525523893259b4bbc8fd7111a5994914532991222114994509da13a2242ab1d5a701be4d1a84ec8452139407e448882f203e558c2d386db2a455cce446973310c63fcc0f580812e062114a77877d110e425c0b3970b300e511471394631e11425eb99877d10c63fcc0f580812e06211498b8fd70dbe425ab99c8852e662114446877d25725c7e7f981eb0102102cbef971f0dd25aa4a7281672fa95cce422859f1d0e3fcc04081eb10ca5ccc0ac9316a88b020498b975f248251147ed9488a5a33fcc74356c1910e2e2c830981122d1463e9e38bf91c9a4e348a556fd9eae5bf28a5d5c122fe452c8c78ea49ab33454688981998b2569cc0c5297a52e0c146ac888aa4633fcc0b09326aa63221ca9892309ab3223444386192ccd426e56197e522f256549288a8914ee41ecb25909aa5d721948d05451a9863af47f98ac2aeb34a345444e71860a4402a7fc53f29fd48264458305241153dec1794f72c8d6076544981caf630844c00555189365542b3bca7715124512b31d66317e22fe2b44ceeb2d11582eb059677066e3b6279dd6ff22da4adc752cea508163cea990c1fd2641484e80d92132af93fce7f997b10806101c205888d112239c4bac86570ca251427f9d7b1080622447f986cd110e4bac1228d591fe6221410281ef2f62100c448883508162234b6092d120da475c0b395a3028e077a975c8891ab207bcbd88403080e102c44292eb111935666ac8ff318d22fc4505937526625afc5d0888720c22e2cbd8840311224f5c205929f1a562a2453b8ea120f65dacb30964b306e4c0ca5f8525080e223462c8ee73076569c60c8b012c8a4984c1956bfaf62100c448840b080e200c73c888c9ab35ec420584070806224444488031cf222327f9c88f111622147f98d592d7e22326acd7b108062244446877d1062221c18481ef008a35641228fe5063e0ff41fa840708164dc4c1d975925d64e7ca72816720825cf40808e5d040a4cac0ef81bb037e4db495a9790ad7f221cbd8840311223fcc1228885063e4dc4184888b2d7e4b4c6958a8914165c14aca8a772c9641ecac1852520c24f5c5c58c69080e102cc1d8e7927c63b349d88b0110063064c1b964517422fc498194bf18b235da975c89130761df4bac81670b2e1664975959a9fe75ec420188910816101c44488031cf22232a0bc88b1d9e389496f8e351d924ddabd8d7b103de505c7f982b9057658644424ff3911e22347f995e524060c24443940f227a222c41d97c1282e05cc91a86cd0d9624ac81c91e71e3e3ea4713922ea46b503c445888d10763fccaf292030612221ca0b9235287a46fc7d492490a02476291ac309110e223430c87e30efa48d4a8491d8abcb503ca0b97b103de5794bb094bcabcb3fcc44398031109503e4478ff3282e503caf2830510d622341f181731df25f7c9cc8884a97b222c44694ef2979479e44687e30c3220eca1e91bf1f52469c8f385012b1152f644694bd10761b248fc91b5111e3914a1e963d237e39f2af2d7b1282e57944425417a82e60ec4465417a57222128a6ceeb244e4f1c72694e320f64d94c13914c9fe75ec47f9941705720aec9b681ef2add505e44494171fe65ec40f788852bf2534c09281291fda52cc4438eb511193fb64359699111955beafc88849d6b074c095853910065f2c75a956ea82f3fccbd895e511095f2e78997cb0a7e505abe5c77d10063c4cbe58fec9fe72224bd8880311222234c1d97cb282e14fc3be9817110e01147f9514da2964984752957d229a2fe4a4a90169fe722343be87e51fe64fd40a39598af635ec40b9931d282a5fc4729888caf635054446983b2f613b9e44888630efa3b9c864531da63a222cae987eb210a45d47628ed5111a5524284913d0c3220ecafb94fb213260fc7e88e052972111485297d31109574e8ba8ed5110e5f4c4425175910a3b148ba888d2ba64ae298ecec51daa4c747629281111e22349418ebaa63b503c98e8891276a20c44465281a2ea149444893e3111945d676a825722ea1fac8429281298a222cc108885063e531c83e8f5f10762232c10c88b304220ec44654c5911e531475d9280a98b45d43f590851daa095ca628ed5250245d4bf7940ea98b53149af92971f8e2212940ced51d8a2244bb6858f250220c44465175911e221c76a8ec522ea54a4445905f065e0c2429294a102e60f8ca1e86c91a320aec15c92ed279e22349868e731cae434aa94ced51d8a3aec82f5175a2ea417e448858f2eda4a04418888c9d8b3b544478ec520be1fac84286532a523b1482f86530fd6421476a970f281e222c9af8835123a5b02a94c89102e6503c44595291d9e60fca5c8e2b09fa)))) (q (q (q (ReplayFast.packedGroup 6 0x172c2ed85d90a4e1fac401929d237e3d5432482b31116373415e816503d64d648068fd7111a186483a8e532a6244aca0b507590063c1483a9228aa5b3fcc56182b9057648fc9798a891cb24db453b8ea120f65dac928852725da0acc445905d17e22f6c0b284032a5a46fc1dd83b5111e31a44468c590fca346c401956d29ba3fdc5c58c192fa660445cf946d0612100c91f82bb2a5a35848df82b925da22343f292f31a36537417a8e0b10063e442938ff70566222c15e944b26ba5fcc6cb8ecf242e389479586930aba14442d882051c323b942ed912aa8db2b5c89f8f6525723af48b485d31d5a3baca3691312ff6580c505981c9a3754b4447888d06123fcc0f5923f1a9a3b4c68d94691a3e0aec6b083af237e0ae497682bd056605942018889063e57a478095011d624fa498b900d2142391498591a31fe60594a9683af03d62224184923f1a9a3b4c68d94690576358468f888f063e3c0475893171c8a38cc44694852b4e418420195e907760ae49b6852725e64bb4159888b250a3b3c8da97a6a3473cac3998f9caa5b223c0f58403239a2234a9691a305720aec91f92ed10d60bb417597950a4e3fcc0b281eb0fca5a644448fb923460ae415d923f25da21acb4c888926da1f940e797950566222c15e84031fae0f3c1d6980125ae1d24b8d95589f73064c77e8d471f723b4c0668d1f2c4554b68d182b9057648fc976886b039e5e549b682b311160af47f9816503d6100c7199317111a3f5c1e783ad2d322224c0092d70e925c6ca9652d783d64b5c96a8d4b23a1468ebca83091fe60ae415d923f0a4e4bb4159888b02ca07ac20197d31112468c98b900d111a459c7139187270a55147d592d69c4f100c0f591cca347100c0f591cd23465e5471382b9057648fc97992ed08064db42938bf105662234be988890612222c0f59535230e4e1462c97d318320c247f98ac31512396453b8ea120f65dac9289155111641745ed81eb15ae5b447b28ebd1f6e59dc7568d111e163becad396031dd661148989227278e4d14b7f8ea5256e45b463494e2a30f200c33191870bb6567a8c3c66308b2461c6e88e8aa0eb176c83a51a3880607ac8e697951c4e0ae415d923f25e64bb420197d31112200c184936d0a4e0acc44582bd03d64d641d691a31fe607ac0b282b905760acc445923f2f2a389c9ac83ad079e3f5c0e792f308065f4c444880306124db429382bd1c160c8444687e51d1a149c0f58efd1a8e060c7dc92d7016e55149d14e8d83363a34445971b2e425014a329729099606e424b96729d1b4b5c96a8dd11a9602dc9a995651d1a3ec498597f32a49468e17a888d26ce4b34acf8d4b0ba617642ed85cb234651b489594251ca63894a248e351f6d389e15c82bb247e4bb420197d31112200c184936d0a4e0acc4458ff302ca07ac1d88193262e3bf46a38ed3259a4b5c7138d1b05ea51a40598fb7017638d477291df28863cc42a6881925f2607c7335795a47e0ae415d852725e64bb4159888b057a059420197951c6640344468d51105e2114b0e97d31112200cbf99551246535462018ff305720aec91f92f302ca5e54806944b1a1e01ec44695a726da4bb43f28e331c8a0c2429382b311160af49428d510566222cbca8e33247e0ae415d936d0a4e4bcc97688031fe6059480697f31d9e100c7a4888d1586425c159888b2f2a38cc91f82b90576149c979880302ca4034bf98ecf06120af420193670cbe554c17a8e0b064251b4719816503d6485c795973d2ef24c2c34983cf030a15842ae857126264c8480e509790061f9415982bd1c8a3e7484b97d3173e30649ac8e451f3a200cacf8e1718d2343c03d95a728da437c7198a891cb229dc750907b2ed64944445905d17e22f6c7eb83ad25be52ac62c94591716185cc088e25093259b4424884128ce56f4a3b92e8a8cf45a4775913122f65bfc75292b722da538c9e392272c8e52fc75696772d913546444831f048a57a483097a7236a3b3c7ce90970e664fa4795930b1aa2519c85083ad1a3e3e2c0798ed2ac3b1df4431961d219146d64358c69174222245618a891cb229dc750907b2ed64944159888b20ba2fc45ed82bd2e3646d44fa8b8b2d82451477596c91b4e52fcb239227141656cc930957d2cc639348bd96ff1d4a42fc95b57a7880607ac8e651b58fca40cc8da87992f4d40361f19458af2b07ac20191cd05720aec91f92ed2f2a0914444824d05ce4d9c806965b1119403691f81cf05720aec97992ed1112200c5cf8ff300f651c47228ac3151239649b68a771d4241ecbb5925122aa149c159888b20ba2fc45ed82bd02ca100cb8585f7201a5fcc7678a0b2c96426cb648efb1dd63e1cb36977918d23f5c0c2888d18b252ac96f8aeb2b3e3fc43ca8b8b18f256327c3cf5909323e1c83b570b85760ae41f19359030a37cabcacff300f651c41848ac305720aec91f92f3151239649b68a771d4241ecbb5925122aa149c97682b3111641745f88bdb057a059420182051dca5e54175831f06420c6c60c8889173e200cb858fd707620f3c1d68185111a316457587e52cee5b246d38efb1dd644c4956880300f63914445905d17e22f6c0f585f7201a5fcc76794ab25be31a48eb8b8b297e591c91393c729c64d94b7f8ea5256e45b49a395a71a664c82956cad71be64e8c0d58f0b1a36) (ReplayFast.packedGroup 6 0x100c2928d99110e600c4448fef111a200cacf81eb10d64732b0acd9902ca100cb0a910f1db6223ab0ad6152cfa221c44687f31b323fcc0f58403111648241e883052e8a0204baf943b23ae438444490051ad23b24738510facfa221c6cc84031dfe1b34446882f2cfa221c88786192c2a1fcc6cc816503d6100cb699191233e0c04182830d1f2e5b6c94b906520de4f2c957924d1c6614148cd94732e064354997888f1c52034476498052f7e46128c8c8870c321fcc8c882f2a30b461411490c2ac2b366412f9615230959f61258d9908060c2417d831b0642382cb3e9803111a05940f593872f16100c0b28d9927e2223c19791532cfa5e6cc0188892896149475d8d9908062234b3e980324da222275dcebb275e222abc5d615230a0cecbc5979b1c8a3fccb0a918506760594bc5908d2cfa5e6ca698889227207ac1c2927728be58ec44781652da240349d1942b1eb2388c7a38e2f21a25ca43a496249c8b223cb68900d1db650ac7db8e231c8a3e8473290d10e923e7a9c3c53f0a42529a6cccd99270e52bc1028dcd111254b491f81eb080622346b08ff303d60af4159888b05720aec91f92ed2a5a100c95c888d20fa221c329926910d6223c72d8e9aa0fb221c30c8dcd11120c7c0b2907d2b9e37344448403299a0c341598bdb17e2222c82e8ff315860ae415d923f25e62a2472c936d14ee3a8483d976b24a24554a968b8922c636647b28ad71d7a3ab4bf08eeb1832221c18f907d111a1864a578ba125724bb43f58527057a223c1f197b126d221842e588591ca63e0487b8f711c8a3f5c9d095a52fba347a9b4c88b20ba2a2472c8a771d4241ecbb592511d7a3ab4a5f8bdb2c8e489c6349369271a2fe4abe92612eea580a9c3cff302ca4e1c1d694469ac30acc44582bb26ce0b8c6b08d21248a5b4c9a0888f07c65ec49ac970b079e4d4c88055cf9116573ca38871d249a43dc7eb96f09a3f347c78054af8566222c6e682b9057648fc9b6952d08064ae4444831f25da221c3f5852710ca5aec44694ef0c321df441792492f425f7ca5788011bd24d6a6ccc2b31116100c6cc92b9266e22326ccc88d0566222ca9688870c3236642018ff305720aec91f92f3289637345d08ac3151239649b68a771d4241ecbb5925122aa2e248b192ed0fd6149c82e8bf117b607ac4478c6930923164a278889063e2e845618a891cb229dc750907b2ed649448aa8b8922c6221c3f58d951b3a38cc92e926b2aca5ca47c48e572d4a4514ae797852d92369c77594bf2c8e489c8bb917b2dfe3a9495b916d29c64f1c60c82ed0ca639848c9544fa89e45a477592bb2066112c3d08c792ea2282c84d5751a97e591c913917722f65bfc75292b722da538c9e3975118314aee1598bdb17e2222c82e8ba115862a2472c8a771d4241ecbb5925122aa2e248b1944f22d23bac44387eb057a4aec76791b1183244c48bd96ff1d4a4adc8b694e3278e489cb2394bf1416426aba8c6532ea146c644386532361612663482b3111654b44438d9908060ae415d923f25e6512c6e6888917424db45c492ed0a4e2fc415e81eb24d230647f98a89309252fc44586190fd607ac62c8d93289e612c8f85849958629dc750907b2ed661248a296c8b0932b0c72c8a771d4241ecbb592511b4d49a644386190fd60b943299191a32249a4ba8584b8fd6612cc2495cf289e5ca403d80cd26ba1efc86a4d939fe62b0c5448e5914ee3a8483d976b24a245548b187eb111641745ed91691dd644c4b2392271b264f1c77e94e3206645fc95d8f3a9b272f6c445905d1fe62b0c5448e5914ee3a8483d976b24a245548b191691dd6489c8bb93c729c645fcb7f8ea5256e45b4b9f961e9b33100c91f8dcd11120c7ca9688870a4e0acc44582bd03d636646c98d9b1de24d9c32b865120fa223430c8f8f270a4732778c2b311161c747188d991b9a222418f8ba11fe62b0c15c82bb247e4bcc5448e5926da29dc750907b2ed649448aa952d1712458c97688870fd641745f88bdb057a05940f58403111e31a477893e91da65cf4422888d18b25b4c8a296c91b4e5f84a5f8eeb2362306489892df1c8a435406795a722f65bfc75292b722da538c9e392272c8e4a947f5967b16024c5c0e798011d054b7e44592df1f3a3f5c83e8d612ef13bc624c82b311161c746cd8d932896221c3f58527057a1f4c77887d11f223d2472b84452e9e1c449648e1b1be23a043168e8920261e4473f85610aba15ac2b785111c4236cc242966529163e727a4c88f1e921264159888b0e3a366c44488870fd60af48ff8e09111e0c7c44382b311160aec15e8fd7079e0eb4beb92df20fa39149bb924501a2034c6a58d4720ce49640cd8d651ab53826bbc871125921ce47048df11d0240543ba8e1b230146c644588870c320b943a39751236243da769c88f0566222c444831f057a4b249858ed31a9a352c1f1910c9da7222415d8ed3248a347c850548b8ea6522aba7c88b2ef23f5c44686192e9d373615c82bb247e4bb4a9688870fd6149c97982b311160af40b281eb0806200c6e6929d0c9246fc782944b26ba3b3c900952309321164222966d238a1584bbc8849108215ac7fe97d6a403222c6e68ecf110e19243f592011dbe188430991ff220e395cba7879311193c16447952d110e0ae415d923f25da4db478284032572)) (q (ReplayFast.packedGroup 6 0x5fac6ba81f31a6e539c69b91ad1006413c6989684a9cf2224a7397091c4544a68948e1f044243343f2962d29f1539e0408887008a0c44bf594e701c60e4499952cd9d0e222c0408887062201142058d991ad25fac094812526123adc966926723e644a405b88849adb221c44582231ada5e02b4bcfd72d2d3c2eb01907b1e154d564468eed9dda4d54743910b111221aca5691ad1c0614bcb8e87e51b96199c39d95211fae54340ac819726623e4a776c88d295a345468b8d1126aa3a1c447910b111221ac297971d0fca493c77686690cce1cec98d88872a420c2495882eb286d380e0f58e86a6ab3a1c44693551116542c4358e032216223c6c188872e2a4ee4b9e94b0a6ab3a1c88588891b06221c44281eb080e4d54890976eae2b5c5444654b182ce22241cd8257110a4cc47964d839b063a1c43586530fd62234a5694b11c064fccb9b979f2d764ee49e986192db61d9c70894ad10d614bcaa188010ca6514c7438fa128de38747a0984d287e4b6aa58c86b1d0e360c297888d295a550c400865328a61fac445964f244252c4a378d7f0e9a5d2c71f4d7f9e825dcc96d543f83d63742b64ca771d425f2483d8a89228a5b24a1f510ba4da223275fc1eb1d7d34fe69f910a9b0336046bf8d849d0b05847f98e84a60f36649834d639ac6221294bc309252d558eab18e86a6c74d8c743500f9c96403a687cd0f1a19570e09595c2a86f5434a1b8890a77b392c9de4e799cf222428e4c3e3239222429e2c3e3278950be1e8942f11215fae0f580b2a7cf0c147435329a1d24ca2b99ce872e662242c1cd83927cd353e6a797eaaa1735a4a8553519fe64d42909d2132f795cfe7f9973eae133fccb84562d9fe6050c9b6819b04425ac485a51519fe62b0c8a89178ac534944be39628a20b5f4c4434e8583d23a126a7c2bd30114bb697697f69fe73fcc74351ad9fe63a1a904d2091121466e3668890a19343244485737ae6e2242b8fd71f11214ef69de8890a7fb4ff44484e4b908a2242975d2eb112153fea7f88909aa71b344484f459e8a2242a77d4ef11213db63668890a4db49b4448571dae3a2242827d04f1121596eb2d88909ddb3bb44484fa19f42224299cd33911215eeebdd8890af3f5e7c4485789af122242bd0d7a111215db6bb68890a14f429c448573bae762242996c6cd11215b96b728890ad775aec4484e6d9cda22429eed3dd11215436a868890aa2354444485371a6e22242789cf1311215186a308890a8c7518c44853f3a7e62242967d2cf1121491e9238890a25b44b44484e3f9c7e22427bdcf7b11213cce7998890adc3169c4484e038daa2242a56c77d11215d2e4158890a8ab1694448557997e24174abc4fd3adea34366868d111fa534fe98b8d3e9ac7358c7ae4d3d9c5e15b47118e631dfa34f2985d36726161a54a2a5617ac2e22142eb93b29e6f3cdc44856179b32585c448873d2e961cfca568741110a4ecc25d960d1c06095c0f5840722425b84a824e039122221c7018888adc33414b70574b89725d2ab0bc88f2c2e366444888450612092cb9e873d0e8222149d984b9097612dc9968f6d1aa6222cb068e4b0442088c4468f93233646b47e48d4f220a3f14b164e4b9aa6222c7b68309110a585c6cc8891108a4ecc25b84bb09724bec725824b2e7a1cf43a09093110a585c6cc8891108a5b42849c88d233646b48498fc92f46438c17782b123560e141c48d4f05b64c446d851ab86124ecc25b932d097612e4448824b0e7e1d048d593e9070604f47e2926d2ded58b6b168e1ea6234c440f890369a9f4cb47118d4f02023f1409e9009219e02e405a95869aa722146cc93b3097612e439e87411aa622327b6c8851b324ecc25d84b90e7a1d04040888b1aa62232725d6171b322244422973d0e7a1d048df90931fae2234417950d111e221444591bf11220c2412593b32c1a12dc9ec90cf027a00ec8049561019a02d405c88892b0e392c0808f6d264a350c99d96c50c1e42d2996c0cf2659585e6cc873d0e8242544464d83a87222126c2cd851b06585a904c1670b3e5162870cd0d1a263454a0e532991221df4994525b910a282c942925aa19304d409b90c8a5c32e844448bdd11162e2ca5f96472d12301481282c925a534b66968d3101654ff6205886527f9444e88992e09ad3218c4485437a86e35a4bd157b9910e3f94111828d2f7135ee44583d5032e35ec870564f8dbe22426b1cd631d914b760d992c4ab8714fcae14d3fa1c234a469f92dc9b33221474384031fe607ac0b28d99111a593c445920907a2501c18280812ebe475c8708efd1a7e35a4b778fb71d92221c77087e51dfe4eec77b972309aa529c293977eac9f593c6cc910f00ea4492b27d64f110e2234b0a84031b32600c3f288891fde200c0b285250fa63d0c44791bf1db1593e0b28403111a366444797372c9e3f5c92491bf1db15cdeb9b888ca21f443c446961502ca100c2928d991dfe223c9ea95d7237e3b62aebc4031b322234887961502ca149477f888f27aa593c7eb95d70c321f8cc0b97071112600c18f96f32cce440c12c8253234e46a29eac6190fc620bc366877d29de5b6cc0b93d4abaf22343f18ff302ca100ca0395d72ca1443e201888f1b32221c88794ed2c2a1494c0188891fde2234401959f239a2194b0551cd880607ac8e6510fac2a) (ReplayFast.packedGroup 6 0x3d16a548d991fe63a1c4458525295a1f947058f4511125f7c6a2936704b2094cb72971d08165dc40f5924103ba57cc6a393c09a8b222cb8387e51b3252b4a548e0b1e8a2224bef97331c963a1c7f980810a4a4f9c6e58fd9263607ac4478d2d05ea353c1fe83f51eee4c040ac88871fae5444a4692b11dfa5ac468a8d451a7634d40e1938f2efa444c73197eb1a7a475c13585712e5e4ce2befc88b0fca3664a5694a91c163d147f9852527ce3a1cbef89f51d3a372c17c82f526360564c0482b50562223c4448e0b010207ac1fe83f51a5a3e94a46973d110a0814a2c8df300aa358abefcd991d0e5f7c20590e925722212befc88511165c1c6cc94a91832382c3f294ad1e8a29dc56b8e8728a22224bef93e705ea2fc444796d1250a0fd41fe81eb1fb2353c6348ff302b2149498d8f651d422b0c8bc92f71d5a45648b097e117ba282c9988ea71f4a569cb01948d25e24e4462c96fc9d3b3a1cb838d9929523fcc53b8ea1158645e497b8ad711161f94a568f451742222460c9159010214945ee936704b2091412996e52e3a221c5c48fc508162c04634844d1d3a4b1c95c95f303d656acab28a892f9228245f88fab2fc252fcbb2967b2c963af462c92a5229934b60f58d2d1e02349469197ea9f4b22247c997dd1f493cce6cc840b21d258a27a2c5251fee3d149b38dcb88163d4aa54cd992952222ca5687e51ad23f6433385251b963ccc0b38e8726ce223ca778887263649b47f9873b2162344468b8d152dea2212858d0b1290a2212858c1eb1f265234b9e8f2d11093c5678a90b0a9533a1c6cc81eb295a5c1c3f28d691fb24d9c44794ef110e149498d8dcb295249b44458ff301024f9ca318eed1cc6154ca309741201e370c0ac8fc9212a5444b9e94c31a223cb444254c383d64c5c0cb94c31aae3b2444254c3a83a0104bf54eed9d0e36646b487e50a4a52b46e5946329de221c44580811d7e5c1c29287e52aca2f746cc926d111253bc443906117422e2c8288eed160229dc7508ff3158645e4a6192512b5652fcb238e872d8252b4a548c691ad23f646e5907b0a9615b42ad8553151251848a2900f304e56ec9309213263e37f4afe918b1efa565c726914b1d222fc48c4546383d652b477e84ff1b860564a8850519b3252b43f2905108163f6439f97070a4a3664a5687e520a2102c7fb888b1fb24d9c7438889235a29dc7508ac322f2518c97b91591eca2b5c73c97750982130c96d855b2f923af475691612fc2200426290a71cde13fc6d192211e8238e477e808117e23064634888f27ce07ac0ac935107fa0fd4b9f92c52a22064ca2f81b326f23c8462c8fe71b815dd66cc90510816222ca5697070fca3f649b38e870a4a3fdc44491ad28c63d9453b8ea1158645e497b8ad722b202045f88c1918d24f9c5ee94511d5a4584bf097751dfa13fc0f5815926a20ff41fa973f1a524b14a8881932b4e06cc9bc8f2118b237066e08f0325c15dd67438f65295a1f94bba85d71e4207ac6e89572aeeb29dc7439451235a2b0c29294ad0fca3fdc5d08c691cf22c040f594991ba24bc4ab2854b1eae15b42ad8f7d2eea536aa31ce8711163664828840b295a5c1c3f28fd926ce14947fb8889235a0204447931b27ce518cb998da326023ddc0f581591fae221ca888efd1cde34a469f938f05d24ac2737c4c31cdd403e6b48667201d536ea6d92272b02484c8c750519b32414444597071b323a1c04093e7295a1f949b3916921d2596c2eb88891e42488c0f58dd12ae545a674392b911094146b8e9628aae705642e495732a2158a674392b911095f1ebe3962920a245a2b83cd99111a5c1c20593271d0e222c6b4921523e623a496688891d0e3664be58890ae0f3a1c445888d295a4c9c96697072fb22212ad0d4ad0fc656842ea8f8d1e6d361e6c68d87201d4c9e445888d264e059c9fe92cd295a1f8c7de95a11e6e17547bd4fbda64e059c4458e87111a3fcc0f98fbd1eca4ff49668c5901022b0ca568bdd1602454481694ff2b5e4bd47718a0903f635f49f394ef2e0e565460c93670c92194432b92512c520fd44448ba11e6656ac5f88ad71d7a5264c178eb7259a222c4468ff3264e059c9fe94ad29fe56bcb83864917422c048a88ac31d0e4bd4504959524a256ac5ee8f650cae19447998ad71d7a5264c1794ef17e222240f9902d05d20fd4b148c1927ce3b8c6be81fb1f663164040919501ea3a1415f94d1111e31a4bee8c052d125ecc9b190dc9d6f3adc01c928b016640944478c692ac65a22a7fc12502523ada816ce8703b240b4a7f812929de57ba9fece87081643a49fe902d02523ada993c88b259a22347f994ad264e5da4b8386491112222c44682b1056a6024a568e8702b24db49fe8fc924623adc9488884aed33a1c20590e92ed14c9e15898091d0e3adc7e29327285e102c874902ca59b3a1c0ac92cd1b324ff444697091112200c73c570991163a1c443804503e65c247f28884aefb222c0408e4b260252347eb977c9fcb02044438311048a3f94c075709ae12222a966cd9911164b3481e8e87111a570cb848887008a0c440f9808101663a1c44694ad110e011418888892f723b24442503d824a04a4966853f1d0e46b40f9888b0102221c18880451d6e2234a56903d29da35b417c81d107fa0fd46bd91291d0e020444380450622))) (q (q (ReplayFast.packedGroup 6 0x5d5c98493e91cf22232babd3090cbe22241cd888ea613197c9848653110d4c267438309111e223433493092eae199cc2e888926ce05649f08293051a3e4ca46973d1e5a22129f0ce87111a4c249f086690cce194c44493671fe605640f587e52fee3a1c44687e5111e617444481592ea64ee49e9973d1bbe475c9698f2d11095fde4458f4501025fdcace8e752166475c0208f932d2e065abfbce8726aa05641b797f6a6133a1c18493091b0e4d9c0ac888928860a4c1468f93111a5234b9e888f1e5a2212a21d3091b0e194c33493671d0e4d540f5888d288634449e98f4506f60df47b34d11911e4f146888d171c1638ba68bc88f02b23cb44424d119d0e22240ac92d31e5a2212a21ce87111238a4446888f2886344468b8d1504564ac48618d711ad642d401d8fd7278a35940838e1f05d649c2a21ce8726aa38a4446888f02b2510c743888d111e05640208f93291a5cf47968884a88742d48eb94432656382c71793d311163d1411092ec9faf3a1c7eb950d27a6438a717ce871c5e510c8eb8d8d26aa3fcc0ac81eb1b8642ac8f88f991b7e36ec77e8dfb1c4a5cec0408193059a3d149d98884a6573a1c4468ff302b207ac7c9948d265650747118fd72b965cfa995d73d111e0564080932b11095236743815903d63fcca4693b911154c26a56888ca52f3a1c44687e3252d5aaeb558e86abef2234a5695f69a173a1c6828d0b04be4c227e0cfc120b54d5674393552c2e542a6cccd991a1d42766cc909cab433664ad053559b324d52b8ecd992e3943a66cc90e89ad336646b44d879b32361a789cd991e2539e66cc8e78a4133664904519b9b32466a864cd992191407e6cc901ea653366499452eb9b324baab44cd992d1145c66cc91709eef36647bb585d9b3261727b6cd991ed960ee6cc983aacb73664b2d57bb9b325eeabcfcd992f3d5e266cc9788aedb3664bb657539b325d4ab9dcd992e753d6e6cc8f5aa65b36649964dc39b32370a88ecd9922394f6e6cc93da9cdb366473653b99b324ee28adcd9922b554366cc950ca6e336649b852cf9b324b3a923cd99248d46866cc91a0a25b366489657579b325d5ab27cd992c9d5b866cc96e0a75b36649d654ad9b3252b29e9cd9927a551566cc9454aeb35d64b6c552baa562f6a7e5cfcb0602421aa85d50b1119343e7a28bf120ba5a22a85cd992a15382e7058d0f1109542e7a293550bae542aa34d4691b3214bc44694ad036a3a1c03d8f450fca38c40f58159258a4f747f193830b8e354c975509d9e8a43a4a5693d3213951a66cc8ff3110a51a47a293ad1d0e07cc443961325d62232b09ce8700f63d140b381b5111a52b4b0954699d0e01140f9830928d1584682e9610ab9f2edc33695cea77b102c0ee55cf976e19acae74f459e8a2232b8ed71d28aa5b84a5c4d878cce361c9de56299d0e07ac0ac82032c523fdc09b81deac533a1c20592c69e8b3664a5687e50a4a3d14b2d8ff7081658a27a2cf4529523a1c44597071b323fcc29293e7295a1f944448f3322f2392cb99915903d63a1a8acd15908160ff41fa8fd92636223c442831f1a9e3ddc9808159110e3f947eb9511291a3f4c72b8efd2d6234549c7977d2aca4c2c69e91d71e294566a668884a2f33a1c0f597071b323fcc7b28a771d422b0c8bc92f715ae3ccca548e87111602048ac888720c2222429293e7295a1f947508e872f923a540ac92cf14124c6c18f94cd111e34b4b8f50619d7a3ab45ee888922b2221c8308ba1171652fcb238e872d825c1c7b294a91832222c04085250fca05645f88f571d7e2e848ac8b8b297e221cb838d991fe63d9456b8f33111252a4561852511164f9ca5687e51d0e43a4bd0931b111e55f49309603244e156cc0e8a09063e5334a42971ea44f5c1c6cc97a110021fec4458889110e2fc40ac8bdd20c22e845c594bf2c8e3a1c7f980810a4a1f9491385250fca301460387290e4651bc72992dd0a99489e9138e631dfa4aac4448e8717425b045ee888720c22e2ca5f9647111652a45f88f5718324f1c7268d9921d231a4447815901024b140d98d5920822212abecd9921d231a44448e8717425b045ee888720c2591ca548bf11eae3064abe954117f24f1c726914b271a301460393810e56587c62c93069d7f2c04a4c92612afa55045fc93c71c9a3afc9c68c05180e1c943958dc91cc6141496e4ebf9b3231a48a54e638a96398c75f52dda5ba5d928acd7071fe63d9453b8ea1158645e497b8ad722b2606475691612fc236645f8914f160243a4b838d991cf220043fd8c690a4a52b43f294a911163a1c828977302b230647f9808115864f9c5ee95a1266a3c847eb974b2a22507cb808efd0a963bdc2ad8d292d92569c9788c592d11453eb838ad730323d945d0914f1b3251445c49023081643a4b14502391163ccc7438d990a4a1f940ac8ff3295a3f6498d888f0cde4c5c8709023110951464449451063e2212a28cad72e0e29dc74394511d0e222c6cc93e72e0e0204a548f331b96223c6968c6911122fc429287e52ee655947b28ba118322f7495294991eae49849e893c71c9a452c689967ab03329dca288e86a047222418f8fd2a1c3056495590e11dfa408a98bc08103664c5c9629022ae3f056444496d11fa63cb4b9e971e9a27344cc0c567bacf65d94abf4f33911236642928f332dc9) (ReplayFast.packedGroup 5 0x5db44459411225a221c9dc92eb27a61c1c30c87e3252e491c32b969ca6df22349b7888b1eda4bec9948ad6a5f73a1c97d89f528d24dbc44597591eca22149428a0b30725f947858ff315855f969b7888b27a63db4bf28a7723aa5cf4a568f5aa3ab3a1ca34936f11163db48ea920927a64cc487494ad234260ec3f294a502ce534471196cb296e5f32bf2d36f11163db4bf2936f11164f4c7b6973d295a3d6abf2d3291d0e2214a34936f1116223c7b6839b04ae4cc487491a102ce5f945c58b891e263cb2bf2ce8726aa221497d946926de223c4458f6d21d252b483d8f6514165f944fa925b2a0e5eac942975930723ab45ed831f30764574a7b961117e23a8c8b093eb20ba3bac9e38e4d23425154b70816718d24a343f28a8930b65e945d0901b2af257048b8918d231244fc71e5209911e22149b7888b1eda4824b9e9712a41348249755713a6de222c7b693d3295a3d6a8aece871ad245745c483092e254dbea348d69110a0c7c9b75469a8d23d148e4888c9b334d54a7b8d98a5f722141028d691d0e221497d888b1e8a0c1412b94cd06fe35a47438885063e4bec7a2825711163d7482c8e5f1ad23a1c97d8f45110a222c18f82571eba4164446945d0bca14844479735286a3bf47ba4e5f9cbe223a7aece87110a0c7c02a8f5d014a432ab9acd691d0e095c4429735056a0ac4182831f2662221cab090591f8a4f64a1a87e5261e3bf487e9854a5f735a47439331110a5174446831f111e472412b839b25f646b49ed953903e647ec0ae8075011a3eec6c08f611c46029c11594cd07e60de47e590c2aa733a1c442831f111a3db4a2e91c904ae4f6c6b4853b27a60dfc3f28f532a725c628fdcd691d0e223c18f888d04ae0e6c7b693d323f6049c8ea91bb27b2416493f90c30e3a4cbc1bf94ad229244129edd0e91d0e2214447945d111a472418f825725f60e6c7b693d327b650e4719822b1c6a3a1c18f8d011a063414ab08d2f20fd38d671a93d92f760574b06808d2f1e36047b081a9110e029405380d3036e3f0271acd691d0e223c1158e350a421794b8d831f04ae4bec1cd8f6d27a61f9486197212e520d6c6b883611ad635bc767848f225a555cb5583f31136517c9a981f11c6e15c42a48e57279138ce7438d69110a0c7ca2e888d2392095c7b694392e364cc47118e331d9e44b47e154399d0e2214a2e888d287247264478f6d27a643a48d094ad2392059cb709455249e223c74394ad21d2427499888850a725e2481f88872dee1f9498d5355983235a66b49354a19343247435355911a4d54a56964f0fca3f62864c2032192446a9aace8726aa4ecc442564fac9e)) (q (ReplayFast.packedGroup 4 0x3a1c9988d691d0e4bd47a2888b080e0c14bf48884a5eb3a1c97a888d295a5e7c9e995f71dfa5cfc99e95a723361f8c30c93e515123fcc5618e591eca05640f5907b18b241748aa8a770a4a3a84bb5925117e251a4205840707ea0ff47218f071eee5c747ec8f8d18d2223c5d08ad71602195cbe38ebd2b5652649aa965f01024c5c9fd94d71b3250c4bee822b2a560b2c8635469a8d222128aace8720ba4bd444694ad2f3e4f4cafb8efd2e7e4cf4ad3919b0fc618649f28a891fe62b0c8aa8e5902b207ac5f895cf0816101c1fa83fd1c863ddc7ec95a118d24bdc44786490cae19445808ba12b564584bf093552866537c9fd82cd059608acbee90c6ab9f51a44425355a6aa3f6462c8bdb2b9e5a74b448673306151a6743946925714bd6a3488851d0e221c1228159111a4ecc97a831f25723d1429f9371081652b49e9888f22b64f14a2c96d10fca515c7fb92b0a7cb3a1c9f28e8725a23d149d693c3110e1fac4468e6d295a4f4c30c971d2f3e58a40f5815904064384967852503be4b1c864911d27724c6c097813307ea0ff4a5c888f2fba38a40848e1f045a3924862571d9e8a5c7497553c3a8d2223c7438159040607ac0ef812f27862234a5687e52c52571aa34cd691d0e221418f946904ae4dbc8df888d21d20dec7a994cd2fa6) (ReplayFast.packedGroup 2 0x132d111a39e4b2d9330a65b4cb4a2a92eaa65b4cb46b4545590064cc2975c88d1ad24cc473c92eb28aa407a6b4c8851ad23a1c7a2888b080e342cb0695049cf33a1c73c93b3110939e6743933102b207ac401888d1cf250549de53319112))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840008000000000a00040000000000000100840000008a0000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840008000000000a00040000000000000100840000008a0000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008000000000a00040000000000000100840000008a0000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 158, 173, 175, 215, 230, 235] 0x840008000000000a00040000000000000100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
