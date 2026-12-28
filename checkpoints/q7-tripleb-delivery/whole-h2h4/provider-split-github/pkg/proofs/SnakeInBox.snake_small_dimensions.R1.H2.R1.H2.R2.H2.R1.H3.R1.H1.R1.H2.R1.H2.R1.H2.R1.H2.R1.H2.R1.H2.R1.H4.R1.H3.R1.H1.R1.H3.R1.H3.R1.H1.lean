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
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x168c2d0877888e711cc3bc49cf8a4a1f624e0c6e50ef11abe35686af1139181e2f889848a8b151c48885448943221c25086ab1096181c33c49bf907e210c44e49bd8c0e212a4d9c71312621c324d8c635109526be401864910ca23fc3ec49ad910617944cb49ab8c3220bc3d649a9921a19124c1c9831115191644384ff0ef21914307867a8dd71bac3bc49a7880e102c4d2c7eb1347149440186490fa10a1e444828711c60a0a143c28711112686285888c933f082c0ef499d8dce12bc2d384809337179429789949333183433d499791061d3c25b84d8932b11343f585468487091c12186408b871c2c2e18710932721dc2cb84fd09f12646084834e931f22442cb8987906a20724c2c15903bd1aae35886ab1095260638c8980930725d437e89818e3a212a270c4e1110525fe06680cf0f85236e46d85ac92fb06b446381a892ef0c24441497591161be430386fc92e70ad4158864092e3092c49e496f851a0a4c3e1496d99de33fa362c6c5169925ae3628b4a92d31b145a449678d8a2d1a4b2c6c5168922ae4558a6692c722ac53249619156298a4afc8ab14c125764558a5e917f22fc52c495b917e295a4acc8bf14a9255e45f8a5292ab22fc52848c3918628ea4a9c8c3147125464618a36929f230c51a494d918628ca4a5c87b145524ee49d89dc929324ec4ed4947927627624a2c93b13ad10a621489bc91fb23f44d6494391fa26aa489c913133d237e489899c915b263c45688df13012506456897c8c3b1874446493f906a124c2d6493d86060bca482c567120a159249cc883008e02a2062c0c511091b165a0887d16851b0e36186c5113923fe3c4878b0ef123ee443827300ce09ea47cc54d11fe152a479c9b5136e125624a80851115230e5178877146122fe5268a4f0217042c44748b9947a230c51f48b194d2149c53548ab94b6225c52e487f943a286c4f988bf13e921ee43d8a0b143121ee45c893d1276277c47b89d11272270447e89b311f622ac45888f311f221fc43d8cfd19f6250a43dc87b12a121fe43f895e91f323e44b448f391e625da458c8b1130d22ae455899691f723ec4d2493d93c227c245cc93b11ee10a45028a0713e627d44f089ed13ba273c4de89b5117226da456c8ad12d621344b648ad915a25ba49dc9d3112a275247bc429127226fa214c93b127a23dc46f88ad1322264c4c5897f130225ec4b7842912d924f648989a0927723f44d749399272244c47d89a2927323f44d849139332224c4cd48fd934e213c4d448fb915623dc4ca48ab916222ac4c248b191e622c44ba48f391f223cc4b348f991f223ec67d8cf9128123ee43d894e91f321fc4ae48f79156237c4c148ab916222ac4b948b191e622c44b248f391e623dc67c8cf7127d23de43d894c91e721fc4ad48df915622b44b848ab916222ac4b148b19162237c67b8cf51279237e43d894a916321fc4ac48ad9156258445688b119e633c449c48b190f6251a456c87f12a922ae45588ad19ea33cc49d48ad90f62522455c95710ff21fc4a9487b90f62512454c00911fa002a453c00911f6002a452c00911f2002a451c00911ee002a450c00911e6002a44fc00911be002a44cc005115a001a44bc0051156001a44ac0051152001a449c005114e001a43ec001114a000a43bc0011146000a427c0011142000a426c001113e000a425c88110fa22623e1c87f10f6225a3bcc87d11022252320c87b10fe224a31fc877001518f6427800a8c77213400546399096002a31bc779001518d632080068c6718fc00346318c7a001a317c63b000d181e31c80068c0318dc00345c58c6a001a2e1c633000d146e31880068a2f18bc00345158c0e000a27bc601000513c628d80068957145c00344a98a2a001a253c4f7000512962788002894712ac00344a18952001a24fc4a7000d1276252800688fb128c003447b8942001a23cc49f000d11d624e800688e711f4001447188f6000a237c479000511b623a800288d311cc001446788e2000a232c46f000d118e2368006887311a4003443788ce001a21ac465000d10ce2318006886310e4001442f886e000a216c435000510a62198002884f001c2188004884b001c21780048847001c21680048843001c2148004883f001c2138004883b000c21280008837000c21180008833000c2108000882f000c20f8000882b000c20e80008827000c20d8000881f002420c800a87db002420b800a876f002420a800a87670024209800a8657103c00442c787da0022162c32b001108fe11f8004847b08f4002423b8476001211cc239000908de11b8004846b08d4002423384660012118c2310009045e08b8004822b0454002411382260012088c1110009043e0878004821b043400240e981d20002050c0a10009027e04f8004813b0274002409b8136001204cc0990009025e04b8004812b0254002409381260012048c091000901b6036800480d701ac002406980d20012033c06700090196032800480c7018c002406180c2001202fc05f0009017602e8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xb3e167888a85a70b4c44542d785ae222a196c8a106590b5616a888a8a3b225c28e40a98152220a055c0ab110502be057888284e709cc4434a25909a00ba138c271110d090644c824086a30d44447435986b2223a451c357111d227e1aa888e8237225c08d43ab91460eaa27cc87709f1086644f821885030a04444427b84f6221a13cc279110d09d613a88868f5f1ebc44647b18f62223233cc679110d1ece3d9888c8cf719ec44349f9914e21ca33fc67f110d0a26144888884ff09fc444481f903e2242411c8231121206e40d88908f571eac4464825904a2242410c8211121207640e889081830304442498b915210424a8c35b06c2226a228c88d0fe620cc3d64047808e1144443491392a2262c512887f144e282c50789f912252a1e0ac8a85840a0782528cc0514a2301a53ac25504ba19024e3ca9b0ae22a724d5c9ab1119031e0638884931b1f5449287cc931326244c649b5936a330a4dcc9b5198123ce47989b89387270c4e349e58496093c12289e50f9929ce33e88869497058c5094a47993a327c1d3888e945b222c184830f110e28a630c8700942f2ed414a8bb69427213c15a8cf28b7f2bac2df8aec8e3f301438f8c069407221c139823504e928064b9830505f127fe5938209164925de57c8afb15d62bb456f88dd91ba2b5a359cbb50d662eda13bc277110d22be443827b115e09da49cc977127127f63f2892691cb0bdc47282f093d72224122831f17d927a64018a610f992796401888893931c6c38b889c9377220c05888af0159254e32b84450cf5252e29585310ef123de0f781d8918704ac0ec48bf910e10d4231867885bb0b7438f888a850b0a1444445418a82150c3bc435386a6223a45cc84d087522ae29e85350ef121ee5da82a5176d10a645c8953115622fc47e8a4b118621ec4f0842913d2252c43f89fc90f7252c43f88f71402285c43d8a2c92a722c453a48b9950e2a144a988b914ed254e47e8a4712b6258c4a3c8b114e523f64a989bb128e285c47e88f7140526ee514898b928e282c509494791fa27fc489c9e1115a279247ec8ad085227aa456c947131626ec47e8913131222b24ddc8f31375262e4e189c8931322144c4805b131527be599889f166927365b6889916dd272e5bd89cb16f6093c5be49cb910e272c5bd825b16f9272e444864d16f90c8e4428c35064630da4dbc88d19261fdc64a49b5911a32fc4198cbc9293337c4538ce09277339c4548ce891ef10a44f7893b138623dc4e64429929226d44798428936b270c4e548f3936a23cc4418083136d2d7e67b8b6116be08bc4474cf791122d7c3128b60938b22444e886eb1035270e4e18a07138933d650d8a1d09d213944254cf380f201ba327c8870e9e221c226864f0cf533c6223854e99df18cc4254cd390a61fa43e749278faa249c3e74cd1891a16b2667c77d199b1f943e94cc98c921f8c3e942ad855a1acc443435f98ee0d7c63c4ca988ca212a653c88d0f5e247c3d84c43855e0aa43e1492d9122206c4968822922b1f3c48a87d6988320cc4464bed911225bc3e1804f050d2d363bf87810ef12d2e02a827e906720cc4484b49863e0bd25a3c15b02ba19025a2c40705e92d0e1c283891135137e26f8882968322ec0cc4aa1836603dc0cd4a6b82de04ec2038a69840a075a533c3d5036e065a153c887070a0a9c13d4a6582ba01ba531c1b302b603cc0cd4a618cba198c3bc4a5f91120a1414488b51109297636086c71095296e44586190e8e1b5452cc82f14af1be444547ad8f5a22324d8c71513621c2a52ac1b303551cc60d181a9021e1cbe0da87c28ddb1cbc398884a89db1f8c32887ce88b7065445b819880b7016c22d888889d713ac276889c8dd71bb43754a538c9e1de2528c72b0e4a212a527c6510f121f3a526c6ab0cf928ee141888894732a8455b4a3795d606e457640c981922212267c4cf0197018c01280ca946b1c044454a3388da12943bc44a19106219c25084d6893f220c24f847d09ad1abe357867c946314a4517c4ff09f128ae65388a31951236646c81d88197221410280ca936311e44d84a198bca080c3034a158196221248dc81f12362092476c2f511da0bc2267c02500c6133c4f8c9f10189281e0478884940b2f645f649f1917a22124f6cc411142310a4efc8030fb1277666489dc93ab275466949dd93aa33424dec6530cf526be443862f0c6619e228bc8870a2e146c33c461b8c362232433c49d10cd268e29788650fa9219e433884a933b1d943a782f2899f133c4484867910e170c3188678899f00cc0138031006e221404780bd006a00a4426886713b6221c4ec8407110e220c44987eb099e26f446a4867910a26744ed8035110e101c3f588671345267644289db110a023c05e802711aa00d4443803111062134006899d0a421fac4d749db863e22224dec8870ee21fac49188831126179429085450a9212a42e189b30c42212c24189ae8b8712744de44cf8ee2221c26783210b8623560eb88d503b5170e3a785210b8615224ecc7eb0c9221762928803100b1f4c49b87d08e4f15ac2b7889c8b8715bc2b587570eb61d943b1888b05e626fc15b85c30e221c9c44e885d0bf2201443c4923910e19ec491867893af1c9c44e49d5999a229466749d38b4e16943bc49c18dce27022e1c56f0ad226fc2e1884a93a3)) (q (ReplayFast.packedGroup 6 0x2e4c5d445839536160c54e493f8bda24fa5b8cc770f7231e25b5cb6d00c602a20a7ca9b029e2a72471c88f06a6238c4514b6998ba31b2376cac3159518363c4860c894730143768c0688fb128c23e8b2696cf1fac3e74b65946a127452b4b63911a1df45afc6190fc62c7a306c60d0c112d4612c82530c8105be0b781710c81058e0b081630c812d3e5a7861b16a12d761f4888e96b730a418a8c2a96b31c5423c870a8f6b18643da4b57904224dc40f4b5589f21de25a9cbfd18212cfe18f8884967b2d3c1128b50967704d40eb4b399112188438a86310d512cde18282f2886f151c21b854c9663252c3e74b2f98c22cb66378c7e85bb0b743e14b2b85ee23a41794b2995962b7a31ac6350e252c8e4c0884b0c421c52590c30505ed2c7e3d684ab0f6523260eb88c903b92c7644387e30c322c6e33d843915f52c66443844d0fe619ea589c5e516091aee35d86b91139089630e822511152c2e443838d008a09ca462c1a7118a06a2583c5e1160b14842ee4af38c722272578c1270c812b7610181e0959314b429487788f1b1e3444847f78fee23ea317c7b10c5e1eb2563c1eb02b20782081c641168e040a55cc8311039125624a88829547310440e4a938a5e1f943ec4a8f829605343e149fd8a5e27f2546c891105e1df440e4315862a1d744454a7d84be09843204a7b8f0a1e1c3bc4a6f8f0a29b6311860882d705ac07a8192948b316c635496798a230b44b34a439812306a520cbe117f528c65f08bf494572eec5e84a23971e2e924f7cb8f175527364f789cc94432bc45824a1f95e22c2a508cac715b5283e5638ae0916322c45494a0d94f62a4a4ffc8b1151927de53d8a8c93c7272c5378c0a939725945368bf692cb25945228be292cb255c5218bd292af250c5208bbc9287250c4ff8ba69287272c4a1895712ca2d5a4e5c9cb1721250e4bd894314562c724bdc97b14422c1a4bdc979143e2bca4bcc95d141a2b724aec95d13ee2b224aec95512f62ae24aac94d12ba2a8a4a6c8b112aa2a3a458c94d116229f2017c00f001a213402a8243005d01de427807702e201ba4b6c8770f0e169451848ad915a278a479c8ad141e23cc4bc8a22929b22b44a6896d142126d64db89b4951726dc5454b1194e22a2a581cc7319092bfe63a8c8295fb31cc6414aef98ae319a574cc5718c92b9e612896a95b3300c60b4ad39802305a562cc0318292ad66008c14955f2f645f74aad97622f1a54fcbb3178d2a665d98bc8952f25845cd46c596221b1254acb130d892a0e5748afc94ff2b9c57e4a4995d22bfa4fdcabf15a510a62148aae93cf10a455649e3941e2532456c9e3115a279a4f1c9e313f524ee66b893a92c7335449d495b99ae336a4a3ccd519b523f647e8a96928323f454a442991fa10a454c4913928229fa47eca83128e258c4ad891311fa2922541c94115052a064a08a809277336449d49d5999627524daccbb13692a2e65c89b4937332dc4dc4a79996a26e24dbcc91136d29c664789b6938732344e149ed9916270a4c4cc89131125ae619896a92d330c44b44323985e27b41918c3a93db27b46234a6f97e629b65ef8a45979e290e5dc8a41974627fe4e58b8c92c32d744b0495f96b6257a4accb5912b127365aa8956939725944e589cd16a62d7c5b149cd939a2dc24e5c9cb16fd1b1659186c4929f2c844a74945963e25124f7cb1b12852596515896513de2c644ff8b2893df27bc59b4a2b960628865778a1f95b2283656289f7956a25ee54f895d951625564588a78929b288447948b192f222c44ae89551482287c4a648b1916229b24bcca0d12db278c4fb48df92f6237a4a4c97911bd24ee4b6893b1292339249dc93b19d925b64b68a2b1292338a515c93b19d526de5158ca5136e326a515ca2b195d270e4e18ca3136e32624e1ca2b195926264c48ca1136e325a4c4ca2b195525ae4b58323187d25ae4f68c4a92d325a41918c3c92d327b4624496792ce0c8c61c496793da31124b0c96112ce2d7c5b54967939a2de24b0c9cb170d257e4af896116be2da24b0c9cd16ed257e4e58b8492b325644af8b5f16cd257e4e68b7492b3272c5c1495792ae25645af8b6492b327345b9495793962e02362c6c512ae27fc598495793de2cfa4a7c96b129e27fc597494f93de2cf24a2c969128a27fc596494593de2cea4a1c967128627fc595494393de2ce24a0c94112c2244c5228958928322c453848f391e6257c4ab894f148523ce4588a6e91bf25144e188f31286237c4a08988889f113c0238882906730ac1858c28864f22141938771111102164188829106620ac4178193113a222c04280811106138431b84d894cb213c0468a64820721dc098810301e130de182888b105e28b2439c8a710a621ca61ac84f00ea01ba5bec9270faa0e9c4444b418ada33c2285c7e50a16153252ac1b301ee2d045504a2f82de0814203813b03c11dee43b8a2e81fb03f452a472d91421cb43bd4847911e211c4c84b7b83d626125b7c1d91196077243ec307114e0e241f9840c819327c406440a3912a028a1a7c34f111d0b46168888a8c1321f43044851914a2142351c6a311112db6056888296c313644414b3589b6220a599c6ff11151bee37d888a843b21f410e4b278dfa222a592c8a10ef52bee34188868d031a0444346a98d522222513c87701e1) (ReplayFast.packedGroup 6 0x2bca48cc891103a2464412495992d630224a2c94512b125064a08aa8955723f45554c09989231425cecc4918c52e6640389619812307a4afc95f167a25845ce4b9792be2e624b4c95f172d201e1918c4a8837308c4b443a7874e201c44441f983f217c444142ab88360aaa690c1eb02c607725a7cb4f1119347e20381eb026a2b72684c40b151930e64228b5d18711836328860c94df1b94537495392a6221a12ac2551a112b9e35a8c430d7a2b9a470cc7718f20d7c4704c25984a222a506ca81141934762cc85971a3719a433387789a332234417862e9a2f21144104d1586620ccc3204d138b2a2072688c82f1121343e25b8d0d8bee167c5894d0b8c32221a684c3311705308661089689a0f0fa4412498f91221e2c4c7405780ae2892682c1ed03c6226a057c883007602ba681c891125219a447f881a99ff33fc4484d018efa20bc4124cff8d9a20d467ec58f173533ee36688450e2133e6226844f04e533de366889099e711043124b5796ae2242678c56d0ac533b6102897c99d7163c30d4ce984b62232673c31f05f5339630c8b1899c72d3448a4c279066309a670c72f034d337e5c58b92853f0a7c151889a85c30b8438f888a942b221406388b5142902460488095032d3376441807b1375336e6068cd99896307660e8322813b008400c872f0116231204dc09b0142065a04bc097013a065a66bc0210032081439848ad8ada22b266ac4f110950b8660282e1180d332e50e8a1b01af035c4424caf907227e2151cbb505462eda155cb4d0c22182214fcbb7176a0a7c1558cad91121acc44342ad976a23ac5db42a3855a0a8c4444cab948628fa529c65514a532963a4874299470c0c44544e581aa13944414ca1824a04a4320464d91561f3212dc5090fca1eb2127c25b049e22243268886993f11342f88546993b08ec3e14099832602640cc4bdf889a2f7a597cc5718922cba451c1bf0f851cbe0d9872e84670d3c11988a28dc3223428287ac8dbb1b743708778993704f400682510076325264cc0d101a625444bf4c9782b2299a64aca250c81324e22c8c918a46323e22088b891c30d9444d422f845e223a13bc88704ee238413a4c8d9892318252dc08114b5322e247884a99130d9c4474c85897612e43bc4c8393421eaa30dc845104d0896112861b110d31d602780c8892b020c24a4c738f72224c3e148bd808222da0d3c1ab117a069a635c0f503e6064a4d6c88300820c440574515910611344d64473818a024c060442f885e14542394c67973e22245df8bc10d662e2c5114c65860a0adc595463195f62c6c318884a82af22445ae86df1041055654d8a9d02aa055c3e14bf5832604540cb4bd1910e088c13d4b9181a2034c44d40fb81e603ec51346258a121f942a3422f8c4a08bc4444b7792e62cda473c88704e2239c13c4ae7912e212a4ffc88b17221bea148ca3d1512220c5bb89f513fe0a42419c83315cd28fe51f89679066259a4c4c94913110c8e4198322950328f454049cd967a27324accb3d12b1257e59e895e952f2cf454b4941947a2502489ca3d122522c646f8a3d116123f651e88fc92cb237c59e8a3d12ca2fd24a1ca3d167a237c4a14979947a237c4bc49cb91be2cf451e89ca92af237c51e8b3d12ae2f4262dc8df147a27fa4bdca3d11be25ea4a6ca3d11be253243fca3d11be21fa4fdc42913f52c464a48b10936b25244da4a8b92922a2a4e1c9491385315e4a489ec98a328fc5774c27947e2ba24b4c83312d125ae4198c2712d5312e51f8c52989328fc62a4c47895e12cc3bc47638ec627e21fcc3e707320c8410883f91315311625784b311fd30fe0838a26987b08145bd4c3b825e04cc3204c39911e30ce08481aa986304ec09e8640985f14fc4f44c2d946e2be2486cb41088e15b44864c2b8702321a614c28f065a226a612c6fb123a2c9a60bc2370f85153e2a7890d921a152260ac8870526010413c4c0b96fa223a601c40b10ca2dba600c249049a19025fdc8910b3e211440d4bf789321c3a5f9c1eb16dd23de09288f692e3101c4b84bef934214240cd4b4f94f62d3c3bc4be398d231b25f0c44117bf17b42a34bd9840a07725e9c8df147a2534148c9c714710a3e147829111352f3e4b7822b051122de44180ab116e02ba5e4c07b036a066a0bac59502ea080c0ef4bc7942e2ea45c48b92977b2efc5e08a171712288a5d9c9d514f227745d94bbb8fd62cc25d8c369111d2d6e3f187d6969f22344178a478c221eb24f3c3270ed623b2214ca3d13ce291c544814f176210a2523c9410851053e0a78a76947f31343c68c4e947b28f44d08a3e9293291c4448803193d237e46f844f12912cf659e8b4f110d20ce6158c29177220cc5ad888697731d844414bb399ba24ea5d8c91311f92eae0948634974f1aac52e82868097012c2678a248f731ee43db884a974b04d409b87ce9747287406a8a1a8c6b015401c8a248b8b171431a4b9b912221145ab4b91920e28d25c7c135171b082c46a4b878fe614242a247e78fce21ca5c2ca730c0219ea5c1c22d04391d863b087650626221a3b0c76111152e0601e8a24967715a4287890496730a6c3e14077811a01da479c203167522b62b4884a88f31c2c59c871508f2212a43fc8ad10fe23ca5bfc047089a02a25bcc24d0492058a5bbc949008e237a5bacbbf16e7))) (q (q (ReplayFast.packedGroup 6 0xc0c17c4e1b98022e0270cca1d01b2286a5adc77d16b5385e44b8d549c1b38344e64e1599420762709c20f0181384632f87cc9c1f2e746374e0d9bea2882705cb8b110e22245d08a171455306e5da8bb71ab2306a156cbd5055a319a704cba9177d381e10289849c0b21941d3877d0a7226325d5c2591755380e1018984961b2c344a74e0198ee322463c4dd5910e01146ea4933954a2aea3e6c7d112661f326ffcaab1a621f526fec28d17a137ee10281de950722443be8a82977f2efc5ea4df993ee28e2469cbe517f1069646981a49183065446081969bef28e45664df5947228424dcc9b91b5137ce5ca8ba89be32fe46f7cbbf17aa2f9214dcbb505362eda5decbbd17a936d64178db48aef18646bb415595362a740aa88950aed37b65fc8cda9bd72c244a24de994722b3456f4987912234fc4c348b39166221a5bacb7517a922ce13d88b304f1379e4bd89cc8f3f1e7c51a4de58c3220bc5b24de398ee368463c4de18ad214142a54ddf90ca1df45494ddd807600ba6edc03b144937660f58a869baf285c5c44a2b944628aa6eac887061209ca6e9c6530fb1374617a88ed1a45373e0b38a689b9b022c3e14dcb976a1aec5db4dc98b42371e28884f89b8b14943f28c4897ef1c745fb4dc38ada111c2a44db7951236da6e0c1670b3e07a40ec4dbf86360bfc17a4b75974222244438b8b142e2dd26dbcc5b1b6d36f63b0874905e936ee3088a6c9767270c5d94db98eb6186433d4db7938e28e25decba111122e545d48bbc9b6b186452b457d9846352a2bbc5770afa212a6d9c0f502b536c63088a6e9b5f2d7441241cb95d6072c57647c98f921f2c40e44cf899e0122696c76b1a59306e35a884a94f329e46d44b3d83ca077a403c2b7156227844034a3f856e27845588aa9147e278e59e88df147a278c60d429193c22ac41484bd3956227845e94a2b856e28aa557c2b7155d281615b8a04916327844584965856e27845588aa912c936b64f08ab112f1272e15b8ab113c22aa44e54c5b93c2316a4bdc9e1156225ea4a6c9e1129921fe4f0887e94732ac451c49fb956227ea55fcab108522afc56a4dab87d227526d4c3e913b92f5615b8bd49b4f2ac455e4abb95622aea5ebc2b717ad277e29c87e310ca1df432489de809301245124da5863e0bc26d1c641161700f40174957910e0c24585494395620adc4f0894314562f2c4ab4bb387d22a2c5d94da1991222543dc44a7894a129c3d64d9f9b36356a6cec7e50a5e1f3a6cdc82f1b330204445435199120d426cbc8910daa2a326b8ca1f1289344e44888311a25331e3f1877d0f9d327641089351629027e04f806b193933164938888979b18646b84bcb973e0ab45d043e9911e33141f48cc6856f2f2c15b8bcb0da22f3215bc88b056e2f324bbcae512ed2ace59f88ec8397072c0e387c295632ac40b38ab2985b2b5c5718c2c9b2b0c24179406980d21f0a6b4cc6d181a35a26c9c3091afd010e021829304ed36462058824965f30445974d8f991a31ba330c65b0cc21de2578c12d15e1363652a8d869b1728844e64d89896a19846494d878e5e1f0c03f819a9b0b08144644d8383e62f226c0c40711e535fe18f82f8925f27844428a0b1746253236ec70f125e1c32304c7790dba1822651c6e90dbe1b3465182f8835b1cbc0d64d7393c235ca6becacd15be355a6bdc96917592cbe6108b2e9af3194432b87789aef22343f187b29aeb25bc0e1828e9ae7282c43f4d7191161d1c51a4d6f8faa24a43e94d6d93421eb2621cbb518862eda6b5c94515ea2c22573cbb515ce2eda6b4ccd918b926160f48984983f08144c248079552201c51e8b3d11be278c60f4945955225124e6caa91399253e554894e952b2aa454a46c595521b124a1caa91285255e55489569acf31044124d65900622ac3ec4d638622222a6b0c20303ad1936401864c9abf1b7c30d4d5d83d22b7240fc891106a1b3440f498791221b544c346ed95f225dc2df86ec9ab731044188192991332245d887c299e3115c6784d59976a1af45db4d57946e2bd2639cbb118e5335621b8cd50a9935565da8bb710f62ce26a9c5df0bce22726a8c4570ada15826a5cd4b111531ce6448c729a9f025c66e4d4d80f602ca6a5cc8b1305308e44587191845147e20a84190a3e13fc2888d3a9a931e1c3bd4cd78116335a6a3c1b70362226a6a2c08b1429350e0d98101034d35061cd8c0a916b222414488b505091f763ee87fb0fb134fe2cb85990ef134f65da8a5d176d2c5e44483a500b209fa58ac8910dd2206a555c7e511191cb6271872c95532c5c0fc8b1491fb2aac47e88d1152123f647e8aa891a32a6c54e88d115110e9e1d3888e9a7729ec5aa4d3983d204ac5434d37988220bc169415b82b60ccc61f4d35810207cc0c8c19311a60642699caa31a631df44464635825a18d2697c88900b20c7c13f4d2d864e0bc2695c7c30e5e01fc694c097013602440514d2783de076a692c2051109076e46c81da9a472c9c6128c518616221a625c31f16a223b256ec15915b9275e40189ce8e431c844eb4c498ad214142a64c238c2e27fa604c1eb03b122ee0cc82d79176066a16ac88b05aa22ec16b4b318cce19a44e84a83905e2462524c7e5166123765418a4915d62bb457188dc966b1d1c36a874295e719a43e7447b966a11ec5b0463f8c7e) (ReplayFast.packedGroup 6 0x97c13083811dda2212198cc8702b21b7c20387cb101e216c4298bd1110e3bfc37486cd111630ac441844d0fd61b943738931133a2c645c2833103f2127e0ee8d24866322ac44387eb110611346f08c87121a26542a4884b0f4615bc2b5849f0e42214444283311de930ae643840718563022780c9a10a02066277fc8851a3e321a5d9cc7b19622eca44fc88f06b2231c44f4efd84ae3baa77dc88d0efa3b7216ecc0705c20b7277ccda107552f4636f8c870d9a222c374897085ab222c1118bd1047708ec16a4ef784420b4277acef111113bce2f686249de3101c7784c2b990e0dfc6158b369de3095c6d24eef920219fa776c20502de075a775c3051afd3b7e76f88909dd31df46ce4ee78bca14844864ee58a423122771c88d0a1220c43174ee190d21b7c76fc0c5126a2fea460c07f11812d9e2978b6695b32ffc56c8c2715fa2c4449d8a7918ae31fc6378c8d184238b46094edd9882208a76dc15903d2295276cc7e3122937e65448a77138e37e276bc7230e52227251fc965195628fc76ac71f17b9043639787c308b604340d34de591fe1fac4eb46e19116221c3a3888d105e1fcc5e68de50dc126b644182230f8625fc4d64227916a28ec02780550f86089c3204ed388f622b2768c8891a863b3e3e1896f045622d2766c2971a8d3b2e24a8bf4905b29d4416429f9aaa06ec14f4e8181ea07040cc49bd910e1f8c4de4ae5911a19a468d8b4d1d01015e61d80568ddb2b2c6168ae50dd93b26127865311d931463ae8c508aef15dc4464ec7849e0914762ccc7110d3b0e22687f30aa13b061828ce69d7f1f943e74ebd8eb6398275dc75d060a39aa709c885011a384a75cc88514162e8c62d4bb9861e2ee275bc8910dd6218c40e4eb58c822d1c08381aa9d670fd41fe889a9d6307ac0ac8bd88cb7196c6424eaf8032006c00e89ea9d5b30c46ec42ab9af20aac3bc4ba78896153a034c25700d11abe448882f0d5d211e22685488d5f29ec40e4117822e04440a44231947608c413f4331910e19243574069911a2e9c03440fd912220744128167187101a6442831f00b222444178e7f07421b34062888f0212083c423878d066220746d78167013a03f4034896f04560a2a423c891105e1b3473f877d110a0314107888f021222441d0881d104a36bc0b3884710fb08cc07e822d00d10f5e1eb887c9d57274c40e4ea987ba06aa753c22d108d3a365028ab4995f1fc465741c1851a0a4c0e04e5384560a341454ba7910e1cb444185e5111a1864442805911220c7c4478521174d0a76397829d1a8d21ee5478148905b18d432045e78bce20b20e2cac91d1907060e281c085372efc729829b10f6072c6c54ea59c96370c624884a8dc3221c30c882f1a1618c42228a7b0dc13a8e443875b19cb33944434ea181f63a7e11587c29d3b33543d84d298e5e34a43e14e338eb611344914d17911a1fcc27f878713550316448859f1a2d01a6442820f00b20e8418f8e33018a11cc03481489d37014451d4e99911a3a5e3f2877d0f5920b63ac882c974f221c226875b0d9a223441787f31cc219e45d38e939d26223274accd91be337c46064e938a0a1eac2788550905b215441689f89a0334044484e9186d239da747c1bb051d07160e481c50f852f8e5f18c7a9d1b13fc2a34e8b81a60cb2744c0ff0291294e4438a53163134a603d8d2882a3054408d4e878f5a28cc52b4e85941a3a0e4e389329d0313fc3d64d45910a03346a24e33910a04e40988e330c8139fe43288909c7b2bd471e4e7d8b7a334263ec96918f924be44189f5125d39ee5e18aae96b719245ad4e798d662e2a685cd0b0cf539de6aa88951a7939c67388d4a9ceb22245d08a171c1139ce4b9893c9ce3184c4ff495b83d2058c0ec493b92b624ea737c71112421c3a736ce3d1c8d39ae5b28631146939a6606841a9ccf2e5c5d64e65981e106a70bce171a79398e68f8a0889d728742758a1a9cc3123c38e87029b67049c6d94e53974222245ca8e5317522e2450b8bbe89bf220c22488bf09bd255e443824b12ad397e72189629cbb122452b4e5b92422fda71dc77f1c75396643f89f698fb2eb44dccbc31c8126d662f8c6d1902315c4da8e4312c626e44c4c989148b31f462c8a449caf2e247294e5597fe3042729c9ef177e2f043598ba1144539465618e4f9b5a28dc6c54d75820e069a0e0cd7503820a3a726c0210e63022c3984e4b8846107c6a54e4998ee31cc63c451f883a168428f4c9b8022003c64d4e47952a257a362c6c512bd2a5e54a8a969c8b1b1454b495b9b56256a721cdab128d2abe5eb8aae97d72f5c5f54e4197ae2fa24a0c9411b4d38fe47e8da69c7b2c3c4a74aa7954e2aea3cfc79f112136d66da888a9b9f16546e74de59bca222a71dc6cb1b75010e02188869c7312dc5594c9d993a224268fc4071a710aae20b82aa8e5b056468f46d98eaa1cb2306c6d90c192c2e0948b0a965f2ff45974e37910a2e440634c75910a033c63a4c4b934238a2509ca13189538d66088bf117f938ce04680c09c6301e45324caf8ebe32ba04ac1a3012a06aa717caf51ae1284e0468a129c5b2fc45fc4e2b8eaa2272714c88d0fc618643d64e278d02249433c4e25860a25cc5954e2382b23612710c24f16ed387e51c8a0e903f09145a4479f9a7e207a3cec79d0f3d2f065e08bd49c3b)) (q (ReplayFast.packedGroup 6 0x21943be89fc829707ac56180ff1d06056449788910f12052c6b989f5138e24cc5408f6a925f24bc3c5899f1cc729dc687492f82b207ac504887f15023a147a38a770406047c0ef478b9e8e196e6b98a80829721942f085890cb614bc62284af029627a23c4c72d1e8e343c5408a771cc621fa07fc0ff122638fc55f8f7b01fe3dcc7bc8d731d0a244c71f8e83152e2b444bb8acd185a221444888650bee165444482451b263db43c4878b160e271c623892f14713dee5618acf11ba2a5c3768d0e9ef303fc4898e3f1eee3dcc770c8911dc222327bbcad71ede28dc54b8af915c62b446874f75819a01f40594f7381fe3dc64898e3f160239147418d0f9ae63a1207fc889048a22246b98a811c7e2afc7b480ff1e8e2b4446e8a97185a25dc56688911ee221a468782909ee322146c986e91cfe3b7c4464f6f95ae2afc51b8a7e9d072afc56888dc81ff03fc7b4889110ca35cc5408e3f157e3a0c4488a77023e07bc7b4817510ca3c0c4464e83958628dc56788dd152e1bb457c8e8315c62b5c68789f51ed503fe53b80ff11093db64328845162903fe184811f111207bc022820b00b20c7c7a783f507fa223c1438d4d01fd3dae4428a0b174622c27b4cd73150238fc55f8a771602391446e8ad11e8e38c608f8e028d5b25fc05944e38d5a138c5924e13856a38c2351c885063e384a23cc6a308f12d9e5b388869c27221402c8e129ecf093c3248eeb1111389e713888698d7020463543e787ce262a7b2c885040a35124abc2250c32255a7b1c047008a151a795c88312fe01f405746a39e561a8a73ac883089a11ea156ce75055a2efa735cb1f1cd50186030806b01913d8637488909783004c0068e7294472efc5e08bcb1445358e6b18d649ebf101c6044a678102299a7aec84513a2206a7adcd51121e33c24c9ce5f081224ea272ca1d1436332c2728ae6829714444c9411b849e1cec17c411784ae2d2207fc3a512de070407b814b01fe045c08d4f598fca23e27abcba111122a7c5568dd712d13d5612782451db2221a14cc2991d993d4e08f8b8c9ea331045fa4f4f8612207a4cfc11f133d3d362038b8e962f222418f8b169a9b03346a64f4b910e01141c683090496280a7a4c12b03b53d1e54489c71e213d163768b0c9e872d7440d4ed39da615227a0c1e91c29358661d8d609e7f25d423e88ac886310b4218854a9a5700640108d2a9b6f36dc5084f3d8f1a2d7431a436d849e2aac1b68914985730ac16e4291941622144418ba305213b5e76b8c04953f2a6454f8bcb17593cee6b989f69e7321ac7804f379aae37aa652c6c919493c4654889329de31b346d74d678102065c6b34b058dd21b7c778465b8bee2c1211ac4b90976196c788409f813e25fc11a82ce94b7125452d4e3783f6081c44d461f82b207ac0ee460b840238da304c61f0c16182279ac8031c213cce5718af8908f1fac4234f018ca63b62704c889173e1acc7044dc7905e2d8a641cc8311191e9e3d38dc685af268416b8f009dd315046bc8cc690ab21947744763958628dc6f345e98bd221543b148238b3e208a798cc411b360b42797c7e513453cb6446882f0aed374e3f18dd29907268464189350f5d0536028814d02912c5e444822d162d2d665ac884a9e5710cc3544ec5849e092412f8ec49e5308844594db9888636e2793c5051d853a6e444896f074a3a6c5e74c4b832e066c6208c4a9b7336e44434f1b851a3c6a792cd791de93c8e28485509e43088c4594f039e06224276bced7180d26663ad899897bf1fcc2848bde9e3f0284167406580ca09e264cc44d0a8d297e1158a5e86c732641ae836317213c763298cc69e37088c13c4d77991235da4d7c4f10cf226bc6544f19880e102c6634f17860a2dfa719ce33110d3c560b18c08970f11345c34f1392e60c0c6734c658d9a31944454dff807637fa4c3c6670cd2261a788c7790c461822787cb4d15253c360948d269e071df47814f0b90063542784ca5111260b72783c88d0a121f94317894b1d393c1644886cd0d5d3c0e41887f89dff23fc4484eef91221b54357462f911a14243f2862e979f2f3c3e141a5834a068a72dceb1119a30f267dc4990e3a21143668e5b19f538ee32e8e3a9d8f083c02c81489a77107420c89a11a76223275dc8871dde2bea54ec6eb11212a6e0ac81eb17912506445841f0846260436686fa919f250454d8e3f122629dc4678a9c9ce30c2475d4227844e22220abc157112137963248de49c97222c3ad8e7085ab0b544434dff8022015a14dc29b1111137e26f8886995f095c7634931884a392a48dc38d1bfd1fe644888231262207231ac91b1121179e3fc85e68bdf17bc657425d84ba18d216ec2dd180933362928ccc9def011c0544ef58efa3b62776c77d1a251cc66a18eaf0e6227aa72bce57110d0f5e0f683d68837106c6068c0f0e3e2f745184eab8bca3b92428c7f1105621426b2cef7111530ae44b8a5097a3141447c4b19874e1f520abcb5d02ae24d440d49f99d562242428c5ef13f1203e69f881c893f07e42f281dc86632f4444386df0dd2321c446833113be203a198c88d0efa2f4444387eb0dce1b7c37486e5190e0cc424f84ff1af23594407cef51109127e36f86cd17a23bfc374888b02b230ac4438c87080e1b9437388ab0fd6220c64f849e8663223464384070662) (ReplayFast.packedGroup 6 0x2bf45df8b111f763efc49d8c2b165d10b64458891026a04cc09781371a423894205888d0a1220c43be87e51e061eb475f85990b2e13dc3bc842d0b521892690c8891d1204bc099888b12e63f4c44388cb026e04d4448888d0efa1f94493840b1b2a09246904fd391223f4c4318137026a3c744464cfd99fa22424e5cb1113953f5653c893a9fa71fac099812f11223f4c32b86490ca234fc444888d0a121df478189ab081638944454fd39d1204d44658137112222346638fd18816187a753c89102ce05bc7538b568d4722244428b170d4526d658189b49f9f321c62b4a47911a1dfc5234cdf980e2d4a072ce0101ca23825cbcb9719be0a127e6ce7b1f4a337e3598cde85b30b6416d889a9f873f0c5184cd998d2223c63f8c8118ee31e45b88c6d06d23362744cfa111192a3e5478e890f853f2e5f88fca9f932bf47e44f8796223e1a4e5c9cb127522c65628e551ecd053e506814f116132365818c8c981f2c446074b2f965e29e273ccb9f11122ab473c8f8a9f972b4c5fc8c271eba2bf46108fc99622363c7c3c93b18fe272a7b3cc2718422bf46c78c8d962231fc607ce5f1397315c53c48079396303c4034b99981a2e625cecb9d15fd31c65ce8c709827323457f4bff97fe304a569cbfd15a53d765fe8c129c373d9c46e4cb19f0e23724fdc9fb11b92c466588b10951732c45454a79996229e21a8cb5d06a134f60068e1a853b34f4445429985320a726e6c2451b993d567aa8f5c9ddb00347764fb19f623ee27aacd0f1ea93c860f58f1680ef0ad403b48b1916224ca3a2c7670e8938264438b891c11055e36f886902ad38761228e1c9bcf221c1818f209287282c4428a3712850ab65df8de705593a3e5c4888711122e7c3598c7c9c132e4c7044beb9d1e25ba276c77f09d90a165cb828517d513a650e84e91435379e4428a0b1bcd3ee65cf88891cce3ee27e3ce530f85379e2728de69f8b2e545d482ac9f873efc5154fc1804600846214fbf883e108460d4fbd884a109c60d4fbb8032006c6214fb9937239e47d74fa1912216547dc4ae78e562b9a036c06d15bd21ee04a887a8b0729dc2c18fa09447288c5f24f9395223e4a7dcc8651e053eb656b8fac80db3d540a78df680cb01b40324fb79bee2a9a351c6a30c813ed65df8bea9f6726e45c48d7a9f63399c7204faf97263e7a7d6cdf71e353eae6fb8e1e96cf095c5b34f9f9f1a3e7a7d4c72f1871393600c8e4c99c32a247c78c5b19c13e9e56b8e0d946e383266cccd918b939064dc8bc71c813c6e56f8f369ceb2b0c7cb4e57855a395a5d3c7f3189222b45d3884a9bd72e4c6f549439e7637d46c58b9f111228ac2728942949b221c73a8a4c93df2e544f74e539e36221a55ccab9112123360ef88cd03b937361d28059063e394a6dac02100462224122831f1d3506b66e681ac9a7b1d6c6da4cad9122270476f4c1b9a7a306c4438a171111310e6aa8c4319593e9673d8285155d2b665c58b9318322e845ba8ba917d62f946588ad89f47271c7d0ce591be923060da88c095b331a456c4f9f93723904142cbcb17510a0614288e9050131d6442831f18e93e7644586db1cb933864e38df6869b1fcc64c434b84560d341a58ce084ef221c48d8276962f222400b801516a22c5a5b3c24f048a2d9a53ac23f14e93e6e10581d69f3337d47174f1781023c5a7cbce1f1e6d336666c8f959e1230327c9c933029e28323a2c7450e851ed6447839b113d0a863f987b4853b0a74150872e9d9b2c347ab429d9d9a0a725a5cf83185929d64a8823d1d1508064448a75169619020dec201037a022c0d44b878bda2e1a7c8cf3b1be92a9e56b8a3715be38f2506ca0d12662a9c4688e589f1f3de47a34e6d93f639b2362cf671f06237461686c491633de44584e41978a39025f5cbc517d52abe5e28aae972f2f0c5f54a9f972e2a7a7c6cb97175d3e2e4b48a9e9bd725a45d74af795ee37aa467c8cf159d3e264678ad09f0f233c55f4f859c7e2b3a7c1ce3f15a13d9e71f8abe9ebb2f4c5074a1197a628427aacbd31599283643f8a0c8c1318243bc4f13848a3c4a5e7cbcf11113d267ae88909a77105469d47578a4217cc2ef85dc89c71d5c2714f458ca63d9a798c2571ea90b5e28082d69a57007c69549999332221a797c82f1e6137f66fe88869e331df479749879252261a632c6df18c93bb61238dfe85370a6c5ba44cf9dda2242128c251027a133a776c8651dd939b646e8f449aff0ac4618480f901e2212689c1ef1e91203e6988d131d62203c44688310b2a21a46af880f141621fc5408e3f01fe2e2c7bf8ad71ede39b409581351e8e35fa736cd131bb135fe6fc8ad1185a35f47364d1381fe2e2c4078f7f111a1b7c46684091a2630f2407c88d106203fc5c58309101e3e0c72d480f93b214944448f4f048a35fc78c840b0dd2194440746c5961a1b127c1c3091ee60c7c44480ff17163e064ef888c9e8b3d143624f7f8a4a3df63f58f7c901f195c4074f7d90c6194c3e74f7b900633227b9c24b168903fe07f814b9c7e196a07fc0ff157e3df407f8f7b02962a5c7b987898e5a1e227bdcf6f1c8a2a5c5808c2d15a23dea7becacf11ba391454b8b010dda3dee6b98a811e8e1cb47b64f7990fe2a023c4c78915a225dc56688851a3e35cc6fc4f738296391458080ff1edb22447b5c88d125f)))) (q (q (q (ReplayFast.packedGroup 6 0x308c42289310afa22b429285050a1e2cec47c85fb0bea1fc43f689c91cde1e742d7851c932705044418889111a0ab412586cd017e2f6c4f9865b15863e143c586ed16022c345658a8914ee3cec4e38f971f7210b4204882f1cda39e45028b9f1f4e05641028a691f8a233424f853f17ca078c0f6890d1326218c2164993983236fc5f8871f15a62fe45a98cdb1cd2256444783f911c2264c6558a311b8a26745c58a6e93272e7462f8c7118fe2a2c4c98a7917c6270a216c88d0efa2224446842d0a3e050441786cd108a209c2d18c2b8efa29843f289d6885b22342168c1f91122f02216c42d181f05645d9c407176510b64468889178202fc5ed8b9f110622240a0888d055a28dc5808ac30f162b2c56b8adf1ad62a2453b8f3b138e3e9c7e28be5111e196c7c286ed161a3ee47368e79140a1fdc21688849783200c5adc77d04912936203813d11a910b660c824b080e056410283f91b7e23340f181ed11c21c7c5f88ac51caa2fe46108cdb12b231a47078c7f18b23174636842c86633174198499d9302392a05fc1411112220c526888d017e218c32f876b1c763cd465288aa817f2214526888d0efa222440180bf0816092205fc889149a22343be8c19028220bc4018c8713e6196c5618f850f162c0473686ed161a39e45cf8acb1512220c4e389d9199a0ab45c5824f0cba198c05f8d7b0d9a36fc4768bf114ee0c8438f81591e763e5c1028fcd03ba2ad40f181ed15ce26a45378b9717ce2d4c5fc8c2119b625644ce4ae793a22e6a526c885149a138e444824b0606138c53ec7a5111929be5618ad7128529360a08a4b9112220c524c2ad11191e9e47f8f48855b221c30c87f31c650506448888d11120ab4497814081bb21a425b8d8913a62c4a06dca1d14361e9c06d80dd16a6308452442ad8fee223c20382ac93532e7c5618fc5138e3e9a1ebccdb18b2317463884a119b2303a156c88517ba27cc32d8ac31f0a1e2c3768e1b0282223444489df17162a5c56588650efa222c44389710dd22fec5538e79140a2b5c56f8a3705620ad4618824b11da0f5c5f88c19173e2a244418a871b7e0c8468f81f903c6238453b8ee71b8a271c79d8a511bea2ad47178fb917262d4c5d482ad18d230845f2895917f22bf466d8e0f18fe2a2c4c98a79138631ec4adcc6d18b2317248dc5051eb1050644881410fef22343d4c7a511111e9e70c84e918551e96401877d0cbe218c3f289ce866331c416acb9d1f0d0506444888d06621ea4442888b12b602fc205880316b61df40f4888b060605647098c1f0a7e04a40928ca1124e279448d897304420b5413987f70282363229ec40b0efa21143d385350a7a27046c8881b1e92168c32e8a6f0f4a338a3d3c77d10061f3449386630cba3d244e889c10f4e1fe2124c7e50a4a1f5205fc0bf16f209244648f4114960ad405e88e4817f0c0c17a8bc105e60ac47a081631942058469e80bf11a9256e181824b080e04ac7b9897111aa0ac405f8b8112b51ea64428b9f158627cc3c58acb16022a2453b8f3b138e3e5c44487a913b22e2c5c98ba9100622343f285250efa1f542058ccd049e321c5ee865b1f0a1bb45868fb9066239b473c8a0511060564102849f03ba37146e189a917ca2efc72b84e5147f282c72749a991162fc45288b5315a63064610895903da078c18182f5064236fc5fc8cdb133b223c63488e11a3922c65cf8889195628fc3f3cc05180e0b8457347a991160cc4323c30304962214271c159080e29a47098d7f05e50cc6444888706622762250cc6916050cc64428d1f02b22224198888d11063624443844d0fe60814323874f080e29a4466849f0a7e327c62489a909622932198c88502b2101c60c8c5917ba196c5618f850f161bb45808b0d1d1e221c7368e79140a2234445888915962a244418d85040a29a47098a77119a127c29f813d027630c44e387f3089a3cec0f181ed193e153c6e18c4912e629f47cb856b0ade294417988ed133a223c6968e0905fa0c8449184a11a2a31a45f288e1044a18543d488b1043a2e9c198822f09c61f9c4df8714936b31a44da4f6799ea2842753c31b16893a5e7e18c2a976707a44614ba595a62f745d28f6717ca2d4c5df8fbb18552e965f88ad317f22ffc7b34431912221142184a49911e31a44708fc889ef3e2461644318d9a20820bace8902ea38c2216cc13176505d6448888d106205d43c6842d0ff2224444688310a123a643f281750f1a292427b8e89085a059c2cc8d3f129610c46c0855b0fa9292644687e502ea1e342168e89174a080c44888310ff2059c2cc8a4903ae105c1bd8ce294931e340b3859903ae0dec52443e7863a0ff41f34151851e2fac0a84dcb9cce3f32216ce890816080c30f4175912210b46e581eb02e9372e44688911062372c3be87f89b97102c2168ac784062b1a1b6c77d1d7d09c61b682708b83372c2e08c1a994b12c46524d219f8a382267fc7eb1af224525ddc6e70dca35e45dd48cb844a223428488311d2d10b644687e511221df421688350a121eb41128fd3110e0c246908245182a1ec467f86cd0266232c4478109074a3a9c7e88daf11c602546444fd19d12232c7e84d2191123a244658891111a1f9409a81370efa249c7e84d1d9c1e3232216c137026a22442168863111a2cbe3be8f031a3a3afa2d4cc2717ca) (ReplayFast.packedGroup 6 0x1fcc441844d0fe2102c4478c690536220c448888d009e14ac44387f1111e102c3be88851c262c5c61d8a190a4a26bc124429b90d22e742928de104920a6c40087fb050a2fc42d4840b0efa221c226875b0d9a20bc30c85ef1b223984713883f137e1b0c35f884a8b5331642d449af8ab6211a3f8cbdf09be28dc5808ac3009e29dc6878acb15ae2b7c6b5865b1f0a1bb45868b8917263e344698e451f163e944418891111a14ac3f8886905360a1474b8525110e11343f98de11112321c60c8885040a0c7c24f8ec9121a3a8c5288bdd17e23c9a3f8c88311222234027852b11122214547452b8efa221c3f9844d111638743ad86cd105e186475e84ff0a560a844d788f889bf2f7c4468883110a137c156888b0fe2101c72047f19122221c4ec84df910a223444188890fe2101c65284de8fe3223444387f10816272e448877d146516a65ee89b517ca2e844448b89110e2e4c2d48ba91d2126d65fc8e971d52309c6108d8f160633644e547f197e22c045c4865b17be2b0c4698e451f0a013c53b8d0f0dda2c347c58883111a1fc45ee8a0509be22443be8c8717422214444831f18322b2c4438c9f1d9226d444488851106223426f8a8f9f3604bc50949b59512271c5ce85251e6233343fd8f3b1cea26d46698c6910b62e4c74b8ed717522d4c610895907ae2fe45f28bbf1f763efc6f18c59174928a6445882f145128ce28f8bbb00c11fc644387f3089a22443ad86cd105e18644cc895315cd137e448888b1c3a1b3441785a11735013e5d988871122223402781458ca6218c77a404f97be013c71880be809f2ecc0278bdf110a221c448888d0fe20c7c44587e30efa223c0f48d851c0e34747c3840b07fa0fd45be825302890a764488ef50cae1df40308dc9138101863f188910efa3bd43288060809f013c4428887111a1864448882f0d9a220c3ad87e30efa26ac5b1829d0cae19446c28d0914661c0c26f89808fe31df42928f7a85ab383c646840b05a9013e027840b0fe10a763be8887105e3af47968b6319dd013e5c48bdf11062ecc4438891111a3bd43248ba1160227cc32d8ac31f0a30646348c870cae1944718878b0dda2c346bd88d31c8a3e2c565824f0fc61df44478c59110a0c7c68e898d16fa20043fd8a0b009e2a3c23484710dce0a743fc8a8d1a663d247a1882b10522f744608ad7132613ac5028e0115be36dc4dc8f051f952a3e5ef888d11222ecc3be888f110e1f8c77a86490cae221468e8b7d049e0c7c6c283f507fa381c0f48f25151e222c7c38145845a0a2414c814511753c1614d8be4951f1f8c448877d13561294782428180a20a020a6c14d151d3e1e10289851c2632822d4cbdd17263ebc5d48e970b523f2a7bfcbf907ad3d9e44888310ff2165c7924f2797ca2d4c5fc8c2112b20f5a5efc891111a221c5ef840b080e38de77a86570ca234fc7814b3d86be238471b8b3c97bf220c443888d110a3614534852717bd3a4663b8c7916e23a445df4ecf9f7e29422a1c5430cae1f3a754ce2d17fd3a5e5f88ad299df221c3ad86190fc62c746778eba9d1f39a474b8e649caf15a428285211d85294e2b48f26838b1794443874f0fe611340e28a529c8332945c780be9c671df47bf4e1d910e222c75186190eb620bc7ce8d7888f30c9c18f84789c1325cc18182fa971b169c373881a83432e340998e72833f067c0d088ba97c7351c7548d048b0729dc4f988830b063d9a198c9731c390b7e0f18be28393101c47640a39f620cc203fc07f03920b7c0514d039d9e222257bcb311a052666443865113310a6e5d08af716e60a6a0e6c1cd193d35fe2058b8c9a7b0c7c70e4d2d95ae28dc690c8691c5d234e7c28e1a82ab3ec40aa89b886632e4c5a98ba918422efc46983309a3b14fc29c8e0680c3245432b8f48809f221402780611475089e14c8226994b095c64fc31f11d931c60ac8e13186229a24dacb011f6226d47cb4be383da0a3a5cec5250bd615ac4234a6f937239047e08fbb039635aa434ca8910d10cc65628cdb184e0cc24dacf3b110a388c53b48c7840a056400f802119ae231c0d6415595863f047dd8fbd039605547cc40bf817e22424c9cd4319ae310a434ca77138e3e422fdc4b710d22c4a0a0cd2117c902fe05f88651112050444685fb1163169c2d28c2a8bf721943be882f0ff102fe44485fb017e10b640185251eb502fe44280bf085a14762058e22817f17ec28e888d0efa22244018883028220bc05f87c18a3e14946668a610db62114611849b1cde33ec4c088ad123517ee2fd87c08fe3349446445fb8bf6220c0ac842d0fdb102c446856d088e1494692849f0a9d17ee2fd87c1885a1e762058e23110917ee44280bf17b62b0c3c58acb15ae2b7c5808a371ad6220c4448141111a0ab45448a771e7614744ec89a917ca271c5c5865b1f0a1bb45868159085a218c60c840b190e39b473c8a05040a1b3424f8dc517b63ee42518e55158a30844ac8a37105e2b0c4f988831416250c5208cdb184633d45f88a31116231a470789b48a3b10b4204851d0beb04ac0f481da8a3b2214444842d132614742fa82090a4a3c2a2fac40911aa14fc3e08f5a8a3b02fc0a08883111a20bc44482ad04961b346118993108a10b4204851d1b7a33ec1938b23115a14142fa82090a4a2cea2fac8d50a7e3d6228ec82f0d9a)) (q (ReplayFast.packedGroup 6 0x347c53588cd149a14947048dbd03f2308c3f28ea4837b09143f28525124e35040aaceaf1a05036e44888350b1e10c204ac88d02a2025444886cd151a166444188910d9a14244c787e5169e028e2f68154812b22440a886cd131e2a343be859906ca22440a886cd106a223c2fd804f0efa36bc546859902ce0a745808885040a347c6c28b0b1ece0fd41fe80a3063e09141818d3d06620b0c08388b3034e0254149828d11462faa051c2d50e3e2f6c4f9865b11221b342fd878b0d8a2a342cc877d1ece2e2c54484f7161a3e2c5028bf1156a321c0278245142e20d44478daf02ce263c60c8ad7110631642958c27141629845d08eaf1af606f44dc80a301b60d0a295c8910efa1b721b2c88914c2221468f852a8687338478d41bd98ee31e47008365037a02541478343068e22d216ac205023e18ea14ec89102a21b34441829d11220544442877d05aa347c3f7429d8a1222444c78a8d0fca14942cc829c8a5736c432642d591221df44c342c18e0a2fc466f41cb99ae3b420a8c88d110a2f744458b0118d2223c448804f13e6196c44185e9190e1df42958ac31f0a05647098a37058229dc3f28d0f1cda1bb45658b0d0a4a09244e389e5124e2df43fd880111122e847578f57142e0c7c5028ca302a2221402788910bd21df4160852513ca1f944938889063e328c5ee852b1586196c7c28b0114ee343c73686ed161a3d5c5028a17174224544e382491596321c6348845139624640428b8b105220ac5988d7b183226e45f882d510021fec44184eb160227cc32d8f8514ee343c3768b0d17422e2c6bd8bdd1cda3d5c50281cb14163d5216aca891e763e5c5ba8be50a79054656b88c715be3b447008d6b1b5e3ec45f8882910563a5c27582d507ba013c7578d030202222418f820507ce1494441855b1a5e2c5c02c8f59068a358414389a107ea054216aca8910d2362c5de8be51d522fe42d08bf1190e22440a28b8b1d1e256416a8a0b100d168660c853d98b226d2160c885040a14ac2f4888b009e0c0c44788911db626147c38e31058214fc09481251d8a088405f831f0662051479a88b31d5e231c4b741cb809e223c4018eaf0a4a2f74441855b1b6a3d640e587a11ad6316463c8ad88583224429585e9110a013c29e8891108a07a43be888b0606091418f8b0b1946018448c80851882059c2d085a30c9e0fd41fe82c11a361b763f2891485830be41988e81058205aa327ce09024a370229ec889017e14f47a942c1858222ca295c8910bd21df4442888b009e0c0c447888310623c0c0b3858f0b32165c102852b112217a478185970b321df4442864f110a222c027831f16161b7444885e90efa3c0c2cc85971a361fbe55589148dbb0cc400b8f868c9f222468e89e88a571f942f685091ece14ac292854511122794679844f1382394c6d787308c770424122831f00b237341d28ca31b5e21ea0c5c205080e222c1818c7102b20ac40ee818b031a35922fdc891108a163c04245e9910a013c4458407111e17a47a680bf04aa31c22f4c04f0496101c181889111063c0c68f8dcf0a4e0dbc4658cf91de5095611082548b531ba436f89708a57200c4488f030fca165c53089ce829f053c3c542d79006149428f8a61199d0aae2b788910d9a142441a8493029a24fc5ab885310b63cfc31d8e2a853b2f845a742278ada111c79141c591122e7c6e541558a6233ca0a6c8910efa1b3455c404f82b2013a042c8911042206a03cc89110c61df440d404f80f2013c74440799122013c0e28887111a1df479c81c5112222343be804f10ca221c29c87e30a863bd432889d313be2224605824f11060aac3fc8c41110a0c7c042814d195a0a740f48c9f10ee144469d82d71ab60fd41fe809900f2222476d8226829b2fc44468891009e0714432877d110e1f8c2a18ef50ca2274c3fc882f17ba2e244f9865b1586234c7c28c2d152e220c29c89df111e093c605898d110a222418f82ab010a3104460814d0f162b2c5538f8b140a2e846bd8ad715be2a2451b85e910021fec41484eb18d230646438a0b1b6e316c71781550b510536444811f00b2082c0848231029902163be88650a72263440087fb13be222477a8651049e2e744cd8517089a17940e689a1188e021228bc4ff1335071644681c50a2b347c44241c59106221c448804f0bd2193c25b874f1dce11342f285150fe6395c290852b10ce153c76986150a2e071433c85a708ce1afc2fd85f90e4e20fc36e464f8c9e22322f4c82b0fde17a206dcbf101b50aae443889111161d6c3668a290c3220bc7ce87e3151a34042d287071af236e4155464f8c9e2224448888713be013a479c9df1111193e02785211106221c2f28e5711221fc4327856d1d8613fc70e464f91161b34417899c853707b45f1404f911a0a6c44388911c66013c447452b910e1fcc307864e809f23cc14d804f0a55208649a88208a57222420388911106221c3a7888d089a26f42958885044a31c412ac2b104a923ce446829b09bf1e94448429b8536101c5ef84df11e602fa26fc88d09be220c156888b05361fc226fc29b09be22243f8c407194a221226fc04f111a224429588828537221c44889d917be2234448877d190e137c51b8b011586013c53b8d0f15962b5c56f8d6b0cb63e143768b0d17122e4c7c688d31c8a3e2c7d28c19110e) (ReplayFast.packedGroup 6 0x282c1448f8f14ee39644e381510a4a285c4078b8b18d2101c2058fa116b618ec03e85fb1602200c60c8fb708f22e845f88f8b1af6316431e459991223e843be8f0302ce165c2cc8c2f1bf51c8630f88910816101c444870590062d6c44646e59d1a2d4c61089591b1e271c2508fad0dc91b9e4ef86e70a7e349a373c77d1006277c6898cc88dcb07245b98e5f1bde29e45fc8d6904a9187e692888d1f42187a36cc89110c61df44c3836c80fb14243f285251bc6089c03e46bb911a142474c468794f219864ad82548c7b2dcc31e464f96a63b3c153464d92e63b0229ec9b90a7918f67da81a1054e0d9231dc863165d188e44788e30f6a040474f407d9c02378c03e856d0a9617a60f581128b8313042a245a980aa326a2d0ca771f4511e656b84791e6d160e4d085448a7b06846f78ea906c914ae3c58a8918b6271c6f4448d9cb6221214bc2971d1511e67c78a8914ee271c72c8de888eb08b4416444f81ea22ea142ca611bbd09466b58e66839b07345818285127629e41288a448837233c658428985123e220a4cbf102910a9e5a98ea90e3e0a9a0a4c1491d522fe420d443194aa1f0a1ebcb5306cb309c61082d486970b345ee434393de288a16acd8f18260b520a0cb9f02810b560e481d51fa90a9e5ee8dee80db053c036429d915a2f4442541a197e2068214dc01f1e550a267c78f791f250a166408a8a84ab32047e742519902270a0eacc7f1f9d073662f8c6c8393321c58841a1955e2b4a0c5ca0515a505466fb897682932efc5f341139dee220a06ec7a7112102562f2890d1dca15f2026c891012a219402640bf91163b9c2f2852114a62672027c891105220fc412404d910a2244446804d111620bc04a86cd018a220c611888f009e1df429c8a8d13ca36bc0b385a50b4e350c05f8891009a222c366888d151a02543be85a70b4a14e406e8d1f13d103764478891009a222c366888d151a059c4178095018a1df46d78d43009e222468f8331037902fe77385e50fca37140ab884b11123abc44a831f1a822f3a026c151111a224404a804d01ba24bc32d8ac31f0a398c37688d31596013c29c877d13ca2224442831f02922a9c7238f5715ae2b7c51b88831dce223c7578de317423c641d38855190e0c0c463815919462f3c7688daf020206cc5ae882f171a02145ee80bf0b4a28145c58d1b1af607345a488bb03aa31640898ad91d8e348206ec885012a013429c804f11220544446877d13ca223c06e8889063e0524444831f1d5e231c76d896f0f862f3c7028de6829322446518ede81bb02540268f6c817f13b428b8ee8809b05440c588851c26223c1fc88831122025406e80bf0a42080c2f281091112013c1258303111a101c09a81a102b22b742d4877d11e6095409a8109073a013412881491a2a15c4032850b039109563f287a513ae3a9c179865d0cc60a6c4e98c9d1f52088c15341c98442040a0e2c44d11cd068609184071ab9037644680951122062c0d080dd1109055e53089d681bb384c44783f9063e220c2f28ee70736013c12a824b080e05641028331194a2c1461881e1038a1f94772828516ba055c1ee85a70b4a173c16f81c913ce03746c486610f0a188c3048b58850b32940ac839b009e1e940e541c985120a1c1a580551d4219020e2c7a51d5d0686027888f04aa36cc4428e1315e2384c6d1418b911a0254448804f0b523b7a0a8c88d1f420256448804f13e6196c4418b01012a102c0a88b9f110a062c561888d017e3e1410581a1190e218c6bf8c191ea604bc0998bf114ee343c73686ed15962c3473c82850e3e1b344178159093e071444281510316224444481a1111a0a1441786cd1736168c16b41c595ae28dc56f8d6b038a2ad40e48bdb18463ee45a98c2112b20f5c5fc8be51f8a362c14e88d11b8a37d467a82ab9416253214eca371b16220c366882f18462b5c5058582850b062c0a880bf112202542058885009e35fc099812f10c6222c0e4ce731c2630020d0cf4d017d062e16a888d0a12220c2f6888502a2222404a8891009e24dc43188031b8a028c3f2818b102e20542cc85971a7e29845a78623199a222c23c824b0391062e441888d05aa2e1c5c58151173e2c0453b8d0f0cb602541a18b4b161a35ec7c18e1b1c8a39e444888530fca24dc77185ed1b8a1494486884b10b6142447c856f0ad61c842468a511de6113c41887b119d208944318c191112200c4e38c59110a102c447804f19a2236c0ac863d0b8211d467687271cf62fc40468769156a26cc613818b040a2354446804f11060a74097888b180206820c5ca891e763eb45c98ba9177e0a145a98c2103160aac36c83030d761a1c4738ccc83172f740c58be5190e3dfa1a1c88d0a12224441885ed0b1e39f4448888d106224dc67e86e50dce3c1a113c5ed044d05460a8888c86630064463415191220254205804f1106218c1228885103e369464f82050ec21ba4445882f184624c40a882d5812a1e720a8c525115a3d64282857d02b20542161cfb11f5e2e847bd8b8a853b1f941018891105e124c05185ed0a120564523879f1a7e236c61c4151893e243204ac09502a202fc4448891111a1df43f2829d02b2360214ec525124d054602781511122223441786cd111e2a0c3be81591b5e22146a182051c9a06f4102831f02b2013c1228883080e))) (q (q (ReplayFast.packedGroup 6 0x221c4fc8309179e0bac1ea451583d60132177c04d111a16a4445893710d60bbc1f6888f0a2a221c7708d0116ba17a22d4c04d07da222428a8887110a07ac20385a9145e3c4a2f4c16711120e6c12b888518ea072a28ac515009a21ac32987eb111a0b6c30782ef0d5e231c428881d1a02344430c8e710ece18e416d886b0a5e374c40086530fba01344398d530c7e1c9c5ce85e90a9d183e435804d0a2a14bc44682db1ba6200432987dd0fd6222c382804f0e8a354c49c874d05b2183a49cc7271e42153a227ca7712263d1c4e38a891e763eac69643ed89be22321dbc1eb1271043608682d087670edc1d983ec82c305842fd844e817302e44424987861211e206fc0df00990396072804c92e322f44e240198036006236dc12b0db50f5640a83d51121230645e88c092b72d6c448494d9de222424a0cd33112124fe0f580b28f4f0c14026452b9cfe1e9a03bc04d00ee2242036c06d0a55046e7b0811a926f1c846cb41418bf6325a03ec07d028124d62fd8a9a925b17ec76d41438bf6050c650819b0442070413c48f38bf62b0c32d8f8491a31bb47368ecc919b3d3c443444f83d2113a465cc311ebd201e40388908f3f1e7c44848c78d0e224231ec63d1121230657b88908f0b1e1444848bd908a22421ebc3d7112106ee0dd889090bb217444848b3828a224242ac855112109de13b8890914724bc448487b9efa2242439ca5b1121219e641889090a33cb4448482d9e4a2242415cf19112120a66328890904b2144448482392822242410ccaf112120762f388909037345c44848179a32224240acd9b1121203e6cf88908e7b328c44846e193be224236ccd4911211b5628f88908d5f2cd4448469598062242306c60d1121193661b88908c1f21cc448460b949e22422d3c9d11121103e2d3889085df1b5444842db8efa224216cc82b11210a6e2d28890846b2fc438f8dec8463340c00cc019003a2fb2086cbf50db102e611880c88133224c2b687c311f2268404c40b5849e08bc34a88b4813f027c44285d71cb502be4e98890813f027c448873d015e1cfc3708741110a396c25d8e130172095c0f58407145e02d475640b99122221c6f28888816b004432640af8972123204fc88f081e2244422830904962d7439e8741110a396c25c84bb096e182c30782351116384c04f8221044622343978a7b15722a8c057829b168e02e204fc2351116183c1848885081e22444228e5b096e12ec25c83f9013e092c5ae873d0e8202d4442840f1122211419840b5911a29ec55c881d15463cbc16782ef056204341c28389015e0b6c05a82d8821b0c2472d84b70c1612ec25c889104961cfc3a08f0f074e0e0c09e8b470f4a3b4205ccd750c8102d65c881f1137502be30587c3021a04045a3813d1bb602bc05c80b5034908d64428e5b097612e439e87410469183e4428e5b097612e439e87410102222c11ac6af1119027e2078891108a2d7439e87410f1a2074620888d105e366c447888511161e3444883090496396c70984b71a2a02bc09e803b1bb6377406680b5017222240d2810b020225b44d6809f190a08d430782788c17033c45e440f8e7a1d04042888c87db103c1f6860a900f059c2cf8d428f93006400f80211a511e9e448877d17f5053e4428a0b1746053a3cfc135026e0db2164cba111122f744458b8b1af626e40a68c0505ba0b2460a406780ce01ac059478588162194604407f80fe30a2390c86311210f5669b82371e5d09c64438e5304460a3413842c791160f540cb82c705a51c1636f8890846308c44bf46eb83662fba36dc53f1e691b661698b6b0136305a343cdc7111918ee4458e1718861c745b28b3318823b2a30fc951063629d2142c2851121037e70080df11c10a16422882280f3224441782851bbe169c36d87c880ef223431d886300ee07ac42281450efa221c34381671dba01e430f884d0a3e1baa343c63b0efa218c03b81eb010221145fa8c410dbe209231dc8850c762114446877d1d6218f603b81eb0102102c7988eeb0dd22c546c881671ea118ee422859f009a01dc04081eb10ca3bec0ac8bf48c3f02045fa8163162a24b46b145fb80ee013207fc8871716285c07f8aac8b4330845fc895919b607221b2c18b06c907267078b0303921a1c06d45998042007416acc591c020b5223ccbb9060a11e444544cf80ee05846354479911a221c30c8e6a87af219454642899a1e2ca403b8ac2837f01a454441bb8a7e331a0bacfb1179626e20a8ca890b41053674683d681b7397c205893a80fb0d0c6eb8dee80ef01dc30f8407081622344488e3680ef224403b86cd110e036c122807d00ee221410281ef0c3e224441a840b111a1aec0a684cf044a059c6ea814703bd036e444807d03de187c203840b110a1664446407d8e4201dc6348bf114163d9463a807d1742221c50b8b8b0c3e2244407840b01b605d45448a771226271c78884f71cb23edc7c58d7b0a4a101c4468c590db23e847008c19160211e431e407d8c3e224420584070e0901de447888b110a1c8403b807d111901de30f8891111a1df44188887061207bc0228f75048a394c18f83fd07ea101c2058ca31f423c0c2cc8ceb1b22059c4f58b5d020201dc10281a703be06ec0df8ca1051e3ca203ec8870c3e22443908245110a0c7c65183091116232c60a81751512) (ReplayFast.packedGroup 6 0x13403389f500be039417c82f5163205647b082b50562223c4448327010207ac1fe83f500ba05246b38b5d110a08146a18eb500aa02e2033c04d00ce102c73f80ae80cf2214445803900d6306419387e505b6045453b8ad7009a0a244448f310f4e0bd45f8888f06622e8c1fa83fd03d6245408d8c690bf605642928b19146e244c5618f85185a38f44fd8e471eae2f745058c75142205247008e2f1ace0b0c1608c5906c9017e026803900d617ec53b891315863e146168ad711161f9416d81151742222460c89fb010214945ee824f04b20914129882110aa221c5c48b4708162c04634844d1c8a2fcc7588e2503d62c346f08a891e8e28245f88a631eae35ec7848e771cb22ca462c8a6f0dc901760f58067050e017c02e893e82932224397829914bd05062058e7f01bd0456292892710ba093c072c40b11d901ae035888b05b61f9439089150cce149457985a702ce0134127888f1166221c58c84df0bf61cec072801d00460084681888481cb0394757888481cb07ac3978d67010b2d74086407d93621eba035c04d03d60b6c01c87e50e422454127888f1166221c2928b1915e635bc26f888b0bf602043d380e500fa23e42a986d9153a06ec75b8159154602144078b5d00d60074086c1cb110901ae0f58bf5032e043408a806a821b34a4020893e80fb013439087e50a4a0b6c57980e51166221c4458081076e00e429287e51bc22f7426f88891166221c50b8ba11716013c1778b0114ee244c2fd8ac31f0a343c3768b0d1af626e402680ff05b635bc6348721122a2bcc4e3854b0ada156c2a98a890db23cec0dd8fad1f4e2dcc03e8e0b03423aa45208a51029225640e48b9917e228c2072c1eb05b6268427f8eb702b2203a027c2db0fca058420589150e7e00e429282db0fca0584205892711162454127804d111217ec53b891315863e140868c2d13f628dc56b895b01ca1304261854f0ab63d1c5948e3d1c8e3d5c40084c5104a074427f842f009e1c9c45089a101022fc460c8c69111e1e9c0f5815902820ff41fa893517de203c0c98d4703660a7c3fc8c5906be05aa072c1610816222c16d80390fca2454127804d0a4a249c44485fb021a28dc53b891315863e146168ad713f602045f88c1918d21e9c5ee82891c7a391c7ab80e5134213fc0f5815902820ff41fa893516d62fbc40781931c0206cc14f87f918b205ae2388cff059103960268a3705b61f940b585d70ff203920b5ca77009a0a242fd8ac30a4a0b6c3f28927174231a44ad8b0103d635ac08982c31bc2152c0c5856d0ab62944434816a821b0134445816108160b6c01c87e5122a093c2928927111217ec040888f16321e9c36a8077085e246403081eb02b23104443880f134207445b5810d1a9e0ba45e741d1898617020ddc7210cce25c20b5cd8b16a637cc03e85a082c305844458039009a02043d382db0fca093c06f8e7f1146175c44487f91c7203960f5811301c9058642a80de81cb05642e48583101d037e02680af9d622212021ce6d11a21acc5564039911a02bc2058039009a222c3908b37164223a40218889009a1b9c44840af809a222c44682db0072010c76c8f451109024e16d87e30a86175427680ae8097106420989708073222c446809302ce08ec02182db0fc600e42a180af0baa182a01cc09302ce222c026888d0bf607cc52a8a370476010c62c808115860b6c5ee8b0111e606ec0e88e03187a261450481fb06561e9c4598ed91f1e306412786490ca2195c37688d107ea22245d085a7161a2fc456b8b291ad63ec401c8043111622342fd809302ce08ec16d81d11c063b643248ba1160223cc561804d187a28247c786ed161a2f7451b86570ca2169c56b8b291ad63ec44598bf1111207cc0dd82e907ea234460c87a7130a0cac0fd8a6718b202040b580f502c20afc6c1888f18d20a64602814d167a0394196403992e600e402580b305ba223c63480df0299074609281d0837701340ec88f7037604a44598e20847701342058e7f0f0a23dc0e8c12912e5024e4458043111a17ec16d809303a23b6432488891116223415882b51ec20b6c026815919421e1455184cf12e6088e5d5888483a301342058e7f1e19024e1588f61009a25cc5a38c6b1282102c73f88f6808701340ac80430f0a223404988891006256a049c88b009a221c02281f30126038c44241439116020445e89191ace310478f40e38102221c18882451ca61ab2049c92d1115010e445823b0086013444686db125a221c022831103e60204059804d111a0b6c443804506222224138806b92fe2212021c125025208ec29f804d0bf607cc4458081110e0c440228973111a0b6c4f28d9504460be40e883fd07ea0b1c071804d0102221c0228311127e0b140f980930086024c2fd880304ee01ac21840439112010c49687c281c730d4320822104e61f940a18cc4808702044438045062224fc02180e307223aca11dc04d111602044438311008a102c390893f025204945bb897318022de45908c35016e2212111c8871116088c11d8de68b53310457243ed9c5e271c6fa43d5911a0bbe1ea82ef009a0fb4444886b05b617ec28a852f10aa1f9457986670e7627e4620881502b2065c63a872e87ab223416d802100460074177804d111e0fb4444886b0a5e21543f28b6710f619a4333873b1632)) (q (ReplayFast.packedGroup 6 0xc7c12b83f9073633dc68887e5113e3aac14e835b047e0d8411c823d1302123c3268dd101c60fcc44d8d4706c607c410c85710a92011c0e2407f809a0064442831f1a8a2234025825719ee01f47738c750f86225c4c0864d168901f602688851a8a223468f804b99ee344473f8a8d05b625340b3840f05362d9c447804d05b639fc03e8c75110a14e441689e9110e3b443f28b188047306400cc72100310086011804c8033223401082db00321b72011c2030f3e2dea010c04d00fe123200cc705004200641d3895b1119008600c865f11120e6c44740198cbe0064329888680330134184888f111a19a400c8eff0cce0374444824f02b20084149828d01090086026888d0032346c33486670ca6222412785fb02b207ac3f28021009a22343f2888f01ba22240ac8eef1a0234445ae84a7044a008a010c88b003e02040108dfd115e09d411280410e5e16a40cb4021809a01fc0ac836f1ebd0066026830901fe012c127815911120064149828d0e5e223408a8b5d111e043200cc0ff0096194c334824f009a01fc0f5888d00420064688801f06f60df40ed4019911e341c0808143003205020a1c88f02b20432080c04d11120564011cc15021900860268889109e22344478101003a008c010822b179e227c11f823904f200ec0a18d070466041c32082eb17050406026807f109e2234447815902020134446888f02b20104042c72f022a0212080c279044a2aac080801902823444445801f0442232a0a1c04d1882205468882ce828301344498aab044a106403f85fb02b207ac75b87b3163e1eb4237846d1342171442588230102064c166801f09190406026888d0bf605640f5872f022a040469487c3188235b449a410196ba223c0ac81010237069c4424115809a05640f585fb1ace340444540ff85b62232072c04d111a1f8c4c340e3852e013206fc88d05b638a205cc04d0022005c12f8b76813f2d0c501407f809a0f5404f807e816b06fc75c40af86962f6a04cc61f0602254203fc07f1119024600f8bf10e3e053200cc3270032221203fc01f07aa175c49b407780ee14bc44682db036a013403d801f0fca22540f5815917de205c6538cd50b8e33dc1eb407d803e39fc16d8d11050901de2fd888500ee007c67b804d03e6221c03e83d7111901f6026807b003e059c0da888d05b6312a03bc04d008a07cc1848d4c80d71c7c71a405f976e19b402f40678816077202fcbb70cd618ea00fc01f1119017642a829b081e35e2025c6670096230201cc04d03d605641018039124e04dc0ef4039809a102c5f9401f85b61f94292801f1146249c20580de803f017c035804d111600e42fd85250f4e0b6c3f2888900ce007c45e80770a2a013c20583fd07ea245458c888f110a0c7c08d80611232056444380e31882203c6b38231008e26840e080211a9e050c6f080b50132089403e404f9692221200fc04d03d600e42fd8a3714ee244c5618f85185a2b5c033806b009a222c040801f110e013c44485250f4e0b6c3f28913009a3d1c50681590d2a282458c831f1692223c02e8090809f2ca471e8bdd1112007c4438a1717422e2c6bd89b9009a03fc01c8a3700d6306444580810a4a1f940ac8bf1031602bc5d0801f171635ec44380390bf628dc56b8067111201ac561852511161e9c16d87e5009a39fc4158b19111e02e45b98e2f009e156c0a88a09063e2d247578090809f00e441588010ff6222c444888717e205645ee8a1717422e2c6bd89b9009a17ec04085250fca01fc29287e5180a301c39487231aa63714027854c80ff2d4c03f89a1179222240268ba101fe2f744438a17171635ec4dc888b00d62fc40c58c191842256473f8c69111e05640408bef036616644f58884817339fc6348889009a2e8407f8bdd110e285c4dc806b17e2062c60c8def054e2fe461089590392336c6028c0705c21cac7248c590a7902be5808d6b16e637bc1538bf9184225640578cdb180a301c392872b115a01fc282804e815f31a40e4407f8a9623e41db404f8dd63c2200fc0390bf628dc53b891315863e146168ad713f602bc71e8e471eae2fc400f8b011cfe00e44ad88010ff631a429282db0fca01ac445804d009e3c840ac8c190bf6020456187a717ba024c3ab87f918820b644078d2b1dae26842a5899b0ab62dac2278e01058631640a6401f80722b5c0578a371742094400f8b890282222c033804d0a4a1f940ac85fb05b6245458c888f0cde025c05081551109007e4448b3f15ae00e453b804d0512013444587a700720204035806701ca223c02e8c6911122fc429287e51e42378451b8ba118322f745378d6b03162dcc3278c2112b2072400f807e815f29dc144804c814305645e487c91342114204bc08103662fd45f784508123056444483310462072c5ae863c803f007c16a407f9cee3c2474a4067911214940a0882080bf01ac2fd804d1116149416d87e5064e0454444805f00ce093c12c8253104221542058f1503d6058c0ee8e2501d2067a033c88b00721f9416d806b064e0454444805f00ee22f402685fb010214943d380e5122a2c640f5888f00ba0bd408d83fd07ea018448c8159110e31044078d67179e26840e080210142025c04881c31a9e050c03f88f9127e0264112826b0ae23be4433405f91161f9416d806b064e04542fd85250f4e) (ReplayFast.packedGroup 6 0xdc013802911262134442808f017a046403084030a4a221c3f580fd029a04544ca806a829b149444387eb0bca266c035c5490952276c401806a80c30ffc443888301fa053444387eb1106179429085450a9212a44ed88830ee2248c2e1814f09060184425807d8c421c4a035c8870c92248c33e87d30d5601ac03e84830ef105461e883c2823322144ed8885017a00cc01a8887006e00c40138029109a046401b8035005200c4441888700660ffc07e80270fd621340a688830bca13642a284af029f191444641198fd6192429288030fa6269c44387eb110603f4491807d023205360b281d6829314842f9856b0ac9050e47882f88283216c43c4119910617944cd84d900d612bc3bc411782e6075a07ec74f01f901a60348546822b17c4080c16503b103fe2ae89110abd03f63ad876511160acc17940fb83d605940ee40ef910602040f580ac81db137444140eb865e03961f183bc81c71d9c3b6889c81bf0c2417980dd85720aec32040c987c602340d140c5907a20d41e240b98d961b3c3bc40b58d4e2222057c3e3111d029e4408626814b220422e40a18ad2140c2a6409f8056190204cc84f09161b5c240400b90ea002a04bc8710015024e437800a8123203400540859016002a03fc7770015000e302800280fb180c00140798bfe002a003c519000d01de289800680db13d4001406b89e6000a034c4ef0005019e23f800280c311dc001405f88d6001a02ec461000d0016003842b000900261f58008809b0ea4004404b86520022000c21b0001010e10b800880730854004402d82320012015c0ef0001008e0768000804303ac000401f805a000200cc02b0001004600c888d0042228c00840198032008c00f401999ee0062011c8030021007e4468019002200841eb829b00f100664428019009a007c44584070172384c7564021809a1234026801102b207ac401888d12b6349403340119112013463a8019009a004400f888b080e0c1408b88848023013401c888d05b6214468880df134224d46448e0119ee1f8c30c8021151217ec56188cf146e05640f589c718b21c7c0258a770a4a244c78886ed17e20044205840707ea0ff468489a700c2017448a84ed18d2223c5d08ad71602195c0218b29161a35ac0118e670102025c45d8d8700fa064414c822b015e0b2c120404b809a1c7c01c888d05b6214468880df134224d46448e0119ee1f8c30c8021151217ec561841b119e05640f58bf10022102c20383f507fa34240308915012631a4616888f0c92195c3288b0117422c347238f57004634d46c688bb059a0b2c11582990481004600888848047008c48a8c5917b6017c743814d0ce63eca008c04d00223ac201cc011110a0134443824502b2223472d8c3d063e3ac400f853f0e7a102c16d8d11111e2a0c6838d4306621f946a08927179d0086026872d009a17ec00f8cf70096221c3f5888d10360b6c688861900ba214401c81eb02b2080c05086950a4a077c5f9802101fa340458c812f02660fd41fe8d79111e0a6442781090c8208b4140835080bb007c02e83d680970044447804d02b2080c0f581df025e3bb444682db0fca00e4351401180320134442831f0096095c008878d111a39fc1bd88ed16923d3c414888b18a219344438d0107ae344438386190fc6039430686571d0d00464468077111633dc008852b15ad0046026801113ea012c03b888b016a28dc4428ba3141601b403483ed0bf62b0a034c0771116344467b806914ee01ac026804b00ee222c67b89570132344463a8e7f05b62a347d087e51ada059c6c187c30c4635dc7a5406980ee222c67b8069012101ae5ae808480d314ac0268885009601dc445888f19ee0e6c12b8c751cfe2a340b3806917162e2437081ca80d3013401188850022012c03b888f111633dc73f82db138e28dc5058f7913ea053c7c18f33174602d40368e3d17b60c7c7d0807f02ea01ac5f88e1b1c8e2a7c38f8e8d18422564546829b081e059c63480690fca2a240ab876317420d0c11a8e0f039a32ac518899314550266447888500ee222c67b809901232d740484099900e0f5a048c077111633dc688808585b618d203fc04d003237ac5c483091ee501de02580190fe1012e03b801f0096223203ec02302ea0242008c885040a006402688850022222c00f830504ae2d241bf8019009a221418f8011003e095c445807f1402021400c804d0022007c442888b063e095c03f8a01111a35142f28521111e01f40ad89a1069902166d9888e80ff0134442831f00aa03240528a2480fb00640268257110a3bf415a82b1060a0c7c63a88871bba28045a38d1502b61f9407d89a11ec63f1a008c019009a31d44428d45111a0c7c447804b04ae0e6c1fc85fb002201fc0f9807d02ba01d40468aa1076628543e180a704562d241f983790132227a03fc04d110a0c7c4468cf71a8a012c12b8011003214ec688837f0fca23b46de809480fb0064026888f063e223412b839b19ee344412e812712ae11d468a8a0113fe227c38e8c7306fe0b6c2bb88cc802339fc0268885111e3514446804b063e095c1fc839b19ee3444062807d00fe08ac042804d063e003400780111bba0ab41004085810a345479e815d1c26023405f83b3142a06a444380a5014e034c0db809e810b0064026888f0456226429085e51dce))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ebc0cf45198f0211da28ac78113f9127624e86f30de218c2289c6210e3201aa120c3cf04810e3e37a86f30f550de61c78379110d0d662b5856f01c50446088835884e3125c138450f841217dc07d45039106033466e41b5836a01ec23844f989660b6227ac2b3166d010e0c9804303290ac6443867f05622bea10ec229043913ce2f0862489df223c1f1899089c3122411a44df8e1624ac38644dd880e04d40f044db9156157202dc05b11091366040819289af24341a144cf94c2324a262c307113511fe23d847e838f2bac0e38aec8987223441887ac898307ac243c16503c10ff60b98bd887f70f4c417843e87e725ac1f943f592d60fea1f9c3f307f90cce1f98c628647258419183f485972d3424340918806024208ec11d0595074644783e303a103be441830501dd08562228214820b0ccc08241418ede0502194c329110d12b630c87e30cf5129e5958888891b186441d8702890f1de445585110b1611da240c8870fd6113433d447f970a212a23bc50109f111d63aa8b2488e305940f5819684b7223412d86250a622d3221ec43d117111be41983fa88d73034232c3f5183911862ce859b0ef1117e521838a876f2b7c57a419f833e0eda22ec2b307a20f22228c5690a1e1592227c7fb1002272221fc3e302be097210ac523042910ee1f98c6088731ee44478433820e238a157c081092a0aba082c131020910c62cf861a885f122430887788857016401a442980b22212208c7eb0fb10866068821881f303cc07c8a26881f042c1a942d187a20b421bec88b106a0df2196c94906590e2e1c58966855328f446f82a8854f28f446f82a6881b28f446f895d15c10a1621482848513252414441a192920682141c94905050ff61c58aee87f70e2c57443f58716314a1f9c38b18a90fb63ed87e11139062e5da818b176d0fae4418309007602a21ebc88303d626ea1eac61710950f1e63b87b918f10f063b58742810702040418a56876f2e844448bc3178a2f1a1d9c1eb08062dba1d4c6490fa50e2e62682cd189d0e1e095839b070508c62b6852504610dfe431877d104d0b16446888710960b1430a863315f50df6445861d0926295a1bdc39d07050de63fa888c86cb118c21c823e86ab15a4287856681130d5457d4071811201c20a0c84302810cf619e8548816b222435880b486c3204c40887ce86730ce42a5435f928e258a1adc6b1065505063ff814086af22343be87e30a0e26aa1aac9030d01039e245877881c3287450d80e101ce1f0a1a8cb4d199101c6038823882b7001420f843302b50d0e1a189810e210d36102811686972224355884b0c421aa21a1c90909322c8a19ec7df0fd2227205ac0b5111108c6118833992161522196c28913da2754140894713ba258a11dc5bd109502d611d892101690cae443844b065502d64448457100602d2195c7eb065329cc48e867e8477222422b880304750c4e2458234837f221c355884b0c2a06fa188c4910e050c3e243823485f3112c53984650a910bbe3bc843f117100a644589831302124401442e982ca0b861e883be85bb222c30c883b14ad0b6e445883b03e102460b98202810b021404887d085b3110c45c42d58a6e14cc3bc42cf8ffa15bc2b042cd8672223a165c0f5020b041451342c98a521dea163c88b0c320aba162c88d0f661ec430a850710950b062f0852f0bb90afe0bc81770c810ad619b83350c81080e10181ef023e0782158c9011106011c158874701523662158c2b10e960c4c44542b18ea2221a157c88b0e8e295a154c95d15b50a9e4aa8ab6853f0c9c3b9418b855e1ad435e82a903150a6e2fe845e852f2024315428d90da18a20d0c9b703410a0e4db8282851329c4141428595822b520d0ccbb03410a0e65c81a0840332dc1004281996a080213cc7870a02165c27c42778ca6196432489db05e109d61828a2c84e3213c242848080df213c046806e81e321dc097810501e105064548140817b220c25780bc813312e42c9809884d7220c26d890709c109761e288f10781094644c86428483229c206423f89ae220a11ec895095908ee35288888473213c03740b18162220a061c0c3110908d64278480846314943f5854a84370c3c3a382f4842f22a41fd8410842b21343258459087506860d08cc28403068466041f1911618643ae86f883bf0e8c1cb889a83b722643e141d182120d5a0e6c0dd0791072620181e0838b1b3436880e4836306c40d541c38742048c1c1417d82fa05ec32041bf910e19243f1868283771b5c369877883671f8c3c18914834332fc1e98cbc833f2ebc5e18bc5176a2edc5d488eb173d0646443844d0e9e248a0c5c84b112a1f0a0bac7590ea622720b5c15702cf197c33282f282b715840ad8ca882c31bdc445415b8aba01dc2b041578c9205561848886815b1794056414f92fe1f0c02080b2812f041c0d140798c6e01e404b889c829b0cf419d864082330e1c1c5889a822b222c37e891f0dfd043e447810f005a0d5207ec88b109612144c086fe8197212c44c897e817b122426c408f8b0e161444e4025804a032a036c4ff111901ae38a89090e2501a6036806880c717942f8860711b101862f281148053212c3098700804b0094031802913e100de47783c4806b22241d0828280670f1c46b83bc806315242548546805300cc01a80311106) (ReplayFast.packedGroup 6 0x23c45a4403d824200f2045c88501ae022a2f8c15f030206aa185c5f70b1217720a1c30b028636f2208c4111af917a6159893c896b05cc10281c8896312c425a87788baf1c7459945c3825203722dfc2a9146e28822cfc4030b3b05cc6c2458d99422a12299c4b91a3510462088af48a571df44d544cf8cd2199c165449d89c21de2208c5bf15ad0cce4358e1083cb0ccc63741e183ca07821f8cbb50d722eda076c0ed16c1058e0fe816303c107fe0ff81b087bb0ad401941f587e20c1c0fa43c1856a10fa1afc16306bd0ede57a83b682db05a40b68640833b06740cd43b797522c244a28b9286ef1f4c48b87d686eb213c6bc4201840236a2120c82f104d01ce039823883eb07d4120432d95fa10ec596832c86e707a40b285e886e307a4295436b859a332444643178bee2cea0fbc1f7062e090219ec7470ca61d0a16dc3090fc620ec16d8275091635e424e427b911a18643f1883b0f5907b61e683c483af162c2c6877882931c74612403983ae00e40ec404d921e158201dc04d06e20dcc01d82bd006602ba01dc373007601340a4837102ca176c024888d03da0fec44741ed8be214bc1d3803b096612bc5a687e50fb20dcc1bb8061121a3714447857d073612fc2a2888909fe29820a4c37706e6018e442834c809b013436680630b3e181c4464063874e0134432888f07362224292803b188a0edc1b98375096e22144438dbf095e0e641ca837710ca0e9c2eb8159150e07b46828d4707ba069c085888d15263524530403b807601361bb8373110a081446a403b8076018c3a4876106ea0dcc02686e905e50136447803b10ca17c468685e500c61d6c1b583750ec209ec0268749110e33e43af8755050a22140ac839d073622241cc852f06ea0ddc1b983a7168a36fc543832703da34146a388a507ba33b40d38a07021633c40a48981067a210c388433d8e4e0cf21dbc64908210b86244894a80c705641bb8373037e17c40318285111a00ec2f885250d9a2434417857d05650a166e2888c84e711343f5803080c7018c1bb8373037f07e42f281d880c7223c2f8803b06ea0dcc1cd888d0d9a222403185250fca3124486882f130215f417982750606221c0df848f0a45018e431865f078100ee1bb803b06e60182025c413099d00ee0b2803b111d010e30c816080770dcc1b881c50be214941b9836b06e2223448687e51892260401d839b11120e641ca806300920dd402187610eb633e413d854709fe09cc1ba837706e60f4c1e689ff0c22012c0cf860e84e70f141f2860b0685067e2ce85fa809707645a2804b1a09010e29287e5189224344c08115092a124c247884b037e144c61183270ed21dbc1e9883710720f141ec82730086067a139c7270a15067e26282f480770dcc1b8803b038a223a01dc37306e201242f8836b06ea149444783e3007603144468c230fca1894624890d1a961d8467c403b95ae17c453b891311fa0a1451b8a7f1b4e2b0c5678ae315f22a543068a891522271c5528abb076e2c3c4a7895f0a4a1c7c5f8837306e2018c0248bdb183232cc1b5837506ee0e6c2998b9f111a31641e987e518922434611898119ea352c4ff87610eb633e41398887171615144b489a10f462eb41708c79153200ec50289f3156a11bc5058c690b8625ec0cf460f94c2324c3bc419f95fa25144e6819e8c1b0dc41b5837506ee0dcc1bd888e8c170c9c6de4063911a0dcc1bb80630be205cc1b983710d9214943f28c49121a1d2444783e3078a0f4c1e8857c81db10d40764607905e1df4432861a8c0b2604389460390ee2984300c4b3188e02e46dd45ff8ec21d2417945358a6a144428c45fd82fa0ef22fdc49b09c117c61b98d39110917a610581c88bab260424781148b7712dc2dd45c78d920d0a2a0c59b0b3a29842308b4d1b7507ee0fd81e088ab18443bf8a6c85bb124c16e42838d92171a0cfcb9f172a067c5d48bd718ce2fa4141443d96ca1aaa1f4c61114ad0e2e22a8541087a1de2141cbfd17aa30445f2828286bf03d4513405d80ba017c2b042e181d630fc06e404985660b82012c02500910a0e5fc8c21181a10ec2328c6f18ba31fc636828318f636ac4e1835f05030a046d442b7856e27845588aa90716278a196c3e906590aa64f08ab105510a9e4f08ab1054d103655889e108190b763ad82dc8b8f197c2e3436586ca26044258601166517264c0806a85e3265c17845bb910a369211dc70909c1030e2dd823a8117022c061403d807a014a2e3c74910d612dc1e045c590d612dc2ee45c3956227845618979146e287a261c501098517064d081048b530ad41e445a78fca35ba2d0c02d0f851666225884a850b2ac455e8284885710ac4444463910e22fc23189250d0111b644586c90e922c9a033c06708da1bea2cbc315110d161e21d8c6e8b0b14946b743b7958628dc56583b68b07081409581ef080207822b2c2bd05e1157e445875b092605822a9c5d91601150e2c885930ef114f644582f505e21d743748a348a77125404086fa885f222c4ff842f022904e62018c0881e30ad40784131826204e406e412d86320c0417a4127825a049c06e4533865e10fa298c1e902ca230a262c2ff09890b6625a82d88a57059420181d88a53222c249888b106a295a0b3c649110e0acc181816680a7014c512452391061d6c2268b60833f)) (q (ReplayFast.packedGroup 6 0x1a12300cac90a8d170602d8b80890f07a424345bb85663b0226fc425083e108c321447780b6349406042db8b2211da0cec2db111505c60b8819c83c70914336416383c6058a1d0c32f09bd0a9e15383a08a97152c4454507884e141a2d7c8f10c51161634c860c86ff1b7c1bf4143882e050a255c4ab111914de401858486d70cbc1b544f98a6e13e2022c0451105021e36780868aeb15d444545a78c72222a0a4c1491115150631d888a8a1b162431e43bd866e05dc61f4037806e0ef227dc601111505760ae860687170cd41c5419f8d9e067a009c00f0025120e17881d0813f1fac29288048003000400f809e863b120c18e4221844a088452c888a89df20dc41c889c85ab143427d82d4828317e40a044df87fe0f8c22e41ff82be07fa26cc49909bd0fae1f586408957142441887b0822304441a7447383d60f440b284d8886705941e88bf487cb13c425588f8856f223c1f18432843f0f9442283bc843b259422f82b71da902ae10f821c8083220c02080cf015510ae3b5806a8853281c46d85ad0b5e2312208c1f309b11036084820f035d090e44386191379015e320824300ad0fbe16687ee87c3149c2d343a19ae62a045488933159a103420882a481cf1404073438991061d6c05e431d892e08d2178c2cd1c510a966b98a81152224cc4fb8a390c4e2b0c134cdad04c728dc6b84217871a0e1a0e1caf1071a0e0a01ac2570069053644387f31a1504161528b3881f30c741f0821680a703746d24035806a2214107815f0742223c197810907c613bc43e40358386220c178888d006a0ffc141844702ca22142fb831f07121f9429780530bca04142ee88e50aca15042e0888e806b0ffc01a844680a70e8425b88850b760c7c09882bb05720bd42238885096612bc1c18b4d04da014c3018640806b0bc40e18883006a05342fb80f8829b0bc41d08681029a221207cc6c9033e0e842f2867d0e92041429781650bba04d42cd866f110a0c9c21480590416098c134802f08e6339c4b780f901b9053618f8b4904c610aa01ac3a1096e221402c831f0b7600d417a81310576098c132814d070507de1f781f68cdb0c2406e8ce688f7084c4c542f18e5a221444388830eb622343f98619089a248c33c82f10bca02f418f83ff085614bc23d8a5d0a0a1544278866d194d11ee441847b1c7215d2178c8830eb6179422680bd111a1fcc30c86d10d962b2418f83ff08560bc436086c7091e1bbc749884a8d2b1784284854c8d0712442d6461d892215ca17cc2f9110d180636488370e362f322a5cb710baa0f1a285c56d0a95115641a8028829b00bc0a6410590d60412047c71b011d04160828447865e223a082c447020a070e2608884820b223c082888304ae10143e387cb074204c41c18885063e016417a8dbd111a3394136826300a60a1c06e88770c0104164418257080a221418f82f51b7a223444185e504ae101415c87c70f960e84098838305660af43de852f063e01640e18ce5071209b41318053050e037422a887702da04142e086830a161de427884890c3919566e2857c888f095c44284051b49070e441805f088e070c3e586548d07329c4d08105111d03665f087788117221404580d88d0304d420383828a572684295408f8e2e2604225808e862311946f8428b8d920c42028c7c312de0144145426b89221bea044c089110d05a619781ec805b00b44bf411d82d2047202fc44704d6017c2a7467d826a0e0a047c08f0a9119ee1ef83d9168519ce03d80b08b83213422080dd0b82151a337c86b1a361d0a336c953169919ae1f18c3287130e340e141f7871207da260c40109811996443844d0fd635e433d44c1826a082c26044779076140423b84930bc6042c46d81aa8cb32ec40c545078842141c2b940d981b21f0a2afc92b0abd19561bc838d1a15193e30c86848c9b0dac1de4645859a0ef2321c48f02f518fe4c0857b139118f62fb85390c790e2e129838a8c7b178c2e2445d82be117231dc83b029113e622c84f8829312440a446398e3a1214612417982f201ba188c71d06210b5616a8b548b870f3c2e145d7909a03722bac48f0bad15ce2c480c30b590efe1e9882f077d08e62b98575113906760ce8238852b016c14a82868c6f124424c823c8c6b012447a81508c6323d41df462b848a339a314c2b905763852100c0dd01c9054615981508343317c6368c8118ae0684721820112c5183632e8a610d361832022c045061202a20cbc3d10102065a2e1c3cd172107b61ec81ec86e704942e1411f823e0dca100c2011311189e5618acb141e355a0c4c3e302be10fc0c481a6819305e4064461f87b20f3412e40c9841e032230ec9810229186e24a8114833f12bc0cf460f92de0a1a306c51109b50dfe422837e8b17218c5988d5e8b072724217438b85722e0a0bdc84b130208f20a1c4b308260e2a078c7490285004e0bd801301e104e60b2813886cb0d94445453d91da14f2056c1f90159012e20a804a8a6b05cc2c144298ed62224193842914750e4e166878e83eb0e4c0fa44638b1614d216ec2dd11150b6632a82d8886b10d423140a580b60292053c22f014d16fe2df89cc8c1705cc2c6460780ea01ba2fdc2b3060a2caa01ec24d007911d60bb817918010c4e3b48474810f126c1894073810e01ca090c11f1ab9035e12283091b26) (ReplayFast.packedGroup 6 0x14bc21b888f066e23d40b6883b1c760bc42e088870922155c184810907b6165c1dc884d0a86236c08d416d80660b344458305056605fc3968033111e222416689fd10d6102c44584f505660cd4497852f09e605b4232417f91161f9428485bd0f5905b60b6817f049a3c5c44340339112100c396892f111e0f8c01982bb057210520a6cbb9061205322a0c71d0922150402186d10d31155e212861c84270f7c10983248193042406445338a7221ac3f286950ab6155c6b787cd0efe1e0433485330b4909ce44184b70a5e09ca296c52d191d19165c58b728c770d7444d462f8a72200c3e64015802a05b21c6c88b13020e32300c8650d350cb66108cb3065917163f187470c9d122e34486910f9910a62f0886b0b26122c04c842905810f6e19b85c482470e74197812287930f6c1e44037859a1df401b45738c022d34245838d0e3215ca1c6c48b0d9e3092091c123071918164c08e6e8bbf2edc6ac868b0d1a18122e2c41305e51706446852f0fca14243178e9c867b00f406e41bb83760cf22dec22505a1005e19783ff0401005600b8015180239ca21ac88b0d9a10d21bfc83106fd11ee1ef832108f5165e20980de81b32b2406c447d911611f4341455f8d9a209a181c2b3060618aa1dec3bd18b908c6225823089f31b2401444f1844622b222ac883019a19ca168c08105a110d622a888a835308242fb81a88163220c4dd80b1086a011c685416d82da18d2268c49509a210d21bdc4031f350c5e2908316826b04d41bd43d987b20f34360446587a61ac21c6c38d0d5d07660fc85e103b110ae44581bb022902a60c680a8882b30ec56344138806223c1f1824d01ba092c122888908ea093c4018525111a333c3228ccc877b11947ca4177911620ec37d414d829a221a04bc177012d0c2e1c28d0485bb0f8c0af86c68347281c24d8885040a05cc0d142a7854e222a16ac44516990a9e30c883b0abe0b720cec3050339098e209863a847f0a9c131416f847e220a006c00d02dd0a4620186a884e309342e04269854e09a202fc05f1105010e021888a848f091435c423d884e10aa0a1c4150285088e36782708407126411e41e38f0e0b520a5c64b09f103d629c8f348093052c55f80f503c6080c54b80490f11078e7b78a97185a2b440f140f5959e237454b86ed03c5021e5a689fc8093080c7228b01158603d47b581590b1207ac40182230bb6012444786a7111a222c6668463010e2982111c52f0bc207ac1858223059a0c24446888f0fca142428a877f087e3d8c62380a8844727f44464049880a14bc2c485e1059a1f143dd80491116021c44682cd0612223c2848b4d087e3d8c64980a9831e02a2101ce8303c705642018d7315023a147a3820314ed03d6123888903c609144898e3f0446035c2018a0901be21fc7428e8315a22a5c4bb8acd03d60a446fc80f4852304bc56e41e3910a091c4898e3f1eee222412389131c7e2afc11181e305222e8c12389131c7e282c43f8e851d062b4454b8977159a2f4c28689f483c72b0c56788dd152e38fc5618acf0dda07ac4448165040a100c0e481e3025e3d1a148cf71048f22241228889044635cc5408e3f157e3da41238f4715a2237454b8c2d0dda25dc5618acd14ee0ef42c485e10bee171414843bd8806037c07ac12501ea0ef44474247812229da111c223048e35cc5408e3f157e003453b8e8515a2237454b89771bfe37e456644499a361f62080c1e9020110d644189bb0b2e2db2208c09d1d3507ce184824b05e903de2ef808e807f10440f980f70f8625fc01f41db999638640ed8cf4808720ec021423d892216f438e823c847f221c2248435047d12a625484f1194d1b1e1e886c187fe0cbc1e446bd88023ab235cc30919cd0c9619286b58746262a1bec88b0d9a0df2359c5430b3d1ac641883c28d5f092c1ff83828c03105c20987f3088a1802356c1f90bc20772354c31f05660bea0b7c16f00dd1a9e1f1840502be0542352c32f0c79025e1f18096820b041414346a3910e0f44351888c807f00fc05946a38fc6342c445469b8efa249a110c22111191a665dc8b2a857f0afc07241e183fa0782342c3950732226a2d2c543160d130e261888c8a9f11042a7411d866e0472283c3d1111a38ec44544af8bc6124c41d8506883b12cc25782ca86972224324834a85ab105420c841d0b4a0b52340c40100a5189e4458a3518a2189a2d9c5610b66158a33ec88b0d9228d2267c4cf19c509ce4438653110e1fac1394677969a3afa23fc76b06850be60b9863c84e7220c443874f089a09cc17c847e8ceb1b2444586df0dc60ba2336c5e50b8b14bc2e244c78992131c08a464387a614c231ec3e3006d18ee3f284410c0118e6445808107a235922ccc7fb0fb635ba154c8891742355455642638552098a2a4c6770cea151a298cb5d108a0f12256c4430959001e25480070b590e7e2008530829b11140a64155800a107c4568dc30a92220c225815481f3081c1cf80f88673166419c46378186260431b884a876705941d943398a4a22b419c442b93021884364842a886714d44424261810210ca012c2610049070e12581c28c63092c6ca408b943a022c50d4629910e1d1c68546278df627fc24a80a88b770ffc12b85ba8c1b211412043c38c620f0a120c6cd0efa0902303c75b089a1fcc32746038c26))) (q (q (ReplayFast.packedGroup 6 0x316409341a19302223c0af81c507f6308c2be884b0eaa1d7c24c8e6f108221242dc84148317100c0c5414b8a72200c0a5835083172224446803b00ba220c16e8885033e38ec29c8803111e0f8c0af85f703d2081425a81250252037410082b507862994166808d030a06bc085855d08b21184164877882a307a42c6412798d22fc45cf88891cf2281455a832b06be31dc63c8b710cb22efa01dc88f00ba220c44482dd02a20ffc0af86a5024e17944468ee7065e07141f183c507a6308c0b480eb0506371412582b9057622144c08d4b07f227fc3b08225007630c47538a8506160e0a093c88305ba223c02e815f111205441ff832f038a223435283e3078a0f4c6118db307fe0f8c0af832f078a0f3c1e981c502d203ac35288030506092c15c82bb024e005c0e1827100760e541cc822513fe1c7445685390ac2158c4428209021606c46df889a82a3100c5f88c6900ba057c441888905ba223c1f1815117b614e44018ac30f162b2c32d8f850dda2a9c4468b9f0bca062c0d08993110906864dc8d7b1716052c226838906a1062e4f9865b15863e143c586ed1c362b2c5538e471cf201740af888311120b74141888f07c605445ed8a0518b2306429c8c8715ae2b7c51b871f111a2e7c1958b5318ee31e45b88c2117621edc0c5858719ea0c8c5fc8be5177e2ea40ad8b8b172638bc5058db682b7222440186190c92193405a86d10765050651b8e3c80d3308c425405d9a62220c44481a100d2046c16e888d00ba38ec4e9405d910a0b74446882f034221942af806911063b9c4448457084214e4401805d11120684446888300d217cc2fc82dd105e21942af8ee70a7220fc68f86010fb61f841f689c90eaa139c0f1405d80ba056c2b0857b0af2347c30087e1028218fc18989be83c71adc3b48b2480d322140d088651112220c16e888d00d206842e781a11112223449781a11112223444182dd111e347c10e40699162277c44388650a721df44f2882f1006157c10286cd1c760a0c201842900d2347c24387cd0252049433180dd0bfe15f40f189e9188e08ec217406990ca17943f28b131b8a311c2be896d097e01a210ec82f10ca1df42af85f90a72179449785ef0d9a17446e283a10afa308c41f875510961c9c1118f5909fe30aa0d0c889034210b4442821d080e147210ec1a1077a22343be88891006220c16e882f05d21f020d0c21d0342220c0ac84070fd906860d0821d880e1e720d0c88505d22f6c561878b15962b5c56f8b01146e35ac441888905ba22341568a8914ee3cec1de89d913522f944e38b8b0cb63e143768b0d02b2101c4318c190816321c7368e79140a0814366849f1b8a2f6c7dc84a31caa2b1461083f3146e20bc56189f31106282c4a18a4108d6308c67a8bf11462087463481e503410ef62038409077a17d222fc20d1685101e4468c1f181e22344448bc1077b0ba4441888905ba223415688850496101c0ac882f040a29ac3668a69093e14fc09e890d1b8a03742ff857c87671d6c22687eb0c9215d4355860310950cce1e883e3056616a2174c88905d222343be83bc81ff11dc07f42e9910a138c52582dd911e2234444845f10060b7429c833311160ecc1748403002b00542f442e99112200c29c82b3110e19241b587cd080a0ba222fc88b0766100421dc16507b50ece4468889076624bc16e4429880617a21d9c7f7080e0eca20bcac3138e383220ac72712090ece16e888d111622241d989df110d0b7616e888b02ca0fde20183db8c6a223a1dec4031006059c66642dd8fee22241de8803111a1f94292877d0faa102c666824f05ba222c2f4421d973e222422f821d0fcd0ef6445864705bb222444389d9110a0564203888b14d204f409d8973111e0b720d0cc6903410ee622c81428767092c2f4437f911a33a43088f0686472b14235846f18ba2c0c6368c810645068658181a086233eec18842d598f20caa12dc88d1076186467482d504b50d6e443864906b50d7e5f88fb116a630841f98be506bd01f638c807c83a3223c08483e303a208cc2d0435f98b22fc46348bf917fe30842c38b0306be0c8a1b4cc69111e39942c38b030512397c1408c5718fe320463b8c7916e231b41b48c5d1e120bda019c03307650d7e634888f18fe320463b8c7916e231b41b483bc806700cc446432385120c8a196cbf91f7e37ba195cab516a611bc19643239cbe315c14042f7981a0c8a168c43b15fd0a266598288850332cc14042c59772102c39b82f685431504445400f801e0d7a131c41704c508f632985c4831f163c1bf417f87ee11ea0b6c2d11115050e259852c800b001411e411b8cc6050a048c8870c9202444254015849a0052048c6ab065500ce019809081b32c7c16240d7831e02c2019c40302da20ec447852f09e6011c3f2850907c600cc06b82cd0efa1dfc3c08c8502e610a41e280e501b20b9405440d78e5a00cc435816d0d92046c41d852f0fca17842848af31d7e1cd4333854308fa1702019c88f0212046c0b6803301ae1df40bf82a081af1f942f085090a5e10dc019816d0236035c44242a1859a062444240d79076223c1d2850901ae221c2a084830f720a820bfc17f110e035c442417f90761f942f085090a5e10dc2b9416d9116100c08dc72d0a6617ec019c72d111200cc16689fd10d6102c3f285e10a12) (ReplayFast.packedGroup 6 0x6f401a888f074a016401d8dcd041e042418f82450cb629dc6878f83185a220c1f18ac3111a057c51b8d43013a05bc0d681a51596022c02882831126281c553822f0aca31644f9865b14ee343c7c18c2d1c36391c441888b0506306456b8acb15be2fc44978e3b0fca321c2f2871f17b631a44478dc51006260438986a10d1e1a5c50581430c0e0ddc5088b8b059a1e045a68e2f1f160fec62384e100ce3ebc502879505a906f6446840302a2148418f803b048a220c2f2888f07c6222c773820502e603c43f28dc504860b340de80a310760b6c05c80a0837b223c441840302a23b9c0b9803b048a0c7c44580f10bca3714121832f190e3164166865b14ee343c7c18c2d1c36271c5448f3b1f6e391c56b8df715be148438f83e317b631a45618a371a86335c4348e2f153e281416181bd10ca21ac60c856502972fc40a5424391160fec0e2857c843b3aac2be42178c2205da0a8c03b08060544435824502e305cc0b8415182a222320f1c32f042d054618f803b048a223c201853907c607d40af8d1f161608140b884871e6a1ad439881251d5e072c06e83970c560bfc6a381a719da0d2404680ab02a105be6a1841082b31d544df40a19116124c0508dc31305055612282ff03c5001e3f286cd105e308c24985ed0a121494779854d086e12fc2948d4b0c2234fc00341218a4a1f9401d82451106207c18f8c9f041609c46de849f02aa195208cc7271e45013602685628203197433185f70596161400a40f997262ea45df835f111902f65a6860880c714443bd403b82b2221c446888300760a9c05e8063080a21941ed40d996360362031c0f90202018c44488871f0104060808883110e00ec446839f170d040644380f900c622243248ef51119018e01d80631106221c3ad80f90d9a124c446848d017a178c443888d0c32220c3ad849306ae05bc4c040f9911e221c446888300760a9c2018634817b02f4443803b11062e1c44640bd8b3e2212031c88d1106018c1ff888b0076221412b82b3110e2e1c07c812b043a0784447832f070e04641e583c880c7223405e88871116100c090810100c5048678e8caf1565018e201853f00c504064458887017a223444285391e3a32bc2018c9e817b222c1fb403b880600ec05e88891106222c52440bd9106221c01d888b0eb6223430c888f048602f444388850202093c15641018202223c05e88851106223401d812104e60582121c2cd04860fec0e28e5c8243221c445875b0efa219441786cd110a3cc409082ad8ca605c2090c887111618643f18e6a8077040415680bd024200ea156c88d110e223c1f1803705661b1c080863510ca117419b88851e02284a139c887111618643f183c307a62c7c139857682e336940b0c37303d22a12080c0bd110e223444187e305d20404094888f0c6a222c30c875b03d216bc1e183d30c6a222c07282cd056a35b44648171092a05844958a5684e7221c445875b0c321f8c58e8afb130218cc64581608487221c3ad877f0f021de46bc84ac8203040405ec403110a221c13980bd110622344458ea30eb6113412187f3055a222430c8679049e369417082bd0a8a15d42928de109fe0d942348d7884e7223405e888b04e62214170c883040a127a05ec88f017a18d2139c883110e11343f989990eb62d841708883110e1d6c30c87f3089a2d8464c848909fe199205ec403111a221c441844d05d2179405e8885111a0ba413982fd111224bc16e40bd91163a8c3ad80bd1a2e35e217ec8650efa2d9c64f42e9911a221c4418317110a223416e82e91c260d34189801502660bf218bc88b1a2e3872189ce130566369412c82fd8666223a174ce33110d0b761d0888e8387095c0e1411d823a0cf2164c2b9057630ec1bd421d86360872139c8830bca09ca134cac304d109c60f4899e84d3387c0a0423b88022e3a11cc1650c69087617e82fa83c70c6417a41c3827604f434041af98fa0caa0d0c80109d5062e0ac8150802b100c00a888482b73714093c5d5109501760758a6905760ae461840158076017400a820502ca29345358017111d0056446865b15863e143c586ed00762c045868e6d00ba059416e888915962a24441818b111e068453b89c7085a1f942928f3b1f2e00543a48f351b1214dc42b885f169a1e04244863508561c5c38d89810472246a00ac889055a223c60c801517b63ee42928889055a321c38f8165173e08141f1849f18b23714093815b0c89068601d8e228317223432d8ac31f0a1e2c376803b16022c34736805d02ca0b744448acb1512220c56b8a3715be35ac7118a77138e1f942928f3b1f4e06843a486c91b1214dc44782cd169a0f8c31e83c509120f4c4ba8a571262062a0d0c71f11122e7c73382ad1f8a2e5c5ca8ba9190e059460c888f0c6a31645ed812683171e6c4568f588077220c44482dd111a00ec156414b8a960caa01dc88d05ba2224441803b033e052c20283ff0c5e1454530414b8316222401d83170a4222344418ee7111e0b742fb805d050600540a5832f0341052e4f9865b15863e143c586ed1c36062c4e38a8914ee3cec5658e1f0282391c73c8889111a00ec447805d1106221416e8283002a2f6c5028bf1033e282c60c871f173e321c0a58b8b18d235ec0d78269199638642728e01036326e462c832a835f2e7c7dc8b931752)) (q (ReplayFast.packedGroup 6 0xa3c1c88287116a016c1a385670ae20eaa00ac8890076220c22182d9052a08f2009c88d00260594003888b110600c421688030806017c00a86cd19f620bc03440159106001c018842d00260594401840300be14943f2888f007a220c0038031085a004c0b288030806017c033888f00760af447283c3063e00540c68bd8807b01bc15c82bb1e82013400a85ed007a1892037c88300ce222c01d88e507860c9c18f83d3068600542be8849108217b401e875f0eaa0462026c883111600ec18f82451b7a15f402588371072144c3b787690d421c9c026406791161d2400286c90095017e292850508a215a410488c91eb1012e093888a8063004c0b28883111609c4003820b0806127c46a8137006200ec16488e5064e223c099804b0d9a21146e284d68097059403340318096004c10588830806235409b8165093e09c442f885710c6222c36488830e921f940b2888f05921d041e1805f07a615f428283e500623d643d884410afe16043c085828097004c105840311aa04cc09b816504761f94447892705921df40334013911a004c44180071116067c2978e3b0bb617640258b4d00c7018c3bc4013800e222c009806d80a62232009c88d1106222c1418007033e223c01d81650806004c12581691b7e01bc080880307723c3a009c8831116001c2018165033e14bc2f2888f13fa14540368087059a298408f884d0236098c0a187cd134214143cd879709161a7434f80131302094406e884b043e1362037c24b065e100c0b2820b073a04d426e817f061501b6080862e80cf0f0c07282b507c6299404681850819014e366877d105e2194218403d9116260441d8c23098e18da012cb0b00a500363938560800f100c0068173000e2224292888d040a223c1f1888b0076220c6c28731063e091444c803501e2127c486815a800f220c447888b001a05cc0038e23111a08140ee81f91b8a045c293890d17b62c0432d8ac31f0a30b458688d31c8e28dc56b8a771a1e2b2c56f8d6b153e28143f28c69007600f4441888f111600340b980071c46223410281dd03f2371408b8527121a00ec366882f0f4a15f43b0881f002a0324164812f004900f602e8c59190e00f400a8869063e09146c580f1172a090c7cf82cd0a6e306401a888b0e3e052a01ec17307c60324164813307b9009660085fe800f100c0068007111e00ec1f181731a86335c444896f040a3abc18f824503ba072c143818d0be20d2402a81070399001e20188831116003471185ed092600ec2928007111a20ec6e2890d130211b440f831f048a15946914007801a2c0432d8883111e222c0b98e231cc63e0c6168b0d0d8a14942f683e31326124c38f820517b631a45cf8e79140a00940068883111e222c0b98e230a4a0f8c24982050d9a07740c085f119da042c503888d1c76028c13c8d3f000e00f2012c88d18b220ec1538dc5121a2e2c4c08d7b08da26e460c805d17e20774643818d0be20cac01283c4807b08d43bc40358d921592012c34118ed0036201803b006a2224006888f0192019c44683e302be0424107888311160a0c60c8e3b034a281c5f88d4315ae27cc32d8ac31f0a28dc79988d3173e1c7c5ed8c69007a29dc6878acb15be2a9c7238e79140a2ad401282cd065e0ad44fe8c59190e24bc426806d0aa635ac7d8835f1f8a0cac20b8b7103b60aaa036c2cd0a5e222c050806d0ef615547ac4025801a223c0338bf111162f6c01a8ad70cb62b0c7c28a371e66234c01d83e31112032444688830506057c04e810903fe083c335803d14ee343c5658aa71c8e39e450287e50a5e179460c8e3b036e06e40d28a071a86310c5cf8c6907f607146118025111e24bc1fc803b049636fc5a18134804b039412e82b918b2060c012888f0192223c42680130c81009603780770572223c1ce8131020600940e84077990e01dc3c084a5086e3d643d88547095233544c084c709bd01de44185e511161c7c5ed8c470ef2017c244852301162e2c0d7406f8a5e1794445806f18461f94445878100da01dc3d8848f19a901de3f2888b0f0201b43bd84371eb2151c03b8981098e05ea050c0b900dd022e611888b18f22dc42a5898102f61bec26487a30a8d01be623849c807b048c01e811d125e0f72033c173111e0034107866b1106222c24985e3006a2224446883b1c76019c441888f001a083c335888d00de222c41d84930bc6165428488da80df0424064803b007a0ad40c44067814614242a188da801b05cc44180351112222c00a800d0b22164c53083b90a8638ec446400d801a220c01a8889111614e400a84930bc6223c1f1888d1dce371441d8e3b0146142446d81a702161464623877901720c74034400d911a347c4458035111238ec00a883b0a72220c2f1888f07c6019c00686cd10ca18043be82410c5e1f843ed82050cc60b6c3bc8c47061e177438485f302b210ba006c035002a100c447806f066a08140c5808d057600340c3897c80df100c44780e502c1019e68f8035002a222c4448e3b1006223c1f185950b22164c3598a61109a116431785cd09b6042c0d38189066e0ad406e818700dd014644587e51076028201ac88f1106054401d8245063e06f40848521080600d4446888b092617941f187e5014620ec284815f044e37140d3898111b611b42a18565042d00d6201888b02a2) (ReplayFast.packedGroup 6 0x220c201888f063e09146de837d0716223401d8245161605f40c78da505763d0200ac03b111e004c2018031000e003c441888b080600ec0098889002a0c7c1228dbd0aca223444185e31116124c41d84af004215f420e80ec8043222c41d83e8802b003c003850d1105003e20180131112001c445888f0076220c446800f002a1b340298863105e214c6118165103e0c7c1228dbd11ca0c1c49883b105720aec1648f410a4a22b47ac89a10a0a15f448681f90bd6127c0cc8193041208340e08495050e045402d844f0ac1005632d8ac31f0a2234201888b0e3e2fc401d80131112285c5d08bdb111e220c18f8245007a306400a803d0076004c4448245080605c200aca771cc614944e387e515961bb4010875b089a378400a888d0fca1494441844d1bc2222c3ad800f000e2164430819f1dce179428b804d011e392c02588471af220dc39386bf0c0d0056580801502ca369440f8e6d161a2a2415d826704de2ab479d8287140a3e5c02a8ab5056a00945de835f190e0e6c0e18382804b2a244e38a77158627cc441802509d228fa012c88d0486220a010c65b15863e1473186ed159629dc60c803b0026222412288d311161c7c50b8ba117b6223c5c58a97155a28140108b8b0cb62b0c7c28e630dda2b2c4e38c190076004c4448245063e223c757888d11161c7c50b8ba117b6220c7738de302ca369440f8dbd0aca055415c82bb012a0f4c02b8025190e0cbc1cd81c302d20f141c183df168609b4017816280432c0400a8165161a2a240aa8f3b0042321c197839b038605a41c1803908be235202bc1651112091418f821300b2082c61d82870392099416f8a25056a187a026c03b0026222420182bd048a369201ec03b0026223c007888d0806001c441886b10ae217c494873902ca1494018804d00ba321c445871f17e2003c4358b0113e6196c5618f850076223c0098403002a1e2c3768b0d17422f6c544803114ee3cec56589c71c3e3cdc7d88b531112285c7368aad140a2ad4292885f10ae1b244418749111a2dd45f28bf91cd20fcc01e8a311c16015c41b8a0b1ca213ac1fd82cd0b31015e4e38a77111a2b0c4f98883184624c44568f590a0a33d451f404d8fca222c364874909f62e7422686071bc21b0c02589810a3601aa018c165111209140fa837111922c2c09281fd041a037431583c305fe0f3414784c503be22d41c8822d04563d0403989eb06ba054c1d5402197e22ad407c89c71ce900560b28030801f22344458883001e17bc29281650806004c444800700760c7c1228dbd002a1b343be882f184624c44568f59134214142be890d03f217ac0df80210bd6222c30685a30a3e20bc3be85ef0fca14942c58449089e045421784bd009900866d281c3076209240c9844f0c350056445803b00262224122831f1106100c6de800f0a4a0594446888f002a369440f81550aca0ae4010832f0736070c1c1806104da24346e2802f0afa058c1e9867b0789008600988890076091420180151b4a0aec18f8565103e222c4418dbd111e003c292888d00422e2c30c84ed04ce15d4143805b00aa0ad406e887707f61f94292844d1bc2222c611899d03e22e9c24484bd1af20bba010cc87002a306432d8ac31f0a003c73186ed1596271c53b816511a6100c445871f17e200ec0098889142e2e845ed888f152e2ab45028ab500be222c01d80131112091418f8883080636f400a8565190e019c1e9881f060e369415d82b91832223c757865b15863e140078e630dda2b2c44687e5138e059438f8a171742001c5ed8ee71d56378c4c08115092a009410983a500b234bc1058287018208bc0e08265140e1c3c0ca8057004214c2033c88b0e3e2fc45ed8013174200ec4448a170cb62b0c7c2800f1cc61bb44698a97155a281455a8c19159622343f289c70a4a29dc4418165080602540908b0115122c3479d8f9701f1017e5808031161a2a2407c8f3b1ce901362298c90804b2fc432d8ac311a62a5c5568a0514ee31a45448f3b04d235ec0d840159116003c4418007111a17bc01d80131112091418f84031b7a0094447816500ba00ec0098889048a0c7c446888b1106003c2f78525111e013427d8653173a181c76c84ed002a02143c084b101c606ea026cc87111a220c0b2800f002600ec4478889063e0914445871f17e22f6c5d08a1713e6398c32d8ac31f0a001c2f784031b7a00945808e6d155a281455a80311596271c53b8a891e763e5c3768b0d1f622d4c50586c916ea2f945fc8e6907e600f45188e0b1c9e13a4102849f1b8a15f42f78525106e0fec16685990342092201ecc5906d100c64448245063e084c02c8b6f05920a1c1e183cd05bd009644586c90fca14940cf85f7096e3b9c33685e51d5602542cd804b106e346c33783590a9e02f2007c88b08062234003800f00a61672007c03b03ea004c4448245063e223c201811f03d20594003800f0076223c2018013111209140f1888b063e220c6de81f5161605944468007004a1f94292888b0d92067c2fb84b70cda17942cd8d1b1b3a19dc3e684411922114c2ac85510a0a1e642be402591920dc40fe820d028e04fc09280dd078618ac1e682ff098a077c14783ab116a0d1419f822d0bf9003e6d28025103e055415c82bb066e04947a0853903da07842fb81c9001e077c106810b098a)))) (q (q (q (ReplayFast.packedGroup 6 0x1eac1c68b4d0c6635e4222867f009500ce0048017110e012a004c885002a002444680691d6100a600b85fb002a223c446818f0471005600b888f002a00cc3f582310ca600a400a80330ca61fac11880170bf6222c21a8835123a1aea014c1730bf6222c01e8981071a35e443b84fd05e207141008029123a19c42a281f903b2009c3134033910e0c2400a824f002e013c4468509111e01441f18173002e221c50b801517e200cc53b89131e8e14944e38a890cbe19a4333873b0e6a017402980510875014e4458bdb00e61c7c41d89f500ae1784037854308fa10643c0837e80a3005c4438309002a093c447888d0efa20c46748225182a013c1f181730efa1f9400b824f0a4a197c4318d410219005602880150fd608c444783e302e6005c44685090876222c01e861905e209ec029838d0f5603945a682a10872175a028c0150fd6002429283610fd6005c44686bb028a18542fd82a106710056443801700960054445888d0fca223c1f181730a12014438f8bdb002e221c50b830900122fc40198a7712263d1c29289c7151201cc4fa80710a121f9444585251006017c031407180ae17844358f6307de02a412e405797422e2c443804909ee3cec7db8f8b1d1a3164634888f15ae2c047d68faf16a60fd45b98def17f239a42c38b030026397c14081d504aa31dc63c8b6917620d9c17b80e11462015c70540518012005c4438525111a0db4431804b9e9e221200ac017111e0f8c0b980090a4a17ec44680371d7e218c11c4009802e223c004888f02e60f8c197805d00a21a9412e83d300a500260b983e3065e17ec44581c5018a00243f58231071a00a434c82bb057230c40ec825a8013223c19783e302e6095c096839b002a1494443804b03e618c412e82bb057230c444681d90d5e01c43f2850916863d8c00487b5056e09f464a407183ce07ea028c01704ae0144045405d911e0cbc1f18173002e1494443830900961a94075825d05760ae4618888d03b21f9428480731ec602a2025c88f0096095c045404b911620d4443832f07c605cc12b8525111a012c3f285090efa0a4c74c84ab1dc60894043838b03b204ec09e8c3101ba01c2028c88b106a014a025c8870612149444687e50a123a6411288af11ce0dbc0ec8f62800b00141848d9505ea0af41938512802f005c6ec8884802f014401985251112200c0258f5b111e01744c08239002e093c32f86630cba055c0b582f503ae0af419383430a2601ac42488410186212c31b8693092216cc2b7888d0a1220ec08a80790b59005e4468889111e005c025805100ba08e4019880300c214947ad89810fca20ec04c82bd04ea22140f58165013a126410184911cde035408a85310996035a04ec84b0c2e308c29d8177022616ac31240999112200c00b888f00a20184046c17301c9018e364883b01421f3202ec051111e08e444540518096005c4448033108a14944018f5b011a222c3668981068639bc1938a070b6a16dc07f404b911a2224031816b057a19245c588870cbe30640ab803314ee244c7a38a8909ee012c4e38a0b1cb23edc7238e7917e2223c00b809d0132222c38f8bdb1d1a05cc44282050d5a2e8c1f18ad7173e14943f2850900a210dc7b189f5047e017461083f318b231a45cf852500760b3405483c480c700cc53b89131e8e2a2427b804b138e282c72c8fb71c8e39e45f88889111e005c04e809911161c7c5ed8e8d02e600f444282050d5a2e8c56b8c69100601840e2888d11161c7c5ed80331112200c29289c714ee2a243f285090f9a10dc0508c1900a227d411f8fb916a630841f9806280a3149431284d300a1028644589810e6e260c33e849107a902764428017111222344978eb08133200c17c816700c1017e785805f086d02360b38ccf1119005e09e813b111e005c1c08889011a222409d813d0702037c53e408d910e023427a8a7c811b222432480b51006222c21a88350d9a086c0a483270695005e0b9801681170c14148888480e7222c364883b0a1217b4039408586c6238a038c0710109021e66a8437112a368431140859912188a03bc495099a044a039c88b0e922d042be40698bee162443587e500d20b02037c88d0fca20ec2848a47190a178443586691a36150c04c8467160e281c46d81a880d321ac25d84b9099d019e3b585c680a71fac11880531115018e445888d18b2333441d85871606004c72f828103aa31e45b883c70f2a26041354061859a3334446405f84121ab202ecbdb1f5e2dcc5ed888b16a63d7419684a280b3221c3f186531076221c3a3861901b100ee5b982c316a600ea02bc5bf1d62282202ac44b0a15014e3a384f8809b20ec3a386190515012e7c48cb0804b3164012402198420fcc010403d9076223201dcc210b0e2c0c0098e5f0502075412a8de306222da2003c007110900c65a6803080733eac0a0403188c2018a017cd7b13722d4c1fa8afd0026397c14081d50b0e30847348c1917f221ac6f78b01076d00962c381d480430794581801312760a0433040158746081c1f34013990e0a22007ce471cf1001e00382dd0076001c2018303111a2224201800f000e00ec3be88030f4a17a41278ccc801f100c21d8007911a222c201801311120c7c01d8245006a220c6de800f000e17b42928050800f222c00380131112003c00a806d0076) (ReplayFast.packedGroup 6 0x29dc48989c71e221bb420d888b0e3e2f6c0f58ad7066228dc594814f007a38f400e8df5001e38047178e8d1f7211bc5a98c2105a2004c06d828103aa31a42c340379006198c01b85db0f9900de33184590772044c45c402f8bb6085200dc40303d60ff4006801705720aec02e8c3b1862100c7a7888910060c2465085270566222c15e81eb087e0eb400d800903d6059415c82bb0566222c02e800d002e10fc1d683cf07a6073c61d84031e9e222440183091942149c15e8327064222343f2802f0a4e07ac4d080e9030601641f580b7033e33b2017c19b005e222c7738eab1846352c14e84cb0372125c26f402f87d60f5c0898023016e0d8c6f08353012e08bc7ad85c880370bd4446824f18021f3401185d30bb2176c2e581a31aa2088c2708dc51096140c44c814e802f0ae415d805d1862100c7a7888910060c2465085270566222c004816503d60ec40c98bf5134203a406e8c0107d6213401382f51a9a02cc0a780bb113203ec24f8aab1346153440c8c4509e223fa006c05d05720aec2938c3b18620acc44582bd02ca100c017889700c62234006882f108a00dc7a7888910063d6c02182d6801b100c00482b90576017461d8165005e018c287801b00f622347008ca118621f9444b84950612149c159888b057a2e8c02882b3111600bc44b805d05720aec6508527187630c4401800902ca018c7ad8981080607b44468ac3001a0acc445802f112e017415c82bb0a4e30ec401816500c63d6c4c08309057a100c127865f1b7e0bd419383211aa2225c0b281eb068601ac5ae8531045e1a4c1e781850ac215742b8840f002e18ea006c8030fca0acc15e8495022a017c7a78b9f183210fc24a811510061f340498c69003601ec7008d51038e225c54488cf14ee244c4e38f110dda222c38f8bf117b60f4c1d68c250a7631646a18b8b0c2e012442584991cde2124420806907e2177c0064069955a3a342378afd0026036c14081d50b0e30845a989b91af638f401e8faa80a3222418f8245103e285c03780251302045402f8733074e01ac117810f022209fc1d6801908b603cc06e40378efa218c2c5836c804b21ac6348ba111122b0c54488cf14ee244c4e38f110dda0acc445871f17e22f6c15e8ee700d227d45c580511e763a347d581411af626e45a98a0b054a2dcc6f7803707e62bf400980db004a0a02037c40303d60ff2034c7e500aa0b1c3cc8f0080c70f8c6a1402f83d6100c1fe82b9057601746188063048a222412682e7049e3dac02e81cf05720aec61d8c311112200c5cf800900f6310c24a8ac31512233c6508a771226271c78886ed0836149c159888b0e3e2fc45ed82bd02ca100c03285f716763d6c4c08a0b1cb200e47d5800f1d1a01a4737853118d20f4c0c2888d18b214ec6128aeb0f9a33343ca8b8b18f200ba034ca070932032c063406585760ae41f1843f030a3ad2031c00900f6310c1848ac305720aec02e8c3b1512233c6508a771226271c78886ed0836149c61882b311161c7c5f88bdb057a0594201820501f6018c175831f06420c6c60c8889173e200c03483d307620f3c1d68185111a316457587e5007a3eac0a0800f1d1a11bc037880300f61254445871f17e22f6c0f585f716763d6c4c0853b184a31a41128b8b1af626e45a98c210b0e128400980db050207544708e0100ca005a037cad71d6a33b40d58df5004e02dc0858e2f116e33c424f80bf1d5602542698b8b1302151c29d879b18d200ea034c2b90576017461d8c3108060594184807b040a03ec031831f1112200c4468f19087d018e29382bb05720bd44358069092a17dc29382b3057a018c555406980de0f8c0c2888d1d6a3cd400c806880df10fc44687a51e323abc1d38d0280d3183c444406790062cec7ad847e80c7222c17a806310062cec7ad805f00ce190c4c14063911622247578d0312de0e9c143845100b615842b6898100be0454446405f8e6e1cd43e8405d8806376202cc30903d602b47b180b280af011c266845480a71264737853107a622342d3835080a3221c5c58a1700922ab2027c887087a022201ccac31ef23e147c786ed151229dc4e38e59007101361828b6c8097222c182816c808b084419240438936181201eca7715123cea01bce691c5900ce23a8413066e0392014c01303aa0a0406d401783fa0862004c0090805005644589811096309444c897f09a1002600481ef002a0ae415d860b11090056447888d002e00a45958309110e0054150888b10761a640b980370d9a1b2c49581c50066010c178884d01cd00de00a888b111a20ec00b802916560c244438037011a0b341788b5f0a02067201bc309110e223430c87e30efa0d5c261819c8053005400481ef006e10cc0144037802e221c1238884802b223c00b85fb002a0c14435888d07c605cc01b8f3119ce2212014c88b111a05140144033911a1f8c30c883b011a0b3417882b501b214041ba4029911a0a9c41d86c9009a0b1c4478495011a01141668058802f002400b82b9057632840f78028802f222400a800903de221425a8535024a04a40198597110e005c446403390d603d44464029896a221200bc1d3025614e440186e7015e193200ac0090b3a2212004c173001234943568284801300a444580330fd608c40048015002e223423185090542186441d8e290672)) (q (ReplayFast.packedGroup 6 0xd8c5b640139116385c621871d16ca2ccc1e98eca801f0064143400b8566222c00682b905760174650800508063ac4444831f1862221c3f5852710ca179c44681450c321df44178b5f1e323cc429e880101ee113a001c2b31116100c0018eb100d9000e44682b31116001444386190006100c00482b90576017461d850f001a2e845618a89119e328453b8913138e3c44376841b17122a5c61887eb0a4e1c7c5f88bdb03d6223c634800b18b2003c444831f17422b0c54488cf14ee244c4e38f110dda106c5c48a97110e1fac2108427112e2dc41aa8de1053a016c02384551e76385c1548fab02823a346bd89b916a60fd457e801301b60a040ea8587184230641768653020a0ac2007cc1b155a3a34007805508961e8463c801d1af626e45a983f515fa004c06d828103aa161c610801b1831003e1598bdb17e2222c38f8ba115862a244678a771226271c78886ed08362e2454b8c1b155a3a3444387eb057a0f1c4c0800f183211bc57e801301b60a040ea858718422d4c4dc8d7b003b282c01c401b8ca618a2007c8870ca6006a005cc690566222c00288870006100c15c82bb00ba30ec287800d11122e846508b891862149c5f882bd03d6005c60c8009151200746bd888b0c321fac0f58c590016306c0078b1e803b2b0c53b8913138e3c4400e8f3b1f55007656188cf14ee244c4e38f110dda050200bc8870c321fac1728653002b0abc5bf8628801f1fac7df8fbd1c2e306c14e807b019a11443df80b0801700245618a89119e29dc48989c71e221bb420d8a970fd6222c38f8bdb155a3a3423789b916a6002c61089a10b0e015458183c70051002e5ed888b0e3e00245618a89119e29dc48989c71e221bb420d8a97155a3a345a983f51842161c581801301b60a040ea8a9b1c91000e201805d001a222418f8005110e149c159888b057a07ac211841f084a000c12786570ca2086c446861901fa00c41fe40038566222c38e889508460034444831f1742002456182b90576017461d8a89119e328453b8913138e3c44376841b000a2e2454b8c31110e1fac38f8bf117b60af40b281eb0806223c6348003074e005c5ae8845111a31647518f3b1f5605047ab8d7b1d1a006c60c846f0016125405880cf1c022bf400980db050207542c38c2116a626e453782a31cee2c045fa81cf064a170a005c88b184a04541e9821b000214c2001c4990566222c38e8425083e143c44387eb0a4e0af43e9809f0fa2018400e8047088a003c3888bf70016000c053862d051a0a6c3c880a50ac215742b5856f0a221de41c984850b4e005408a401d911e07b424c82b311161c742128889110e1fac15e8329003a223c18f88870566222c15d82bd07a60f3c1d686a3184a086c24a84d116a20344069802301d2077c471819b046600b200ec5310e222fdc39c807f0006029c14b877500160a7a00dc88b110e186417287470c5201dc5994017911e0acc4458889063e0af45fb822f002e00ac01183e3069d005e44482bb01ba2d4400c827e802b1d4c277400f911614c41e9888d0c32189a006c2b9057601746188005110e1fac2938c3b0566222c15e816503d6100c401835b07521924166800d0a1e11444c0800f00a6126422c84451cde0b3c2b08531109221042b581750d45003e445835b1302221c32487eb01221aac31086130652094402386270f262232006c88f000a221c15c82bb00ba30c465089a508063ac42e585db0bb2149c3f5880307520b344ec86490566222c1ad82bd02ca07ac21f806307a6223430c800d1b8a013c1118014801b200c4d2802f06a100160048ac305720aec02e8c3b1512233c6508a771226271c78886ed0a4e30c4159888b0e3e2fc45ed81650806003416683bb076a223c634888d18b21f94007880306d614dc4938b8b18323d3c0248b9f002e0c24201805d0576003400082cd057230c444687e51876003c29b82f5064e200c0308527124e0acc44582bd0a1e11447ad800513020d0c425806b0d26157428885b1040a298407d85db0445005e56b8993146e3ac45948aad0ba638f47468d5108de00ec690400f801a223c4468309001207ac02e802b01ba009c6a68019057600041d782cd057230c415e82b302ca100c444831f103e0a1c1f0896f074e2fd4031827f092a08bc007800902ca00341d781eb11120c2402e802b01ba009c6a682bb00020064447831f050e25bc5fa8495112e22347578e01142e100c40f83bb057232842938c3b18620acc4458ba313020094037400f80d61ccc08a400d911e07ac20183fd111a006c00782b905760174618886b05da0bac0068527001205940f587e501ea222400e800f05720aec02e8c3110d603d44448ca10fca073c00682b311160af420183d3079e0eb419280170e923b9c10e401d83262684074805901ba033400c860e8037003c15c82bb00ba30c443581cf001a3284159888b057a00240b281eb0806225c5fa888d07a60f3c1d680f511120c9400b87491dce15f200bc1eb07d60f5c0118084801f0034184800905720aec02e852718620acc445816503d6100c7a78889001e2fd4031888d0a0e01bc01b8031033e298c1f5400f880607ac1fe801b001a005c15c82bb00ba30ec61884031942149c5f882b3111a3d3c4448309111607ac71d8037006231647a78c19061200245618a89119e) (ReplayFast.packedGroup 4 0x227a002c00104be057435e400384960004201830905f60c6c19083270c62091c446816503d6000c002840302ca0004260888f065e087c3188675048e2224287852500160004201888d0c62091c3d4400b8472019c445400582ba1af419d86390cea0014004815d0d7a0cec0b28639077e18c433a8535111207dc0f5838506f2351c0cb888f02ca0cc40318ced0156281c3e1807d1126010414e874912610016447833100c603ac055814f0f86125452d88fb00821d2411040038a7e148409c4001800600640058205001a2224002805d03d6100c4468001001207ac15e82b311160ae415d805d186200142018eb1111a003c4438653002e21ac44781b307f5003e4438619001a222418f81650436004c006888908062d2418682b317b62fc4445871f00122b0c15c82bb00ba30ec54488cf194229dc48989c71e221bb420d800517122a5c0018a3715ae2ca471e8f571d1a3064443831f0436223430c800b17423ac461887eb0a4e0af444783e3008a006c43085cb10b237140478b33146a12541e9847107820a64007401b91161c7c54488cf14ee244c4e38f110dda2ca471e8d7b17b626e45a98c69004211ac5fc8def16e6348200cc00902ca335c1d681b480030acc44582bb049e0b8c000801f16a23a8c15b888f07c6011421f8065079e))) (q (q (ReplayFast.packedGroup 3 0x240b2840308e614ac31a40058806223c0008887000a36540018525048e22240b5888d10061f3403788650065001600184030a4a00044438247111205ac44688030f9a07ac43583fc800700040b284030006002c075888e800700140018887111a1fcc000800903d6100c445804b07a20c142dd808104c213d411282d31112064411b897f0099002e00188870002100c13b86cd111a20bc0018887088e186400287f3000205940f584031d46003418a8301060a0c340a68e7108f209d40f88d0b01062d9444b850514f60e3c02b80b118e6223c42780d112fe0f64342800a801b221c30c87f3002a0bca005c6bd0452) (ReplayFast.packedGroup 2 0x2234000888f0d0e0f0c1e98b5f001d000e002888d000605942018525000209dc447800d0016003e16680e48017100c000888d000a000c0b2852504ee223c00683c307a6002c30c87e31ef63b644448247063e0b14735803504b2094c15a82be801b18643f1882f0d9a1df40a28e711ef6129a005c88d0fc6)) (q (ReplayFast.packedGroup 1 0xc140408261044a0b4c4d0809b046e00fc0a7897f110e03bc3f282770902266c75d84d50272149c2a44003800a0004001807502f1001600281650806) (ReplayFast.packedGroup 0 0x1910a001c201800903d60594000888d0006222c02583d108e6))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 8, ReplayFast.get4 done.1 0] = [0x840008000000000a00040000000000400100840000008a0000004000000, 0x840008000000000a00040000000000800100840000008a0000004000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x840008000000000a00040000000000400100840000008a0000004000000, 0x840008000000000a00040000000000800100840000008a0000004000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 8
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008000000000a00040000000000400100840000008a0000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x840008000000000a00040000000000400100840000008a0000004000000 (by simp)
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 114, 158, 173, 175, 215, 230, 235] 0x840008000000000a00040000000000400100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
    exact (j7.mp hpred)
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
    exact (j13.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840008000000000a00040000000000800100840000008a0000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x840008000000000a00040000000000800100840000008a0000004000000 (by simp)
  refine peel_all [26, 53, 55, 59, 86, 91, 100, 115, 158, 173, 175, 215, 230, 235] 0x840008000000000a00040000000000800100840000008a0000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
