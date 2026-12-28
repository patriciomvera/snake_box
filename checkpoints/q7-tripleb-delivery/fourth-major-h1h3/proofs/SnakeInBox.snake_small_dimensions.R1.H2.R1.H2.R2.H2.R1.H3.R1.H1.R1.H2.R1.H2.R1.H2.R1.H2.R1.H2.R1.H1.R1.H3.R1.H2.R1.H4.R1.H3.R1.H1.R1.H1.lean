import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19e2bc4788b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2ec568ab)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc5382f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d88b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca15424845) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1822c457891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4781f) (leaf 0x141852))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x124898)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1d239c728e3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x122894)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e234466891)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2c45682d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3a472865)) (.fork (leaf 0x1722644b889) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2744888d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4e891) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xdd5b3364)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16224446889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1de39c678c7)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3746a855)) (.fork (leaf 0x106a0b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x121812)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c234467851)) (.fork (leaf 0xf61dc39853) (leaf 0x12c828))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x1762bc558a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x125643484))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xdb5af24a)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc53827) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c63897)) (.fork (leaf 0x12622c41803) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda19426845)) (.fork (leaf 0x1622bc568a9) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123896)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xc4d82302)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6589b)) (.fork (leaf 0x11718d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x114a27)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xe05b924c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x19a32c4684d)) (.fork (leaf 0xfa1b43584d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10b13d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3646a855)) (.fork (leaf 0xee1cc33837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc4782f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b627c4d893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xca58d240)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61dc3a873) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x15e2b45588b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a844))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x11e23445883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c457831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xd95ab248)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1181dd)) (.fork (leaf 0x16a2644a893) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c69897)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xd1d9c336)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x11620c05803)) (.fork (leaf 0x1da2f45682d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644a889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xc357f23c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b23544c859)) (.fork (leaf 0x15a2744680d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1be36c678cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xda19416825)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422744d895) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xce595242)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x7506a)) (.fork (leaf 0x1da2b45582d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbf57723a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x102169) (leaf 0xdc5b1360)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x10415f) (leaf 0xb6565234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee35c69897)) (.fork (leaf 0x18624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xd5da4246)) (leaf 0x1ca31461845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1ea1d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xc6d8623e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e27c4888f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12781e)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19a32c6288d)) (.fork (leaf 0xda1ac3282d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c629451883) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x19e2bc4780f) (leaf 0x114621440))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1722dc5a8b3)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ba3646a855)) (.fork (leaf 0xfe1dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x420740c815)) (.fork (leaf 0x1de2fc588af) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1d239c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x120890)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c428831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb956b236)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c457891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f23a472869)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xd85a9248)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233c6588f)) (.fork (leaf 0xde1ac3382f) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1121dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb155b2b4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f43a86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1622b41882d)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2544681d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd159b244)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15a2944682d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239462865)) (.fork (leaf 0x1422644a889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44888d) (leaf 0x134838))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722d4598a5) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f89d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x12689c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3446684d)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1a233c668cb)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021e43a839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xcd593242)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e234467851)) (.fork (leaf 0xee1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x72064)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619431823) (leaf 0x11d80a)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xdbdb035e)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 8 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xb5563234)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ee35c698c7)) (.fork (leaf 0x18622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc56891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xd4da2246)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0x1ea1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11f88e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1da394568a5)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4778b1)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xe0dba24c)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a224447889) (leaf 0x115623444))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1ea3946a8c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc39837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac5388f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xcb58f240)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a233c64851)) (.fork (leaf 0xf61d439853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x107145) (leaf 0x5a034)) (.fork (leaf 0x1762b45588b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12581a)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c6584f)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb355f2bc)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021fc3785f) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ba2744681d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd2d9e33a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439865) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da39452865)) (.fork (leaf 0x1b22844c889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14227c4c821) (leaf 0x145683504))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xdfdb824c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a625449883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1ec3986b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744d81d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xcf597242)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x107147) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45688d) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x13225c4a889) (leaf 0x128649276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc05792f0)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2744688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x107151) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762d459893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10f1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0xdcdb2362)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1d22a452889) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be35c6785f)) (.fork (leaf 0x10e195) (leaf 0x1398c2))) (.fork (.fork (leaf 0x10915f) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13224444809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4d897) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1aa34c62855)) (.fork (leaf 0x108175) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x15e27c4788b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1ee39c5b8a7)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4748b1)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x17e2ec578ab)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba3646a895)) (.fork (leaf 0xf21dc39837) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xba1442684b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2c45788f) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x120810)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434831) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023846e8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xb8d6a236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c457831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc548a7) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1a625c49883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x104a07) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd0d9a244)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233448851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2b45288d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644b889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x11e80c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2744888d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x12681c)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b42682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1ee39c6b8c7)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a869) (leaf 0x130830))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x121892)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e234467891)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x6a054)) (.fork (leaf 0x1762bc5588b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xbdd742e6)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x142854))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xdbdb024a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0x12a824))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xb4d62234)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b897)) (.fork (leaf 0x14622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4578ad) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd45a1246)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11f80e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63746d89b)) (.fork (leaf 0x15e2444788b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x17a2d4568a5)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x146685286))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ba354668c5)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b23544a855)) (.fork (leaf 0x1ee1dc39867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2c45782f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce38c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1d439853) (leaf 0xf15db256))) (.fork (.fork (leaf 0x103145) (leaf 0x5602c)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xbbd702de)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13e25c4781f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xd9dac248)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2744a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x140850))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd259d338)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x12620c09803)) (.fork (leaf 0x1da2b44682d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1da39462865)) (.fork (leaf 0x1722844c889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f637c6e8db)) (.fork (leaf 0x19a2744680d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2d459895) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x145683286))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19a3144684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x12e25449883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x15a29416825)) (.fork (leaf 0x15e29c4782f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13a26c4a81d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0xced96242)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x101147) (leaf 0x79072)) (.fork (leaf 0x1622b45288d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca38c62865)) (.fork (leaf 0x10d197) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbfd782ee)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762d4598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x107169) (leaf 0xdcdb224a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x139842))) (.fork (.fork (leaf 0x10815f) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18628c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b635c69853)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc558a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1de39c578a7)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e891) (leaf 0x148689288))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12789e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3346584d)) (.fork (leaf 0x1da1b435865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xba1540e815)) (.fork (leaf 0x17e2c45782f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c71867)) (.fork (leaf 0x17627c4d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x4e01c)) (.fork (leaf 0x1762bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x202384688a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb9d6c236)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc48831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4781f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xd8daa248)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a233c6584f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1141dd)) (.fork (leaf 0x13a2644a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb1d5c2b6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021f42e83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xd1d9c244)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1101d1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45282d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x13c848))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc2d7e23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14227c4e821) (leaf 0x143856))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xdedb624c)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1ba36c668cb)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e434839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x73066)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11d88a)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2444688b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdc5b124a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10416f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6789f)) (.fork (leaf 0x16a2744a815) (leaf 0x11f637270))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x14624c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xd55a3246)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd219422825) (leaf 0xc658523e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x15e27c4888f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ea3945a8a5)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023c4768d1)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xe0dba372)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da374688cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x128820))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c23746d89d)) (.fork (leaf 0x14224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1be35c678c7)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ba35462855)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5b036)) (.fork (leaf 0x1762b45582b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x125643274))) (.fork (.fork (leaf 0xce19431823) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0x133836))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x17e27c4781f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12589a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x11a804)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be3646b897)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x123816)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d439855) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xc4581300)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x11318d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xdfdb836e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ba3546689d)) (.fork (leaf 0x13625c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1be36c6b8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1f61ec3986b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xee19c1b827)) (.fork (leaf 0x17e2bc4782f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744a88d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c234466891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x109147) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b44682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644b889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d284))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xdd5b324a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x111195) (leaf 0x12163b272))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x15224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c54869)) (.fork (leaf 0x14227c4b81f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x124818)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ea35469855)) (.fork (leaf 0x10c175) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c4578a7) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x19e27c4788b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023c4688b1)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x350a265c44d1a8113262268d3e8813102462e44c78812316a262c40918b1130e2048c568983102462a44118822313a25fc411189912f62088c4a8977104462444b98822311a20bc417186112de20b8c2e896b105c61644b3882e30aa258c417185112be0058c20895b112c5e444ab88962f1a253c44b178912962258bc28943066c5d3444388862e5a24fc443172911162228b88889f11145c3443196f2113c2188b6a892f113c5b34249947e0922094ca3f0251020651f8080848f091c3e18a54892b23fc58c8902892709cc1fd447f925e23f223ec6af15ba1ab2217c423085e295c31286ac88f717bc2f88a6688ef1ef44d687f288eb0e8c29688730a49113669d80011a79111e39187250e4e1ca41ce885f10c2299a220c07900e900b6148802d053110fe5cf8ba1087714dc5264417984a0f446134411988631140a2c6310c66293c0a28a56881331441ec8c52880f161452840d79822303c5f18a9517c9034e5fc80d317f5002e0058c0b17f22fec0ce800b087a112c60580d717722f245ed800b0896066c60580d7181a2fc45f98be317ca2f5c5e38475176d06765e68a93179d035e5fd8bf9175e2a345d8400b88ee035c2258bcb087a2ef42238bad08862e740ce84090822105c21d840700163bbc7768b2c8017002c59d4407880e2d2221dc43f16a5105e21d8b608823105c5b8440988122e020cec441171d035e225843d0336110c2228bdf17c22f345e78bc917722eec5d78bb117522e5c5c480d7086210445b48b6b16ca2d640ce8b5681af2de45b98b7501ae113223bc44b087a066c5fa8bf717c62f9422a8bdb17922eec23acba7173e2a245d0445597ca2f8c5e68a91179d113e2278b55073e2d5a227c41116b111362e18a4888972efc1eb8bc0887b066c2238baa8337112c226843d086210445bd8b7d16ea2da45b58b6516b2066c5ab444d888a2e2a225c4431731111e223844508822e32223c443173511165c180031709110e5c883a317251106204843d16fd102620b840916dd105e21d841716bd10ee21f843b16a110fe21f84411dda3bac595444180162ce221fc407168d10f6204843116d9102620b840916b9105e21d8417169d10ee21d843d1dd63ba4594443d80162cda21dc407168910c6204841116b5102620b84091699105e20b84311dd23b9c593443180162cd220bc407168510462048b4b0822105c7728ee31645105e0058b308823101c59f4409881210447738ee5164910460058b3288132d04203ca431679002e51f8b2e80130024568800a87ff0024567800a87c30024566800a87bf0024565800a87b70024560800a800f0024556800a800b001453b800687b3001453a800687af0014539800680070014538800680030004537800287a300045368002874700045358002873f00045348002873b29145208a628737290c51f8a60873329045228a5e872b28fc5218a5c8707002c51e800886f728e40054379946a002a1bac9ff00150d1e4fd800a868b27e4005434393ee002a1a0c94700150cfe4a2800a867b250400543318fe2001a183c7ef000d0bee3f6800685f31fa400342e98fce001a173c7e5000d0b8e3f1800685ab1f8400342d18f52000a166c7a700050b1e3d28002850f1e8c001426f8f2e002a136c643000d09ae320800684d318fc00342678c7a001a132c63b000d098e31c800684c318dc003425f8c6a001a12ec6090005096e303800284b3181400142578ade001a127c56d000d08d62b58006845f15a4003422d8ace001a115c565000d08a62b18006844f158400342258abe001a111c55d000d08862918002843b1484001421b8a3e000a10cc51b0005085e28c80068427145c003420b8a2a001a104c513000d081e287800683df143400341db8a16001a0ecc509000d06ee28380068373134c00141b789a2000a0dac4cf000506862668002833b132c001419b8992000a0ccc007098e00120c9c007098a00120c2c007098600120c1c007098200120c0c007097e00120bec007097a00120bdc003097600020bbc003097200020bac003096e00020b8c003096600020b7c003096200020b5c4ad001105a6255800882cf129c0044155892a00220a9c493001105462228008829f10fc004414d887a00220a5c345001105261a18008828f0d04004413784de0012098c26d000904b61358004825709a4002412784ce0012090c2650009045e1318004822b09840024113845e0002088c22d0001043e1148000821b089c0004105844a0002081c21d001103fe10d800881ab086400440bd82aa001205ac153000902ce0a880048143053c002409f829a001204ec14b0009026e0a480048133051c0024097822e000204ac1150001024e0898000812304440004083821e000203dc10d000101ce04e800480e3026c002406f81320012036c097000901ae04a800480d30244002406780e60002032c07100010186037800080bf01b4000405d80d6000202dc06900010146033800080630194000402f80c20012016c05d000900ae02d8004805300bc000402780560002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x10fe21f8ba28d971b2c5d9479d808200bc149479b949a14cc52687270df11e666d582c51b591e5e672872b19cd1e5652c8405084e0d241fc478d9bee23446fc47798522049c14947778d8e071c1ce8775800a0e6a3b9cd210942347a3b5ccf319ea33946738cd9155633423b4cdab108e36b238ac715149d1d5e52380c3151e03023a8c7890eb11d3e2c787588e93200c47e442793d6109c52b473f82860ec2397c29914f60a52396c24306111c7e21283f187f22ae41f84713919a232453345bd90de14462888a5a8a7314d429c8599948e032c53d80c6895f29541218471070912ae216815b07f912863c68a5088ab154c2e8444b8c5e1a9221ec31b11a2294a20bca5506a2100c1c243ad875a295a0cdc39f09a9009e52c83f907ea009c0cd4411949a1bf457b86f88813184c37a419b812e044c1ca40d390e621c41cc40ab92022c7447e400b8e261c7c20484110886310420b84ab0942002c0cd843d089630846078c23179a11540698bcf179a30446078b9f174202ac2cc8a4681a72e9c5dd80d3179e2f346088c0f175e2ec406685bd1491034e5e48bb7178e2f745f880d3180d12862508bd7095e035c5f644ab895e035c2558bf11812002c611471f82c231aa389cc7d18dd12de0b08c68888712dc38984a71812110c2558bf28e27307c2538c0317f22fec60e8c11152e303a253c44317de2fb422a844588622f4a221c43109422f62218c4a70e261c7c22184450e2210c238fc43f17491c4e3658bb48e232dcc2828b748e0b34b40038d2e8de7359c0028d688dd335d44018d768dcb389c49a8e248da7292c74384191d1111ce52d8eb108e63aba368ced107fe3b4a256ced900123b6a255c4a117ba12b4365843d1771128625586d1087e1282368c6cb176d10fe5cf8a4d174210fc03f8a4682c3317c5258c6102c22962367cd590fba356a0f1c1e3149d1b36527862f0f061c72365cbaf011e2ec2360cc0f182217fc2fc839c8d7336946dc8dbb1b5636b46cf8abd1b2d1ade1ce86b587ae0e6a359c47308cd1ac639387250a2d1abe37d8a4c8d0f213c1ce430794aa0c1c1748974878739ac1e18e6c8d0b293410b839d04c609a437b46818d5219d410b839c8cff19cc39b85628cf3225c52946778de6293233ac6a504be1aa2339c73b0e7e145a338c2d9059e0e6a337c7910c521a92336cce519ce1d0c52641ed83da293a249ca590846124a239c4730cce2952231c46314b519ae524858f0cd31e242e8466794222932332ca490baa1924331c5e1073900b614c802d14aa0e341c2813101660e6a330c76d0ee2291c52580430189197e3ed88c48cbb2964206815d07e516de2db8a468cb7010c52546598282078a32bca55080a0d4c1c2464f87720eec1cd464d86d60da41ca464b94a62274586889e8c9329242ea82250ba1191e26982928c872264529464192e629522adc8c50ab622ea31fc5fb0bfa299a31ec9af135626a44d6839d0bea17dc533463b9cd626c4736463991ca23a41ce4637920a2bc448346358246157213fc27f07ed18ce52c83f915760fca1c5ca550776048c1c5463199ca07fc673461d9ba622146ea461b8ff60e6230bc8e111b60e722d0c5a10bb9088e52385df044616da30acc99195d039e0738a488c2329641ae84230be1183e4508a528c1b1f6c4f485568c13231457388c28c0f18a438a4605933e2c444d1442f885a10ba2f8c3f114b117be74d83df1d39174e312839c8457279c3e98a6711b22312111c223045617722adc2290ab5173e1a884668b9b1fdc48245cb9cd639b44de89bf0739172652480e9842203a22e3c0e9149117161ce87bb1141170e499851c8aab0d2c52a40e394922a2c071408f811e155452445b99b9e378a1edce3107b638ca2d2cebb0b4916d655f84648b5f1c7c52745ad86a2117a2b7c56f1d8916962b78ec2861b0c3452945a3935626a4533459f9342295a2cec5d715b217622b8c5710a49161636d860a8adb287c2b6430d861a2acc18743bd9cd60ef4736457390762b7441c456f9d7e0f84760456b8ad629222b6c62f0e2915ae2e88ae90ba515862b08a468ad315f42d84567925e230a2b2c23504ca0e722b1c8411086299a2b0c5b115d216ba127c24f0739157e3ea88308abb0e24559838a8ab70cc41ce41f599ca07d46734559828610940d4455790662c54418450b8a16294a24cc3e10931023e0478557149d11862308a5a8a7f291c48d85830b6114f613a8271072914ee1ce85170f9e20e203fc07f0a72294a29bca55070a0e3405983b9073513c613c84f08a4f109421386a485c722ec17188c08a47050c1d545218c561a9228fc7d9117514764618b131181146e39a85168a3320d458888388a2f211441f839c8a2b16d4523451386ba1446244845c8a1f12345118a4e8a1b28b4286450991961422286c9131216299a285c2f9113a1426467839c8a0f16e452344f589b6137c278c277072913be5278489011a078a272c6af15f61aa2245c48909161c6a1b6c35d14ae0d441b68a55141e1392276c5390a6a291c06584e981d603b41cd44e794261192272c7bf135a25d2270c86b10da0e6217cca5311320be444e44df948e136c1938395046e0a4226dca47064e01e406144d785c20b7c1ca447f90d211fa269c2bd05860e6a268cee11de111362268d46899f11346a244cd889a)) (q (ReplayFast.packedGroup 6 0x6fc3bb44918ca225341e8862b0c26161221cca3310cd0b7621c82dc849b10e4126412f892204ba21bc4a3086d0ce62518338886310c4427444f88622ffc22786d3182d12c621884b10da23002239c5ef08e5207e40f8472904f17bc41348e5903e209a471ce691cf123767338e7891b339a473b48d59cce39da461ce471cb122b67238e56914f385426748a19bea381a44fcdf31c0d22766fa8e04913737cc70248999b9e379244bcdd11bc522566d38dbc912736a46de488d9b5236fa445c4c51b251136685844c91133434226486f99c633da431cce119ed21866718cf890bf32dc665400b8016329a42ec00b1949213e5ff84b08863213c2188bd4909f2f445f544ad9d9212b2263cec7095912fe7648ecc896f3b1c766419d833a323a24bc19d1919002e0ce800b1921110e24b8c76833b213c25b84c7097e06742218c3e909f125c63d4839892e31e2256cecb095915be75e856e88e73ab423948279d5611ca3d1cea90f45208675387a28bdf3a142f7481f9d0617ba365ce810d951b9673f86ca8c3f39f430f44cf9c46133a266ce2109990f6e70f83db0dca38aa1edc3db1c6d1dce6cc86f38d9e3612262cd570989130e6aa84c2897b354c25e46e99a9e12ea367c4c90dd21bcc6a686cf1ab91bce3798d6a8dd31ba46bc444d9a3a1132259cd1b0965129668c84a48e0b345424f44c9902e13243828d130ee6348a382c7051a61205e67e881599d220366698809997a1eb66568711992e130664184b982c231c2258cc15089d05863698161098212e461b8c13096105860b08c628da72ff4368cbd117cd10fe5b2843e89a32d8c21f44ad89a212b43688ed6895b12b476f44d189a21b4c3688ed48da712b476e45ef8bde3a643698e8e8bdf17bc75146cb8d963a5c3698e8c8d9717bc750461f8c3e3a543698e8a8c3f17bc74f44cf899e1b9471744cf87b638ea266c4cd0dca38b2266c3db1c71132e26586e51c51132e1ed8e34898b131426586cf1ac9132e3798d72898b1ba46c044c3898613143678d62898b1bcc6b844c38dd235fa25ec4bd09861b3c6b044c38de635ba25ec6e91af912ee25d84bd0d9e357a25ec6f31ad912ee3748d7a889b113425d87731a5512ee3828d388967133c25987731a5112ce3828d36894b133425287731a4d12963828d34893f132c24f87731a49127e3828d32892f125c262819d187612f224bc16118cd113e22784c3097612cc61c444f82c2319221fc4a50d9610fc24f844f092e1c421b1c61f14990d5e1b18a5706ae253c52a479f9d22109c749474f9c3638643a78e190652386a3a7c91714a508ae4f0822a891b1224246865f14ad04661e88163027a046231fc0010ffe1f5c3d6432f864e294c1978869113918f652887890e9d0d3e1e8834f023e046203ac3a3014a023403a45cf94b611c42e7463594aa0eec31a434d935226ac31f863c8463000411c834d046115c61d1857088ef001423b45138a26296a37ec6bf037e304460785ed0bce1ddc0808a4687e30fc452c44758b261b7423a45b3948e16cc57085068df7293437e8ae30df5038e07180e68abb157452a40a387ae028a232c46514b5117622e8a5a88cf119c52d43ab8756295a38ec71d149d1c6638c8a4e8df31be452646f78dee293238dc71b149d1c5e38b8a4e800f001c3cf43098612294a403c0010f590f7e1ef8a008feb25d452a47f3933a295a3f8c9a514ad1fbe4cf8a5687c30f8451447ed800a1fca3f5c99b14ad12a64d18a5687ff0ffc25440c7818e291a2d8c5b1148d1fa62d98a468ebf1d7c528475b8eb629423f3c89f14a51f9644d8a528fc7000411847e1913a294a1c2c38514a91f7e1e8811886170c2c52943118622294a187c30f14a519161ec86448f9b0e8c03a40c18182291a065c0cb148d030e0618a46818b031452340c98192291a3e3c39f00650e361c68a5487130e2452a4387870e29521d9c3b314ad0ec61d88a56875f0ebc52b41918322292a0c5c18b14951f160018062830f061c525418d831a292a0c7c18f14950fe61fc8a5887e70fcc52c43f787ee29621fac3f514b1182e1e8860a83cf079c52741e983d2293a0f2c1e5149d087e003821e83d707ac52743fb87f629623e1c97714a91e864bc8a548ec725ec52a476187fe28da004c00914751d763b08a508deb1bd4526475992e22952070c0e11491037e06f8a4888bf117c52d45d78bae2922292c3a30a49176e2ed8a488ba3174452445d98bb229222eac76314a112d62ea8a48888b1d7452843c58eb229421dfc3bf078a29920cec4b5033a306460d8c11181e035c3d0819d1832035c6078c111836179c5fd8bff17d211145e68407179d1e8652380f314922fe45ff8be9088a129e5e68591179d06763d084a717f62fe40ce84a717f21f143d087c3088a2fac5e884a50d9610fc24f844f0e22125c5b18a7d16c91f162538bf90f42291c5f28be90f8611120cecbe317d2067422247c3979a02a45e746179bee185c6fc47bb94a21d6c581875e8313062452547af922a160c24a47ab84f609f41ca47a9948e1db429a85148f4f23f458b89028e9329641fc83f7145e1d222acca490422014c06f435586aa0e52015c02f00561562072c0e5149113561cf87f90a0213523d2c8e311ce299a388c71116ed129e2538c0288e711cc75a47a388e63aca3d0c4a71809) (ReplayFast.packedGroup 6 0x20c203fc07f14992b5e2a588be8bcf30442f38c0e95a739cc73a863b1cba3982568ce6b139239b2567c9150b0223fa566c3f3158e0fd2565c92512092b0e15f82c114c92b0652c840d02b60fda55dc4d11cca29ac47188270dca2ab62b788210b4a2ac238bc717160a1c5242ec9b1079a295a24bc7b70c81002e3cf885d092e320455a8aad0015125e24b800a956b06cc6364ab394b238f41ab8e3e8f3f30cc3cf8c33186a0494525479f94aa0d8c61a44d18f3e296221fca4b09a2011c21f4ab19d9e12b2556c44303392a962c4854d0a492a8e21183fc953b108c1d54a9b8c461afc35649c99392271c1ce4a97982203cc60742e785ce12a22c6c5890b1a0e624ebc9d7149d2a5602a8a93806e1f1a548c5d703b217424dcca470bc2138c4dc89d995be1fa22a3ca4f0a8e27622f1c5e30bca299a4dcc9b9148d091e5298247151b14d43214a8995c2183a542c2fb05d21f9253ec6af15be25aa53dca490bbe151c2eb4a77884a0ff22b8c54d0ae125ae526872512d51abe52687250c321aba27cc7db134d0c1e52a84f909fe0e741cc8613060d29d611d892084cb1bd413286f89243094c3f14329865224845294a7380761f1a2b5ca490aa615aa173c2e70fd517a62f585e914cd072e20283f2825f04bc0e54a71884e20d2537c5530e41282645d8a09118a08a41ce4a6d9cca238c4fb8a6b9ce639d41de8e5b1cc11cc616c828e889f3984737443199ca1cc467340d78862035c227404589a2011421f4a699b16367a531ce6b139239b20d9cc93036632520c8ca4b073624d401e819094c3295c1d68ab50761297e281893b0d02233c2a488c094bb393c73041db889618bc0ed4a4599261b1c64a4a439976330a520ca4f0c461ab413485ae947f293c311871d04d21ab251ec22707391cce0768a488c7333943998ce684af37dc31c8df8845b095c11687e0845f183c11786428147022c0514a3b906a2c3c41b4a3999261afc64a43b794ae39741de88d51cc639cc4fb43b5876e0ed251bc8c5045222ea51acce50e7a339a519c4e90189076e0ed86ac8e531c8c3944a318a062922514c7c10c3226bc3ac4993949e1c944c941079822303c080810707351ca63948a66944f37bc70047cd80ee1f32512ce011c21284e6a482451a95284621183fa84ab09543f14a098f9e231417d883a940727f428488c0829b05345324a018a2e0e744ffc7cf107527f6573854b13a927ee72989f99cc639ca21ec43d073527de47286e50ade208425b85a5098d0ed61da8a6493eb1c9c1ce49f3998633621aac35514b127c6296852493d7140c306424f9492154c46082e3049e175a4ecc7270e35275e393854b0e35274e524893b13a52756284839d0f9e23124e9ca490aa6140c2e849cf8a56149226cc4d90335273652786230e4a1c724e1c5db15ca12d22e2ca530a16142429985c49373138c2f085b6936f29642028632936729242ef85490bad269620284aa9347294c3e08a0f0c8526862a78524933f14b437b499d949e18bc2a98a1f0e2911e6509847914a5266e42a885114cd25b652a895f12d925964b28a4e9333109c1fa4245848e09145294743921e24742d146878d0e1cf43a089988d0f1ce43a087430e7a1a1c533499990a60e723dcc427085a20c21b7c36f06fa119a31fc7b90c7d265e2068043052126561cc897b0335264e313871c932306ac2c2498f884e0fd20c8ca4b03162a640c84985884e108c418410b86ae25e2084c10b021229924c1c655078926062a385df0bb925fe4f4844a92fb13740cd497b8ca619441cc49798caa0fca4bbc15d07291f263d887c9100d25d63c0878f0b4525ce32484b50426257a302c60514ad1a06418883505aa1a024b8c29315620a5a479ca530a5a283c52987c111e525be1ce85170fa220ea4b6ca550ec61e843de8619073925ae30c86f692d3252c4a6839892cf056c52549658a8e1c9c4b0c5af15fa1c6a4aec94b12b9257e4d689af073910ee21d8a4692bb1edc31f435587e62a8c1fd435386a60d524abc2370fc5024e049809108b9255622e8951839e07341ca494f8076199a4a4c7810ece1d7a4a3c2050ebd251611c8395023e0d6c0e68943827a1f7a4a0c36706ca0e5249ac1ab035e0e6a333c243082a0a4223cc66708f22952495c03902ca1f1a494c5870a49249e3ea8806924b245c1948a529247245c4888915148e1034021829285a30b1c16887ea91e7294c488864291e3294432985950789124e2018a590692124a065ca4701962a1c06248ed880609cc1fb48eb9c9a397a265ce411c3a132a474cdfb1c15219e6eb8dec909f375c6f448179b62371a40ac49f1b3520366c38d9a8e0b361c6d046e98e0a1ba2404cceb19fd1eb66758d048eef130466a4773997e3352388ccbf19b50a7e14f8cae82c3058464546f398e6322a369c16119091b3e6398c84899312ec3b98db28977127c3798d9c893f1b3c24f84bb09923542367c6cf1b11127e368849f102e345a368c6b7102a340235bc5ef101a33b22f7c4c11012335a260c4c10f5a3302260c29f0e2232c214fc4b90982326a031c01b003a000c52484e9009e039c14f80628973058425c8c8688830e8c00984d708810586258816118e914f60ad8a4a8067003c006839f00aa14f40194335927a0cd219bc93d066d161616c884d10ae0b3c35b44a38d7e))) (q (q (ReplayFast.packedGroup 6 0x133c58644a5894a12f2509c19d1945230e58088c2898b2c0472a43db87b637ec70744c38986284c2628d94960b130c6c84a238986363a1edc3db16091dee7098b0a891f288c2478a4e840b292c526877b040a291a5b2c1811721028e01080a28193291c0768b5901912cae48f8b9c8e9f1d3c5284af382362caa14fca510f120a7a332c1810cc92a560538a9493df29644f789e915e60fea53eca7d149918fe4a5863e9293252452849298dba14b449448ed91da2962495c27912551cfe52b84890e7d11060068440924309ec490436586ca2d92593c879164d1e7e426867110ae1e7a5afce6b1cda0f0c5af4ae195c2294a2a1c6d90a52150c29245418dba1504294892892bb21c44ae449389262962124c2450491020603f80808de71ba43794ba5922a15dc48140e59492022c07244078db2101a38bc717149d2e8e0a78a6486bf0d7c1b0839497431e0c4bd8764973f296c326845e973b14d43e08a0f11452e6e52c84f11733100c1f9492186be24825cbce1116152e5628186a497232e4452a4b9380ae1f1a5c8c95f0c321fd2305c6130c150d661ac835b0729101e2968b66815302a42038a46950329240728a8101cd2e3e41c8b0c971b360c6c54b8b8c76295a5c4cabd05ae29925c3c4b9161e18540d98c80970b10345618aae86430c843c68a52950729240728a830b8d2e0e3ff880115a52e066fe8b7f960a38341ed49c1938239b2569c6e30dc20e62190cdf7064237e207ac021003e3044607810701ea291c2f38a48956329547248e4f1cca238c472856f156216944108ad30dc92df643d892f0f4d2c262228b090eb528966f78a2516152dee1de85cb14ad0b5e6d582d71b592af66d682d31b5523a66d58abd1b59132e47484ca96f321ec47e4b7794b210345bb461b8ffa186a5bbc65507ed20d649b8503106927fe49789fe96eb28bc5284af9949224dc2e84909922a2422575ca51078a2bac3ae471b81e617e452347198e362be438c447988f229321ddca57077604ec530457d8afa14ac36c8b66818f031c5234b73825a0e6a5b8ca4f199e1e5c5b7ccd919dd29b65238be514d927ee58089fa95db241c57688fc951b2a345294b6d8c6207d453240a389d2028a090c3ab02420ec25b5c62513d21a9c58186aa8adb15b45274b6990ee21e41cc4b6790f215442924b6585be2d8e11b827112412d8601c8290877f03bc07883bf09d11dae67a876b199e33622cec59d149118e611b829a886310c431c839c96bf0f245324b5d99ca1cf46734aaf852a2abc14948d191a212625adc4030c8d1cb649289150e5a294a092c12514952d6605280a707292d5e1928a6496ab1de43ce839a96a738047398e111cc62c2c5a8cb011ca51dc63b889d19496057459f47618ede27443b04b4f8a620e725a6ca57084a0ec24d8c3cb1362295a5a5c5950b260e62547ca5304820c2a070c0df151e03825a4c92f11752a1e3ff88ac8617294c1888a8706152d1e3c2871495f7295c3f88afb0fdd2d1602780e29687134c14a443b8eda14d42d8407f80fe10ea59fca4b081a2cfa5a0c9c900060e6a599cb3314a12cfe02181888c8f09cc3234a8b809a0e6a016ca55048600b2399c7d9100d1836497860c8b2f160c2cb8733166d079e52781eb1516079a59ec5970e66031a59dc583123623fa59cc327132d2cde523803f064e032232fc92f0cbd2cd6492891106112cc63b685970e662cc2599c78311e11cce2c1858f0e66291a598ca470ee2292c01e80c4965f292c092818c965b1dc40c54b2b826a05743ef459182460eec1c74125824a0d8c52a40a9815216445244b299b2e36d46db87691b062032593c589134101be061806f0189071e6498c95037e071c1cd46638bbe198a04fc189013e062a592c7f712362402591c50309692ace07780f114c92a2609b839a8b5b296c23885ac8af3291c2bc851494db035c2588a9717f127de1478ab9052d22b649b858f11f9229e492893d120d1e7e1ec839c8e9f1d7457885d489a3294c54487e4899b13342688a6c899b29542688e6511c62b4c4fb429f8aea1752022c79f1902291c0228be518de0a7a1dbc4d10e9e2acc6d2888d0b72226c45388ad076e394c72284cd1c2238046f78ddf0d72373258bc4d1076d2c5626889f6903f134440f48398e9e229a265cab30e9e132a30fc4d10c3d0f6e3a783da8dd31e7c41c449f94261ba221fc79f142610fc24f8da0897b284c25e46b78f3e10fc35b8d048987284c261488b9426222a221c79f0885058621f879f02c106763cf819c89771e7c509843f0975205621f879f142620523bbc79f087e1dda2f7c79f087e17ba264c43f0f3e284c2648dc68da710fc3cf86d28da31e7c21f86d0962310fc3cf86b719fd2c3e3cf843f053d12e63cf843f097112c63cf843f0961035e3cf843f01ad13063cf843f0982336a42fc00b10bd239626888e488e71344239482789a2209a365c4d10d951b9626886e491872acc4614b0d956622b2585c74f0999133e3a78e17099d2c165598e4296032acc722457b8af615fc1cc4aff82821f7a3a8c75114a12bd60a181ea95e70d2452b4aef8ed632e466146659492060c27b86648e7b1d0439e839c95d3295c1ce895f0fa2167a063c0c914f2031a570c7e516161f8256fcdab0b0a36b20b2ca59085a05942f84a8d922a2a3256cc50313d2) (ReplayFast.packedGroup 6 0x317444c45b998ba16e20b0cbcd02c120565e68c5710291dde5e68c570eed17be5e68c570bdd1b4e5e686d28da32f3462b86d096232f3462b8b10961f2f3462b8b0e89732f3425c40d7979a035a30acc570c29130662b8bcd0981217e62b885e8017315c0058cb7199915be62f856e8b4b317c2d24c8398ba372a63fcc57196931f662b8cb298f731746e64c3798f630dc14c4c7b923e13ac2d849a3923e268a3efc5350eda1f7c10385b08fbf1db43d487df0b6531e649d867f89fe20c2264c4110991146e33f851b0ac531de02487c69553296c2338aa908bd31d615380e28acb0be42b24c37865230da639ca570c4a26bc2544bc58dbe1eea429c4fb10a527d639289f48fbf30f437cc329052119de08f87de89931be437d8479178909b609286f484cf04cc3ef426194ae18940a9859f04ce19da0a9c26104da167a0a6c389029a0e140a983888977315c62e8bcd0976205c63084c8955b317c4138aac939326c41eb89c89603317c72488671c062e5c5a88b0115611eb63d684a498e3292c0218c6d9496047c20a81889647292449b8b2298d702f41cd4c698a9a3112633c6490d0104d609a8c6582361f7a631c415051d31864748d9698bf317c52b8eb714423ae262fceb7091e3ae262ecdc110f6370a62dccdf0ed52b5628a8ad50a0d1cae39581fd149d159637a85650df1250e08f894298b3294c43489150fc1315e65486df1955315652c840d06a92bbe5278cd119ba2bba629c357176d2b1652d8ac508b931467308c4f9bfa3012626c04105862aba625c0410c8d312647d88ef0c1d311e5a88e62988b1ffc4008398985f064c0c1895f137a29542018c2e988730f41484b61864e2d82619c3271865105e52a8243082d25de0af89769883203461fc809093d2d6e1cd803f16b530e652a8243187130f60238a4a987724140d085b0987311c41c64c37808e16c261ac243053130ce01f829a986327a43e888010a0220da617c47104860d441c64c2d979a292c0e380f5170d30ae67281f919cd30a60fe8cb919ce330c5b74bcf948e01f419380c6917f2f345248bfb152e12e245ec8bf163e22f206cc39916d2201a066cbcd01b203345fd8c0f097129b65e68a4917f2179c25c44b1979a12c45364bcd979a02a45e74c27998a33645eb46df8dbe2942612c503127620f2611ca231b4519e6529891f0a6a19e2610c47106a216b45548466958b2b142314c1f8db61b741cc4b1d94a619e458e87e4896312c406b85e717f5307652989110c1d306e2a988c6983310341fa4b138b0a15ca254c59f162612a24ceca4f0f22267260bca4701da2fda60aca510eda1eea609cdab0ce236b2606cdb90d7236ac6d68bd91b1621345ae8c0b894a33bc6814c099b561e7c6d64c078152249424a4c0596fe393a601c2b105520a52451c9151145300608f838480e70c240398310914714d4451434f82820d3a252c97d0949127e4be849e896725f4259488992fa2222226c97d089912ee4be84ba902b25f440a44c992fa1322519ca47013e28ca5ffc40314b129c62118a7097fb396c52b84c51cc613344718e4f162a392c31d8e728d0324dc34043ff88de0ffa5fbca47007a032a5faca510ca218f25f9ca5906ba0fda5f8ca59069227ee20283f6912f362c6d286b9111a373444b8ddf113637bc5c78e0111aa2e5c4fd8b1497df15d43b68764948733cc3b58797148526c64d8885d07350d5e1ab8a5897db13f42bf4beb8a1e12243f94be98e7a29325f3ca1f0aa22e9a520c6250d761ab251fca4f14822b9c51f4be1949e1e0c56983990c5216ba5efc7cf119618225eeca3514992f6e28187890ce92f666d588571b592f5e6788cb90ee52f567248e4e977729645dd89788173217405c49d393a61e445244bd3900214044184b2194ae1fac59087f297a324443fb8636979713ec42b88329793396c1cb8e5c978f1e4431787208c2329645088aa10c212f161c28124969f2494488899696832d3c52940b993622d0204eca57153a108c04e83b2816f02dc05c8290978714cc285451d8a1222ac2a5851c9783295420b8403177f02cc1c64bbd8a9e17425a7cb4f0a1525ce52988cb12e52a7654e8a56977710345254bb9925e17325abc08b15052a9e3b3877f0eb9284e1968b568bf7295c21985228beb17d42fd85ca92fb34441028d0e833b284c0ce8759191106760ce8ca08eb3324c64a8aa7190115fe2bf897c8c831d645908640976f25e452845f38a6a16c43b68a508bdb17b42f9839c976b29443c1865507892ece201823905212ec63ee82531061148e52b84890a45214e4f1885310652ebe3fe84d894230d7450848f98eba23e42ea4bad82be2a525d5ca47064e010c3ab444196b2110236fc6df1499161e2c3858b07312ea60d881ad14c92e9e45d8b1b11792e766f78e631c022e5c5a84b9198de1bcc5258c9d193e06cc586cc810d9d2c2e52989170fc1286e50d800890df140c4374b0196fe2aae3c68dfc932301fc2834975808e066a4b9c7bf09a122ae284839d0fa62312437c791089515ae524893b0ad50f8650283e090c321bc4308ce519ce33746688aab199d229645288ab11f9230e5ba8444894f29245fc84a701ad176610981ef0bb10d8e52583630c3226440c6488f949225d44b9487d90fa09144478b39100623fa41cc8391185133e26788c2897b)) (q (ReplayFast.packedGroup 6 0x145a6bdca4f0daa35ea6bec3591ad935ee5278a1f0c121474389877d1325343663c8cb4879f03bc0788ab3029a30b41e783869a0f293c37185510f0615b2681ccd115de309c6838d03096634325a2ca4901da2d12520c77f14812d1e27b84b489e718b45a344d989e6136269ccc11181e34e40834a259bce28924dac9b51cd91376523891f0876137460f4b47949e154c5a34d7994ae26bc31084a89aef08143ad49f18aa227c2398c0410e6135d6284848c96232c4424f4c37986e291a682cd051cd5338e5c78e0119c51d9667d8ce88e2f293c50f87830e2d07ae3c186d50ec901ae0f1806b03d532b650c8cac9ae715144f84c8b991625ca6b8c7830daa0f1261bcc370529300e52382a9186e300a6b7ccef0f59352e6a58c269aab379c6f549738a12257c6aa839c8bb729240c185da8d6f283c4b944a58d6e129221dc43b148d35b623884d7155135ae42284fb107935a613587f29acf2e5c72d8a5714aa392431d89f8965714245954d5994b611c45548d590709359646787e69ac718543884d618ee6357e67686149abb24bc5e945c3830a170a451ca0f1145356e65c8b109ab3047c26b4d5789fa1a926aac7d30f7e1fb253cca4f143e154c3c887178c5e1c5a0c7c18f14f206325c8cb9118f9354e3828d10990736dc6414d518cc21d726a2c3b51a89353e65c8a4d102e12ec6d58dad17b221345ae4d4d81e229541a58c2d0a6d352e37e8cee9a93145c41a4d47829e0a3a6a2cc2d070d30a630a80051852071a07bcc1101ee303a35ac6150d6a325254ccc93192a28e40df8ade870f29541c68a99070d30166028b14925b242c49689069a87283c37a494382ae250a0a6ca5501de03c40a684e89a8303b40d787c49a7f127c5ae8a45162134f66078cd781f2335a69dc47908e2159268ac96513260e7237ec79719a11ad663786fd14950f5668a849e87a739ac73685cb07aa0f4c35a4d39800a17b2648cce50d0e339a0fccce519ce07e46484d3797c6291c6378a4b14922fe42f38b868ce7055c33940df8422037a69ac1990306064c5744b2999a233bc5eb8b2916b934ce6688c6f149633bc5eb8a350d822e1a698c3d30719202624f88091a5f33946738b5d03fa07e43ba4cc18062030a0d6c1ad198134b62628e629a570a44694cc3d0b61349e6d588511b59349642682cf1a47127c6768d158f46202236bcced0bdd182e36b860a979b2f8c6378d150c2a00145e64d2194722b7a68fcdab1b5a2f646454b29948a1852103c2070b610536091814c91d3320c4748b289a3b367c6884a9581520f12253c4a709622a545f141a5834a320268dc3d907351bf630a8b870dfa324a68cce011bb62e5c6f584cf1702133268bcd07096526c673589b11cd92dce36a876d0ebd00be0178b72993b327463e4d1597c6291c6378a4b0c2a2e1c51c86c09a27128c64a4aa58a5a2a92688cdb51905343e23d895e85630aa4158872e9a1b288c2528896954b1b645524d0b9ba6225a682ccd51cd933ae6dc889b18f62e3c6ef88d51bde33aa680c61519892e563c48b948f4718543b945a58f461692620cc41102d33fe4068c09102d33f66c68d9e99f337ac67bcdb51906376a67ac95f0b3d33b66498c95038e0f5c3324ceb96a625f2670cb511d4a3382674cd030949338e5cb88d516a233867318e7319b71b945564cd781f6299253fc29914fe0a5a368c6d1093d27e646a8b5113f225f266ac3d307aa0e6a669ce6b139239b2666c84d13fd332e5258469185a2ea4660c2010315182e316860a997f014c053892a8ce707344a1451b8ce6146a65eca570c4e26fc3f94cbb80022d2a05bc0a90b1e038c05b8a48807300e43e340b789d202dc04f4cb78116134a5d7c4f3175d28365068a0714cd32d61cc89298a9e24a2659c7890ea22c1c2224cb1901a205a2e1c17d0a1215242e140e181c229224cdc99b107532be672872b19cd32b63c58008995736ac4cd8dac84db0e341c4847904d932a63e8884d1065329e3ea8b12994b294460f8c1495af233c56b4ca3942a299a650c2eb05fa2aa2302c58314a1052657e8604808f011c0a44c9b926e2412103c2070a29102629a8a0f0811326648a85b0992f14040cd49278f6e249a4d1c53513453246395839a98ef31bc5c3493f927e0022302c18303261812099c13318c9201e3db87d7100d2d064b98b408d7f13dc1ce46658d7e1b1c1ce45db8cc6199427b8ae50bb5181652b895f0fe218143e8862707392b566728cee8417076410586a88b6716cc61e86f995aa1be428a49bb85f208b41ce4035806a31da40ac815102d26d64da89bb14cd323e2c084dd0b6115c636c8570991b1edc54649bd937a0e72645c84d0739321e0ed839c990b21a449789049747296c234848108cd212e01d87c7054e0a52384c7270e4a1ca4425839c8e0f1c2438387ea92eb14044ba40b18162265a410c8210b490526148829502922e8a5fec91510d22ff262fc7db106531762148ac298af296c234848308c930b6234846d14c92ff62bb893312092e96434893317492f563ea8572979b315c616489798ba317c44b4b1798be2ff2266cc5f098a133458b8bd4970f315c5e68b869563317c5584b1598be133255dcc5f15750ede62e8c5f076d01165e68c57008925f662f8b14902f317440b443f98ae2f344be843e8d6f2f3462b86b69133) (ReplayFast.packedGroup 6 0x22cc4ad84f888131ffc5288801183e2c6450788030a6a1db42048583122a32941328c450baa28b451584750efe328462c850b0e2622c44294ca1881a2ce46508d2a97b302dc5258a591006294462a8a4f0f06293436a840d12f2109c51f856717b1344e3e98b208acf1e0c58c8c7b0c52149c27d882913fa14242b34c7b8ffe344c6224c759b0634446418dab1b5a34944064c69949231a457c4c05813e16125ecca570c5e3642594ca4914ae31cc49984a90bb626cc4af4ad596522b525d3c20b073927362d78ae713992aee5b88ce88bdb30442f68c0e8d771aec35e8a668813293436d876d08112a6606b84b117f62f94475c76d053d205e6cb8da31b0631f46618cd919de30346748c7f1b1637bc6cf8e01180a0f8e68883e3109a36b20b4cd971b3e13340b48b7f1b5636b46fe884d1bd60f8c6ed47bf9d4a1e3422e845f0a1e0e944eb89cd1a3e05a46e9846f05f9104e2098d468ad7035c367455b9b7231fa218cde7109d0f3e65c8a4d1b2e360c63783cf101a34fc61f43e39b2e360c68883371b5636b43b982cf1abd0f766cb8d831a2e288c6d1888d0b72226c5c78ce91b161ae46cf8c7f1bde38045cb8b51162a393c5bf8dfd1bd6376c6888c831b5636b45ec880d109a0b3c2188d22879f360c6378a4b102e2a646a741699b4636e444c889b02d10cee6088109181d0cde6888c8317b220345ae8c3e85bb292428187910ad505a66cf8c7f1a2237bc68c40b7816e0a9c528414d854631d205bcea51b06296467d80b719a231bc221819d14960f740a68cb9198e33740b4849b07d20b74397814f149e265c1928b6d19e6345c5118b391ba62d3c00588610ade29347258a5514a239ec7048b75066e29641ee82b105b90cde6cb87af092a368c5f2858f111a12c445f8a4917f616e43798c7d152e2e1c6618c270ee61c446748c3f181a362c406870518fe320c6ed8df111422e3c19b8de71bd50cde7018b9716a22aec7278aab16fd0b765288b750f5e291a0e1ce4911d505360a68a5714b229441f48b751496070c5a78a4d05b612520e1ca5116ea1ebc523414d9d4a29440a6892f17a1053652c842319f6365c6378443033a10946408c8916ea29443d78be509621b3c63e8cc9016e2bbc68b8cd1148e292c1f48b4f092a163c5248a9717f601146138ce9160a368c6628cd902d20f7424d8e091cf629346c18c0d1672374c63f8d8b1b3e106c5278997064a2db40e18c3f101a320c6ed8df100162184261888d11321cbc2c9878d125e227431b8c45092239747008b971072379c0a642db8922361a0e1ca47084a2a5c0228cd119721dca0a6cc7f1bde38045cb8c831bb637ac6fe8b7f098a398c63d88e2816f294405b892f17a102de52c8a4b07c60f746c98b7514a21efc05b8a4707d22d3c21684950b1e29240b4849b083e05340548a550386109c1f589970e5e010c1928ccb070e2f040988a57143e24bc3ed8cbd174e280c2c2808f00060b6c54082dd06760cda05bcb7514b2292c5268a510daa1efc1f48a47169e070c52b84270c5e2ccc1e78a5907c60f746c98b7514a21efc0e183e9148e126c1f58169016e24bc5e843cf996623fc3288d8e854f24bc5e8414d879e295205bc59314962d3c5268a57084e1cbc2ad8a4b00861cbc2c78a4901520a8c15382bd029a02dc6ca80e68ab7295c3178a1f125e1f6c31b8bcb0fe63624135855a9b2b023c38b4d938386295c52c8a51084e0fa45ba8a4b0f7e291c5a7895d092a2d2c3168d9194ae287c3ed8b209b1f295c50f840705a20e623dfc7af14a1013e02787c48387296452883e3084e0f741f583e902d2109420d81c314a229343df892f17a1070e0e1892f17a1070e5ba8a510f5e292c5238b4f092a164c24d899700860c946a282010316070c6c4892f120d36263c187ff188a25ec31486ac9a8b351452a42fd948e0bf4182846b1566031a3dfca5916ea29443d78a4714960fa45a784950b261efc4bd87ff125e241a3dfca5916ea29443d78a4714960fa459c8b4f092a010c36a85930f060f741f5874f0f7e2cb26c3c95d16951efe2128783084e2a6c507892f0c6e311431485270d5a13ec284850b0c1e14cc3df86649b0b37c47004d819926070c64a4bd7839e2f5a6a6c0eb01de03b46a64c1d922230746b8cae30fcd238e7248c83193e37bc7008b9716a2398c55888e316fe23946fe84bf1bd612b46ee8821102e1b946d68bd91ce60b646694d139696101a614c1bd043d2f5e527821109dd2ca66688a4f165230a45eb4d099a26324a05cce6b017239b266dcc930cca325263dc3bd1ce6238c66d48898c321912220c013002a1102261c8890985113622684c291172224445456f889a222a25fc56f097d12de2b784b6913331ec44c4c9f98f6378263fcc7b1bbd06760ce8c7e896734242594c7d993e31f2665c46d199535666ac8a548b6716cc5234d6d9ada296a2f9c5f3148d32ce6b88a5096e72dcc5284c8f99662942403c94b100d249e43589269843323c5234bed9842296a5b2c65317d928465088a58967b06145b24af38b062cf452340a3803e028a552c873154919ce1ad86728c17253430545718a5615c24d1c9a314a512a62548a5686c30d845794129824a04a2602cddb172e37ac5a88dfd1809356e01e80ed035e01343e2449f9ab6127a6bfca491276140c6128bdb0c92)))) (q (q (q (ReplayFast.packedGroup 6 0x11922ddca49125e295c3ed883b106207bc40384ff0b8634344b48d791915133624681e2896f1b544fa86fa87cf1f6c49784910be50f3e3888d4a871f1abc4b5820500fe1d5a17ec97b07ce0e620dfc20502e900c6525822d008629642068a5101621024139892f0c6e249414783ed07ca29342138031125220d4281878910621f743ed87d514ae25ec2938bdb0d52297c0a28585091e0eb40df87468063379c6378443033a002c6408c89149629641168a5101621024139892f0c6e24545f284b10d9e31f46648861084e010c2068925051e33342098a4d141e39ec6c180b714922fec54b8c77198a337c3b5888b00620f4434280b114a2292c52c822d081209cc05b8e7b149a31bc2218c811912010c4978637124a104c206828f122a2f9425886cf1bce292454b8bfb18ee067463e8cc9198a337c3b58d8300162184445803107a23a941f68cb90e22352c2598a231b2e368c4468427199a244c3c683e5141e382421082fd079e31bc221819d190232245f284b10d9e31f46648a97149631dc6628cdf0ed6010c65c87111a9612cc511800b10c2222c6cb8da3111a0f44666892f0f1a02a457882db169639743ea883b17960b3c1698b5d19da28cc2f7820104061eb45328cfb1b16303461f8d9f1132203419b889b193e37bc7008b97099e238c08f8469071d0f3e23f8a2d079e1b542038783096e1f544bd8663073112de5e58609110616ea1e7cea51b2e368c6c18a4f19a212240e6814119f60d3c23281e7181a392455f88991ba6226c5c7881719ce2d7434384b685fb10846c18c6f088606746408c8917ca12c43678c7d19922a5c5258c77198a337c3b5840d19721c446a584b31446002c430888b1b2e368c44683d1084e3334497878d1d4a0f3c7528c6f088606746408c8917ca12c43678c7d19922a5c5258c77198a337c3b587111a9612cc511800b10c2222c666892f0f1a010c05482db169639743ea883b17960b3c16c82d319a62d746768a330bde080410187ad14ca12045d184671c920bf468543cf80ce293c6678797080e1dcc3d68cfb1b1630341e78d9f113231d444d8c9f1bba37bc6f58e011bfa2e5c5bf84cf099a201c305468594ae201c16d87db08fe20ec5e58bd3183e0e642968d730d0a0e7431286b68f3713ec42b8a3a8e8f02cc0c646b784ca1d343a3847c8cc705d42808205147619d460245bb92d6142225bc4fb14e10e3e1da838e80cf0734289403198fa3314139892f04ee0f946c1842709e20e8c65c87111a9612cc51186631b2e368c4468c7d198a010c4978637124a24545ac8cb90e22352c1d1878d1c12360c210803105c201440338dd30186031c06485b9040a080410180f101d626c444d8ab319f612046748c0d18fe37bc7008b97099e33ec6c18ea508ca30b40aa8e4919ca225c40b8e5d19a2201c2dd4031925e18dc49289151c1210840218cb9074624bc6cb8a0f084e131c5278ccf0d6e1b543cb87830ee62bc43d68d8b0f7e00c406180c7040a03ac0ba879b096d1ade0218cb90746365c5078a4f199e1b543cb87830ee61eb46c587bf0062030c063820501d61e6c25b875c8cc7295c40384910c171f6c2f9cbd3073116ee16d897b02e9131e0e78512896f1e7c4bd883b059a249a204ca4b14b208b452880b1169e24bc31b43e78a021e0c225432f813e0e6a17cc5950b262d2c4b482e78f6e1cca116ca4714a2160c48a80b1190905a631782e682a712dc26340bb94ae18bc6c840b194a229640b48a4d1006292c20680b1148e1cbc15880ba829b2cbc37a40bb958e0d5c2138a570fb620043ff8c1f16320b6c5e5840881630cbc5288a5902d22b1c1f38357149a283c4018a4b081a109c29a876d0b0624542dd8043132e2ce439780b1017602fc54682f9167e062c04f87b7024a054c5638a5707ce200c2068427085a212c0a684d30c9a1e241eb8491074619941cc897b0be5054e4008b19183e1bfc11681528b7724545288583149a1db429a8a5902d22b1c1ab880314961034213843b0fbe30dc0d087ff183e160c204415394ae1f6c0a98c8b0b0a20cc0ec81bb0b7517ce0dc86a88813295c2488c73188a35cc645432f94a229640b48ac7149a109c1978a4e8293295c0a48d34865f295c63d8d9104b6182a0b4c0b7149629644018a51149a05a452b849117b210345078427065e200c5288c5514ae12442068979141e109c29a876d0b0624542048ca118b22a3435b87b710521db429a8803081a109c0d081b90be616ec4cb872f016202ec0a687890cea198a414cc1f07321bd423a895912c622c445987f0865f291c4cb8b390e5e2d3c19782db14ad0cbe3ed880116321ffc62282b11796307c23a852d1ae60cbc285895f11661af631287f282eb294436a87830ba905a65ec8a59016e29346f384231b2e108420d878d1496200c67d8d8318de110c0ce800b1972331c430856f1d4a31546408c89081a29444bc8a0f1cf6109c4008b190ffe307c0b487ff1002307c58c8a0f084e1e0c63d856702ea1abc33a8d890ede1d9c41486bd0c121c4c5168a1d001105a66688cdd0812291c5f2899716721cbc5a7832d096238241928dd30d9e2db463e8cf31986345c66c8a2315aa368c674888d181a362c2dc8c7f113637bc7008b97099e05a440b84910fb60b6c7248c45179611d42968d730a160cbc321895f0c4a) (ReplayFast.packedGroup 6 0x33ec2b78a51016e0fb45db878d1cf632046448a4d084e392c3978b4f056218dc6cb87ff1002307c1c486cf18fa330c66f876b1a2e288c6d1888d0b72226c5c7826b1c9605740af8e090f1a379c26b8dd314aa10141588d971b4622342dc889b171e0d4465c8c7d1986294449783ed169e18dc397814f132e0cb41928cfb176e39ec6c18a4d084e10846a28b6d1b0218543888d4b181a33a463f8d8b1bde367c7008b9716a23a941db8817162a3344727878308962dfc4128dfd1b5a33e2135ca570fb62f2c1438a570fb61e0c50f862f14061fcc135847c850f334466c8ad5181a33a463f8d8b1bde367c70083e3172e376c6f58dfd16fe3a9458b4261948e2f8c29a876d122a160c10184b10c6e3a943d487df18761b3c3ff8c1f18fa0a7c264826d17f608d45e48bcd16f6340a0a5ca4b00ca214c6c18c6f08860674005803114aa0d442028cb9198e218467d856f14a202dc1f68bb7190232245268e4b149e333c3cb86d519ba0e2467986cf18fa330c5b882030296291a101ca510eda160c0ba41d7816e00c452a83511496101452682031052214c0328a5107da109c0eb8a570fb609840eb8a570fb6396c05b803114aa0d445258405149a080c41488531b0631bc221819d001632e4663886100ca33ec2b78a5107da2edc3c68e7b190232242138e4b132e2ce439782b11c12245c6e98d97125e18dc5e98bcb0ffe307c1c486cf1d4a31f46618cdf0ed6345c5118da3111a16e416c82870f0631ec3148a1f08fa35a428e42879b2e368c65c8cc31b0629346688cd915aa30346748c7f1b1622746cf8b8f07c60f72130ca470a6a1db449789150b66160c65086430fbe300c2858bd304c20a1c60f43dd91aa376c4be8df116a50b667358e6d16f626fc5e141d78406292c03280b707da00c452a8351080a214c5268489109616cc52580b7006229541a8840510a601941f68bb70406379c6c18cfb18de110c0ce8cb9198e32046448a4d14a2122442583890d9e31f46618cdf0ed6345c511800b10c215bc2118d971b462234210841b0f1a39ec725899716721cbc7048917064a0cb46e9892f0c6e35145b685b90402226c5c782d90ffe29541a88a4d0912108420d84270f06159c2c38a9b1a9a083410f81d708b90b666688ea5102d080e4298d831496019467d803114aa0d442028a4d149e1e5c6378443033a32e46638ccf19ba33cc6408c89016e0fb45db8a510daa0e243678c7d19862dc400588610ade1e0c725814b148e1db45758af102e9052e6f38cfb07da10143c68e7b16720ac47048dd31d4a0f72032c78d10a639ec6c18c6f08863204644819d0016292c0188a5506a2101465c8cc710c229342138e4b016e0fcc31988031b2e382449788570d9e31f46618cdf0ed6222c3d688b10c0a291c5f2804314a202d431b892508260a3c666879b16ba379c16c8a47008629541a88421069e2e6c03280510186031c100820302963512458ca4b006229541a88405016e0fcc401892f1162291c48a863714a11eb64298d8318de110c0ce800b149600c452a8351080a32e466388611902322405b83f3100618cc42b86cf18fa330c66f876b111624bc7048d970f1a39ec52684271c9618145238be50086294405a86371bce24941478ccd0f362d7416c80b7006229541a888e3112e144216cca571cb61f6c37e883b162629245fd82d914722a5c02283d3098217bc67d8d4b0f5a30fc68b8b051b161c146d186b9066e223444c8c9f113637bc5c78e0111aa2e5c5a88e631ce63a944be4605922a181464248e3949600c452a8351080a02dc1f98803125e22c452389150c6e2942458c0b7006229541a888531496101431983f3125e293c5ef8803149a109c0218a51016a16bc31b8925051e1e6c589858513ea27f43ea8a3b08ea14045f045b394a2291c48a85350eda160c2d987df1a762aa21c4ca9914a102d652a8a4b02460e2405a818c912f073c0e68b9a90af035c2588bfb17ca02c648a80b090a70a9c528484b8dbe11721a7c1cd069d20a623c8aa88b5f293c3c186d50b5d161e524850312761d1c4e9866f0b0d201e69e8c108f7f24ec4f546fd8fb624ec56c44a58f5a1bf4252477b8a0619223a3c7890ca225ec2c38bbc8aff14042bf46b792ee0fca342c6c50d51176e0c085da8cc737f43bd462394921e2449b8c668c171e246ab45f38a2e30c41ce45bb960a368a03ac1cf00e90ffe10183fe8b5f293c3118725139914c62b18572899b145c50084fb147512de1d1864c881312441cc43e58b46299c4e587c286c728b449c8a1a85072b9c2d7422d8a6235920f4c62f03b61ab435d839c80632944153803082ab2e3c6b340b18aee326a018ca59084e02dc6c18e7b016229441168a4d08120f941f68031084a107c21581551496010c206828f122e24bc31b415584e6295c403863b1cb6292c0d98e0918de110c0ce800b125e1f6c31b88311076244c48a81ef17ca12c43798c9d19922184752815507a20be46868cb908fe29245fd8cc3145a2a5c5c38cdf0ed61c444458d4b0966288c42a87db0f1a379c6bd8211039a250c09e811919f6392408d8ce9112e19c430e808b0c1213320aac273125e295c3ed883b05a60b3c525840d00860d8c41881ef199a0a0c13b84f1074616ec5258b5914660814100820314ca12dc5278211011a073c24181e902aa)) (q (ReplayFast.packedGroup 6 0xd9c0e68afe8b6b296c2da845c8e331c645274445888a2942138c2e11a4908c613882308f9b02943e64bd997b22962141ca4f05061c72584cb0914a12eb613e8bac952b28bc54a492990da24a221ec43d1bed355e00e8019038d353e011801f038d044e08781130755307660e8a5280ef291c0758077018d2a9e5538a509a9b257c1ce87d315f5159610385648d6729642f88aa107f5143e28786b29a07293460f8d030de9352e4f0871287b30f6430b4d4998ee292a548ca9107392ffe4018bff06a9351e4018c549a7f292c2068043064e191c139809f167234f611b8976953f295c1d98a9f075d34ee3ed87b880d301c403481e48cd309041c3443d9bf20c8421e458b949213f42c586689803056c5254a89987a0a4a1bbca471496010c600437386ee048c1b9830b00e62a22490c237124117462068aae83ef13a40fb8ab2888b111458383c48623174407985dc805f01cc017831082c729640b1836b07e134ae52c840306a20d52692c07900e90d8e3c289e506c530d62018c348463094c1184d2387f634665178a509a1f295c4a082510bf5181652787290daa1812686cdf111422e3c46a88e5011220843728e731cc62d445cb8d0b9aaa380a681c479155133e652885751829338e32a8a5099bf1fdc6a448df8836108455948d791ae237c5334ccd8a1e11723dac7b50e65332e523891b137132d63c68dd4943b295c50e839a9943295c4f48b208a6f29541cd823f0a6d0316523803f01da031264dc4c119d131d6497860898d3091458e413994ae0e6c32781388abf24bc2af4c679bfe2dfa59bca47046e08f45ac839b09d22cda625c2110ed530de59e839c986329541218bc08a3f24cc28f4c198e5e30da606c40d0032006c6254c0594a22f0c31e4c01948e027c6004c038a0a20c2600c4e901952fde03e80c693831eac4e04bd9885a09cc5604bc38caa0fda3e6c0870f992efe52a8405177b300452a4b9b97ee05e43e24b57885a25625a9c5510c5e2d9c37787208147028c0f981fb14c92d36528897b0c792c6e2128ac0946328c452d485b96ea2aa242cc2050eda2eac525444790b621642234b17948e0c9c0374a4399862bbc66f8a428177295c4f480ba9627291c29a89150a29130625886e91912327466284c11a9629320d6c1ad14952c4673986e51559149636e852495fb178c3f444a58bde129257accd1162126d64da8e6a81bf292404680de831f063c5254ae7848224d256bca4917f62a5c3694ac794b20d2421283f8955b209c5568821145e054a479ca5310e623ca169c93305a5071e0e38a4a8827104c52c4a9b892a241c227c7ff1695070e22781c31ce12a664bb840d07f9216e394885b088d28c62448460943b193c12883b28d73379c3c686b890971b54527849d090e212a50dca4909d20e6c0438a8294072efc1c242a790d20a9a500c0a70f8d093e499824e93fb16e444d49fb90d21eba4f5ca19127d093e548824e939b056c4e5c935035127065d68394935721a449987ac85cf252c17349a9943e2b5a25ac4b50c9221224becb7f19f237f235ccd8b0d72369463f888d1bde22644508ce292c7056c5f84961857e0a4a0f8c1f11585256e49b8c450155101e2c9840692b3056c4fd4943988a11fa49cc9330b1e1e9a493c7fb183d113e52b8e5d077a113a471c5c50a1235c2270c4e11969230636a87850ba9078e527821103c51df63be875c917f39ec372413982722d32458c9c11cd5215e507824690a7153c45d44b7896e3112424c9a91356343a412c15b1831205e3af821d15f1117e18082ef08bd078e52784890286078a3efca4f09122bd23d6c9110f37186c482479399862dbc67444ab881a12aa22ac78508a91dae52480eb16ad1c261a883fa879f32e466183cf1499039652480eb01c91b163b685830eb51ad667784b28d0b25ec65946798fe22bf42cf45b38b662962279ca4f143e13ca311c197165918164b08a4e8b67296c4348064884f109c52c4587948e2f9445f456797ca303c5c341918036064228ecb1b0cf1064600c801d032113266dc8898897f30fc3cb8a4c88fb29343bb847c895b1da46c1447d8f2e30fa225c351136d104e1a88b9a87c7212438443dd8f0629242c785030cde31a431141bf8f0608140df8af10eb90ede0be825685b3330c5b842d38aa62302143c5090d8a1c4a135c4fb0d0a1c4a130c931143a1e4c00441d78af630520a5ca3115f102d65248bf90d69022625f84ac80cb00c452a80b714960d44202806506aa200c13580b7149601940ad814b00622954212835103ae19cc5cd840506aa200c216827714ae109c0218a51016a1f6c497883b0f7218dc2828925051e0b3c33880890dfa2924108826084d71814523426196b213a42e341d7949601940188a55016e10141a883551006075c527803114aa0194212814b016e292c202835106aa200c52b842d0856107c0ad84270086294405a87db125e287c41d8637124a0a3c2c282d3197a332c1c341d794a2291c48a85831909052e1538a5080cb292c032815d02be075c26b8dd31bce38244298d8318de110c0ce800b006229541a884051972331c4308cfb0ade294405b83ed176e1e3473d8c8119122934725892f04c2292c032815d02be075c497814b09ae374c6f38e0910a6360c6378443033a002c0188a5506a2101465c8cc710c2) (ReplayFast.packedGroup 6 0x6a419c8b5917c62e1c52c8bfb085a1bf219cc2a3006a0cd60b586fc856b035c2588bfb17c61bf45d68a5885472fec2ac80d71619092e07a80f71a361b020b5c27d14b103765b88cb91985036e4a882d881a3043436f80d101ae2fec12580d101ae2fec5fc80db01ba05ac52c424b92a229641ae899d14ad074e6448c9c82d736cc5254147949e33440e98b6e81a32e446bd8097149a32e46618de501a22e4465c8097021a29346618de514a211641ab8a4b056a29641ae835114ae29542488a53072a0e7c12280d3028e23cc3998398828f25dc5298395127a13c420683f5028e245c31b414782d6103401b8779052609240a781470546092c19c8437086a32fc19a40d194b204341ca8df317c631bc69b80d11b66292a6f9cd3718de014c06e8c8117f61b3c5e64de98d8a37a215acdf31bea29645258459021a29445c88d7b07fe293404b8cb9198637941ca897709e20ad26faca5506a229626f9ca5706ba29626f6ccfb1a2d0ad652c8491149600dc1cf83f5056a2804524893d18de1bf45b4842d054618dc6408aaf12361b3c5f280b483c307840ea8cd116df33945b742b5884e24f428282b50fb620c26f4cbfb00891d8e3b18a549bcb073c5b887649af70f3c67d8ce8962f035c2588bfb0aee2f9257dca4700860c9c58b8b54934309dc3f1460f86ae0d7457d45a184f22d82268ca530c1e245c26845998042008c00e8a5508e235ea188c879134201fc10c8933040a168452383110b31326664c8a468c83190452a449794aa252c24b4de38caa2fc45254de199a2127a3e5c7cb0f620362679c9151909337666e8cf29a3b365c3b48d1c9bbf324c64a86c30d92299a6ecc237132d375e401827315b12f4652c842d04e620921d0c357084e0e843f84a7b94f6257c33c44b5896a29225a3c23d14a52126524895f10922d1a43ac5b508ba294c43a8bd09ba3292449987890dfa052c28188010ffe153c3a385210731373e02081af0315321e48d8bb89523295c213842d0fe61f4c4bd8c86846b29242a98785046907be0f7883a849f29243c28553049d1c861ce89f50a961c8211ac5d7126608d4548460b8c4a182a63cc94d125e1f6c4298969188a31e2686ca570c4a3282429c87910a529be3c28a6e963f296c24485b4947f0e6430d8a3e81a3036c0688bfb181e288214bc2bd052d2bde45b8afa8f873a9468647638ec62bdc3e148ff92022c7c47f49c39386292246bc8d71bf13736615877516b90e3652b8da90c4a32841c64dcb884e0fe2080c10100fa0302621c3270086199a1fec403085a0ff2194c2990652372a37ccc430df1372e14a8c3d0e5e1fa26e4c52b164d2e66507856484cf2e6452c411d823a099a551c4270d650f1e1398bba87830d7455143bf877e0f041e38ab2974f2f6c5d3495594921e242c7814a82e305bc0b886ff988a24bc4184269891e255452d426384c609a437f4741992a324c6728ce7195e1d042514d318d66292a66ac40d04e631322aeca5508e23354698855d02460e6a698ca55048234c20b4c16914ad196e52382050cb6030a6e3cdc3187d37166cf83379a220cdc6d64dc3995e36c231ec63d14a1370640188ac8c7b2eec31e4b119cc623645884297847a0a5a6dfc925153516864998b270a9e16826dec02117ed36de05488fc9b6b1ffc2af4db382be09e45394ac5891e2b12384ca5908061c226d8c79716ba293c0018c2b073536be3e988d3118936a64df86bc9b4f141402a860c918f152c46788c68be329643d585f09b43295c50f87db0fe5147e2a98a1f0a3d175e524855312661e142c785d68cf319e452b42d9949a32e416c4d9d87321f5406c4d9b8dbe14426ccca4f0c521e0c4fa8282979f291c0758bce9b2b185c6c9c003087931d628487cf10d231d26c4c9d70a2d2a8e2068aa28c67103c3194a3f96d21ed22b6ca4f0ada152c50f862f147e076c1ce895f0fa6269a551c273154519a628b85728c6b18d43344ac7880a2b1a015c1af009a03b401e802b0f89107e20f842b14c9195e52a823b0cad1de620680430ef1361e52d8471069628c2268c7e509a201fc06144ab8956292a544cd4f15bd05567248df11142342c0aa484d906220f40cd82c515110cde6888337109a36aa6c0cb7f086310c46ff4d7b94aa0d2c3344d7391fa2bb448380a9124a2fda334ca550736193c3344d7189e234aa6b3c5b307f135962fa89b482cb296413e81649abf2964212835d07f134964128a4a8acb294c5238583122a1db429a85650f51148628189e90a41326e52a84050c692fde52384e917ee0e6a621cc3d0a0d2c3e13c894e8357292c09181ab031d2c2e0e681cf0f5529de0ad8a7694432e1c525448f891e288452b4a7d9616091414845ed8326061454b85ed149129861398c4293b706742218c6e8833292c20c89da87cb0f9452a44a5894a2932471c8e314a506fe0df8a50871f29f41c742f990d20be237cc6f9148d130658784c0817b295c527813b03ce02f45304c4b961e326a3a3c7471491075e0eb8a5096372c6c52c4b57989629224f8cb5714b11ed64a587b492c710944b1495992b2296222ac45514911b163628a508aff194c2bf48eb91d62942412c82514b112ae13984aa87ff103452c432b86560ffa436c86d13e1131e2638a5a80cf019c52d422d845a294a656c9e7195910d6213843495ff))) (q (q (ReplayFast.packedGroup 6 0x160c4978b248067288c44a8da30b7233aa013c4f316d100360068a5706ba2962006c049073e009c22c835714961b7c023800d17f2035c5c88d7b14a21e242c78a4d14b20d741a8815f14aa1244019803b1a6e2fe406b8c6f1496109c0148a5316721efc2168c810d9e02d430a8be5192a2ca433d88ea807710341fa403390060cd2014c0d30061009652a87bd135a1d8a006ca4d004a01240068a51014e29641a88a55148e011c054839f0dbe246c526849112662da46e4879a804b012400680250052009c5258a51014e2f8c2588b911af629642068291124a0d4452a8047073e124452880a912662da40258904801b29440248047001a369c066839f149629641a8815f14aa1f1c5498a47123613ac4998033149a12443b685610a561f641cc4033808e163c02480cd149600341ab8a5902be00d422c8da71526291c48d87c709d600ec3c48351044600cc21389e113ce0fd420780ad13722932056ca4714aa29344b6876d140a282c57e403b948e17043f4876d149900ce0238a5906a229545f184b11722291c48d835d0b1e1e24111803313722932019c357149a257c33c8a4f015e02b40fc400d809200440068a4b007602fc019897714b102fe0248047019a292c01d8a51004e31bc4f48503126e29646d9840d00a60a5464080cf149600ec206829106a229540af86df17ca2f8c05f85a1167e293452981250eda14d46a140cf89622e443678d7b0c2a353c51c858518bd03360238049100609d437e4047808e29541a88a58808f29646378bfb01ae2e446bd8a4b06ba011c64086cf0c2a29343a080bb015f334465c8cfb0f25015e56a8ce8808f011c5248cbf0091011e0248a5904f22fec06b8b91149231bc5258d7b17c62e1c5238c0f182217fc5268049073e2944248835708b22f343678c810bf21db452c835d06a2011c02b83990a56014c0ac80f901f6180c300802708ae1b7c05783ff149502be1fa81a5032e068c01d8a7303162cbc0668cfb03ae104437a8ce9145628b450280dd015e14fc40d83e4815f0a440b3841f03fe15f40f240ad800a31cc1ce40a196d2321a02bc95f17a21b7c4f487d70b3e1a6c34c869111f220c2023cbfb01ae2e445248c6f149635ec5f18b87181e30445268049179a03e4528802708ae116402381771889011e523839f073215ec523876d148e14ac4018a4917f6035c63786cf1902014c525815917c62e4436f803b14e6103441280cd019e065c21581a319f630540c587f719d223ec4778411052203744e785b102ce1c2c02381ff03c9012602480d717f61b7c52c835d06d2295c4a8899c80932e4404b836914b100de34a867d190232540e940278dbe043452c835d14ae02bc52c835114aa0d7452b80490dbe009c06b84b117f62f945288a4d09223724622402780922e446bd8a5119f633a45258057006e2e4452c815f073e0d4452a835d14ae200c22c835718de1b7c5268cb90922330c0568a591496057c1cf800d18de10340138427034e320436786150e8233bc66c80a119a102b65498a01015229245fc8789081a0fd421380ad0316065c64086cf0c2a02d40688a450e822f941cc8cef182a0b1c66c88f714f63342057c951012e2e4406b899d17f502b66378a4b015e02b42b340d19492292c30a80b50e822f946778c1519b223ec2b88cd08143295c3178a45147212442278c4515d205242a18ced01a62d1a02bca591496057c1a88a5506ba295c4018c6f0dbe291c69b858301a22e4452c8a4b02be200c22c840d07ea0284525840d004a291c2c18d3717c62e440af835114aa0d7452b824508ae0d5c63786df149a32e4248876d182a330c47d8a2b145a07840258bfb179a28843678c1101ea03dc64081a5069a065c0d1818d165e31143fa852b139e283c2088a530e1608f402b81e48143028452640d1949a12443b68c1511de23ec539805319023114367852b139e2f3428a85bf17f502865b88cb91985015e050839a80971b7c5238583149a305447d88ef0eda0d4452a835d14ae124469b8c450a56273c2df8578809301241ae8a58809304340248bf901ae2e4404b8d7b18de292406882451496294467d8ce901b6292452b804b022a049c37e816b00ae0aec2168a588097295c5248bf901ae2e4469b82a31972330c5268a4b02b20d5c63786df00962934525815914a234dc01b8a4914ae0d5c36f86fd0aa6287c0b58b93178e02a4392893308aa08d43518168809733440a38cd919de33946578c2b1b62074449a8107073628840258be5035223ac213869114b20d4469a8a5485471b7c4ce40db99021b3c30a80b5192632545f280db149215d43c48021094624cc4d940db99da29441cf8a5706ae29641a88a550dbe1f4c52684911b92036204bc0db0ec9015643489088093295c068810d1496012452c835101762952024ca4f12a201245278cfb19d232e4526810d12a23344068809718de292c36f8005056a2e446bd8cc319b22b5467786cf19ca339c51a8c8100aa29446378a4b16b202a45238be3182a1b045c38a2d145627a43ed8bfb0d0e309202ac15919a2293c6378a4b198633640f08ad505461bf40b5805514e5012602482b5172101265278cfb19d232e4526895119a2295c04b8a4b1af6330c66c814703c22b546778ce5195e30ac0e8839b009203dc6378a4b056a1b3c6408159035e) (ReplayFast.packedGroup 6 0x34f44cb40978fb627a45e9404791ae37da022c7db1691007652b825107722a7a00ac93d114e2bb4063400d911a224c6308da28007293452c800d00062fe406b8b911af6292452887891a6e31bc00a8a4f015e2f746158caf1a7203745108be50aea176a00ac003149229442c789d2801b000c5fc80d7172231bc525800d149235ec69b801b003a041c5108be51aae18543678c8105ba29440668a4f039e05aa001c00d18de292c36f804714ae025c5fd80d7172235ec5288045036618542c38583000629340228a4b012e2fec06b8b911af6294463781b30c2a161c3c18a5902b6160c00680d08007293c66880af042233946738c2b0cda293465c8cfb182a1ce40ea81fd198633a45178a2b145a336452c80b502b6351c5f1801513d20434001804d035e03b401e8b5d01c21f143e880da821b27a40578ce5149e339c0fe8a4d18560e6c06e800509f61a1c51d40db927a266a068ca5901b60342022c09717f6035c5c88d7b14a232040938c6f0d9e2f3454b804514b2160c526810d0eda292c006816514aa036c087416794ae287c689872082cb025c5fd80d7172235ec0238c810176049a087ca59080a2edc0ba40dd949e37340574097812e29340878be509622e4465c8cc31bca35ec5288789019a291c0238a57001a31bc52586df14b21eac4e0800112662f6464081270d9e18bc50f85530c2a2f1c51c8a450e4e27d417187d310f222f41988a91169a28bc359409794b2043c5f284b1172235ec5268cb9198637940668a51148e00345258197008e295c5268a510b1e1e240068a4b0dbe059c5ba80dd02ca025a0b3ca5702ce04ac6a386fc832f049c640816b82b61e242c784f1009210340218c55032e2cb406e4165943e1b645a941598a0627a4328816912f5025e5fa850313d205a45a64015819a05940ac8015012d043e0238a570dbe043c0238a570dbe073c4ce410f821e07344ce4169926e1f5c6228830825727a4437410f821e1e440068a4b0dbe293452888eb0aea195452c84f101a1043e0238a57001a292c36f8a4f039e07345268a5102d2293c5288575149a1db40e681cf008e295c0068a4b0dbe1e2447580dd0caa29640878b0b0be210b46408127094e04ac1ca410f8dbe2944526876d0aea1e2447580dd126e1f6c08741699af62e44258838917c629640b4812b138105a65288a4d0eda15d43c480dd02cd025604a8a5882cf1f6c49d810e82b3296421685f0825700046e4897a824f29346378a4b17221b3c05787410c29043e56c8803177502562788126808f02545288a4d008e31bc52586df0caa0e245c88d7b015e1d0430a86cf1902056c52c40b598de288469980f70ee902560238c6f149602545f184b1172235ec05a809514a21b7c0238a470caa23ac52640b597f62f343678c8102b6296204ac095008e003452586df152e29640af815b14a219543c1812b0d6605645fd850312fe02d45c88389149902d667d8ce9001a025c08780b505b1056606b8b911af601141018a4c829312c4367412b949629443c186550dbe2dd45da8aeb162e163c5f28b9117f631dc6bd4095808e31bc525809517f6035c5c88d7b14a219540cf8c810d9e2f3430a8a97008a29343a08203015d0256023800d14961b7c52c83eb15420fb45db809511d6293204ac149008e292c52c815b14a200341f683eb15422edc640815f012a31bc36f8a4717ca12c45c886cf1af6025c30a8a4d0e8202bc49b8503084e19bc3c4812b0fee31ec0ac8a52825704ac43d84d7020a18dc5a78a528257154c49b842710de140c2938145130a1a045d887cf0e4e1f8c676848b0255056611b8b38825704ac1d64149808e1b7c5288a4d02922e4432a8388829333ec67482d91af6011c0a48a97149a0034528865514961b7c52c84231616056c5508d23180a37a20a4ca4d19f633a45288c6f14961b7c5238be309622e446bd82d90caa23ac5fd8b871822303c07a80f70bfe373410180ae808f011c52641478aa602fe49d85dc808f02fc06b8bfb09622f94528876d0aea1b7c0238b750f75011e05f8047001a1b7c093ca5109622f9406b8bfb177623aa023c047149e07340e784f114b1045612287e6808f011c52840cf94b210346af4047817e035c5fd8791162e12c45f28047001a31bc2218a4b021a2964067840d01a2357c06d8c8103a5033e3c889370a06260466d8a590f220f040688803106a0b5441840bf972229446bd8c6f017e32043678615149a033c5fd8bcd152e01145258741015e003452c80db0f06160c068410d8f062dd405640dd8dbe2dd43af40d194b210341f98b7516e5033e5c88a511af631bc05f8c810d9e18545258a4d0e8202bc0668047001a037406880ce81bb296406d8a5914960374517840d07e503762c787830dbe23c40568bf5148e03745ac800116d2138449c8c071bb2294a06ec75f040a2fd42818d4f192603743fb8c45154a103457d8a5281bb157c1888b4c81b709dc13c809681a3296413d827d012d033e52c8423009103360078017012d02fe0068a4b14b210940248a5904f22e4452c8277012d02b62c18b728097160c60a4047808e012c52c8277015902d624481df075500de6378443006d02b663784430dbe025c5268037972200dc1c4404b884e0034525804994b210341fb4047884e00345258a5904f2296420683f68077)) (q (ReplayFast.packedGroup 6 0x2d4416a8b7f07da37f4658861717ba30fa0cdca510ca6323a022ca51131225344a583e7008a1e3c4348b69188a25ec5298a4d125e1404226894b129a2d2c0cd898713162f4c52c83570e2e2c7c5ba8901124a2044139884d081a292a3b2ce4910ce380c55587648f23034c3d7477396ea02aa1f1c3e313e91d965cb877287cf296c4c4898d149a252c4a6898706ae011443d886910f22da452983e7073e2d8c3b2478f90f201123bac92f10f223f23b9cb5116fe0b521f2c92f07c91d9636f89510ec91ade35b8a588ecb294438aca4f0f061c5235bc40d0d6d17c64018273125e07ba226c9e90fb620f2218c4251399068e66c86b480c30184660409594aa296452d8351082a11c41218bed177a3564170815f082500de2f88a2f14b633ec04a87651902002c5258c6f088632243b98761193a31f45fd8a39148a1d040a48be5089a068c3c48a5904e6184452b86d50c5e00dc218844b02ce2952226ccd110c6113468b8cdd197206723b9ccfb0d9e32e40cf4765812a17c45178bd11495035e06b8c9d18fa1d642b547618b12322463e8c6f0ad5147628e8a528ebb19f4637451d8f82283c28e89a2833f217c0cf45b78d721b1c43085790b6d1ce635c86c710c22bbc2db41618b120582399cdbb18fd1cbe6dd8c9e8e3736ec44c47119b72327a006cb0500191c2e5828da48def288c00646f394463692259ccf109651ba66788ce88db3276c66346cf93b63322005c9db001506760ce8cc68d8f067466446b9833a002a351ca210e211a1e51087728cfb288466244b189621bca33dc4b10dd1035e06b86f2866b1f2c1cc41a5834a2962145c28905150ad636d8334821f043c52d417b856a29620b4c17b02d10ff613983fc8cf335c452c45658aca2932336ca2f1b7d196e6228d9c89831b6c6cc44a5898212922a6c54d14a1112e2258a58815b02b452846598eda196a30aca0b0ec1181e0cc8c748c0736a452b427d84fa291a300c16514b517ee49988528aff258c52c42e790d60b9a2b3c7f90afd0aee36c886c83f306040fc4095812a33ec6378443033a159c664844d1a2e32e452140958be228bc2d88d8315e21fdc5c880d705762fec43d88f50bf62e4406b8bfb0a061e242588be518de110c52c8a4b081a296c16c8c811912327451c860114b60d7426380671b360252300ca4f0daa260401b8cde8bf71bf452b42bb81ae12c45fd8be512360aea2f8c5f117ca12c45c885f117ca12c4374819d199233ec2b3844d1a2e32e4521458599f612c4374819d14922fec54b8b910ace113468b8585144231ba2f8c5830b62360c4978b248b9b2da449c45bf8ff621dc3da419f90c2067a2dbcd170899067e0cf844c8b6316c467d856e8b6331bc221819d0016218465c8cc68b13035c37445859992331462d457b86ba29da2bcca4f199e1e5c66e4571847e1cba2b3c00b199221822b0ca4917f62a5c0b0401d94ae0d2400e428d851a360a2acc7830c0d148632885208a9b19443a845218f12148224bc5ef092d14fe6cb8d9f0755149e48d858311fd14663388c62834b10340d245118ac6299c4ef883a8517134c1458a0289e7100c5e08b4289d719544db8a4a897f201440c8636894f07bc5044497897e2bd2245c24316c111665258a55023e055c5de8ae7031d115e07a80f70eea1b0222ac11f031d10e60d584e885fb27a417e4437848a019221aca5112f623aa218cce3053d10ae4018904883f0d541fd8979084e076a20cc9330c6d0cbe525823d081a0cba0f0c1e114b5103e3ae8af10ba90ffe213842310750fb66ea88670861041e52484fd0f12270a038c15d07a2024408f8071024a041c2078803149a283c3ed82a710d224bc4ae8b4b04e618dc055891312161d245178427107607bc1a180650502117c20c89dd08722194542852d07cd041e5268a0f092e1904122840d10d224bc5a5874900c901c6092811f149a283c153840d1b0632e442f811b00f602440ae863b07a23824434892f12ba2d2c75283f319f62dd46df80ab0f5e250c63d8a4717ca14b436e8929149e3344021877909621bd45248bfb09d2041c3748b91040a2cb46378b87033a332452180c116aa309c430888b1a2e01f40388ce91446374c0f384891c92360c72d8e7b0d710fae0a28d9083df07bc41843e58fee13321ecc35707e10ee652786d50f0a25921d6cc93192a355c3638cd2875723a46884389949a1bdc37a876f0a350ce66888c8318c2203219ac65117dd0cc652b82530bf5052e52485890a9a052a188ca1f18350b8e28b851913d213ec4b742d994b2056c6af42d59c92393c5588a2f16290b1e18c831317510aee49b85cc856b0d4c4db42a3948e160c21d427d93b216da13ac6df11d62932128c8b915ed08d6138864c8447123c2da41ff9822303c07a871b181107f605483c483f306645f441e594b209cc30841e186ba2c7a0efc9e50f1e28b44f541d796a22c420eac789145a28644f3893e83a3293c24486588353294c0d48064828f140c3c88146817f140c05f41a9848a190a0d3c7fd16c906964bb83f4834729443b68a4c833f290c68b4197948e160c64c40d9949a283c06c416b96ea240a0b2c46315921182093ca5917a22b245ec410f92a21442086c41b0842299206ecd490ee5036e6e78a4a81b3293436e899e81a31f6406c40cd87b210f205ac32704e2) (q (ReplayFast.packedGroup 6 0x4e528858f191d003e52c8013001e05740bd438b949610140d5438994b210b4359437f9b161bca1bcc35107f90dbe5ba88fc86cb29544a587f486a71d543a988fc867b003c4a88118866f36343824295838e34020c6cddb1bba32c46ea89111b05026e04d809903190a16492890484a71a1c3d180f51a11093673589c51cd9092626482210e3508ce0e48c6e845332043b042278ab61ccc110cc611b3d03a6524808d00b213a405280e8843b100c61a8aaf124a34a210dc39506a62efa10cc40303c5079e15e857083c70af411f829483a3295c3f98603137907262588c9d18fa1d640a441b590ba03620b8c38b0a6d05be65c8a4d18161ba43cb8cd10f450536596814c825f24bc2534129891e12243f840d996fe36546fe40b594922fe42f386d2810b327455a80d680d31e8c55a8686808b2934002c045000a0d5c58d8a4a808b01140428219043a00141298a591316261c1ab8a5100d202d406c8a2b145a292c35981290fee146c497883a825310443b387f7043208744978545071205c41ff40d9816a1fdc022808504361dd205aca4b04a6365c6c18cfb01b22634528898706ae01a40028bbb172a2fec2c48c810ec20fb468b8c230e721bdc52d8a4f0912334402280850442086410e83a3099a382473d8a590d66197435b840d074e00441f9816f1b0633ec5288a5b152e02d45298dd30b7200c45298a0f1ba6365c7528a5b048a0414119836f151a06d422e8e4917ca08a463780031972362c3438d9f066e1ccc6ed8df111422e3c3b28129003e32bc61f812f097505be0b784d712ad05be5cc8a52825f348465841299b2e071c604849f196101a667d80d9008a021410d894b02de296c5ba8ca517ca19ec6408c8914a208743dd8c6f029231f41f68d170e72292c2668a47152e1d9c1298221092a0de44928cd1149e0e8c0028d971c1239ec52c8ea5131626244c38de718f2197c4978545195a2fec30e87a71b06265c20680430dee308c14985b9179601a405a897714a608e43c68c8b119a392444d8a3902522a5c51083cf19d104a66558b8f093e362c2ad8cb10a7e37bc0e84069808a0214110821b092a249410e87bb040a13344a5816f194a29445258a47125e1e9c021875714b210340028997067a32b43b3837914b60364527848906ae012459f8b2d013e106c1d483810f3a2d5403e806914a608341438071039204bc09441d19bba2c020daca53141e1f9206cc0450aa20216129898b130e35744b4400594b200145298085149e296c06c8b7503c207340e784f082e328142b140d99316094c4c38803129625345288b4b0eea35744b4408584a601144c589870aa235744b44081949e25440f14005800a296413b8279100625344a5892f010a02043b940859316094c4c3804506ae043c52785511aba25a2040cb4b14a10016129804514b6262c4c380050912293c2a88d5d12d100164c3898b008a094c52c827904ee05c443d880314b6262432f892f0be2321423f82291106220445587731226001436f895112d6293a002ca591572296c00282d9149500161ab846513120114129865f045229644c3898b0be224bc45588cd11920d9413b8279099a023c52d898d129a35744b483a317ce29441ca8a4f03a228b40a084a10d76079c3568655036a086410e8a59157209dc1f88aff024a0dfc06c8a4d0aca1bd4113872b0eda0814525802900860a143ab818b0102128c04286a7049a13ec12480050e7906d652c842502c505c610d8969036a05c21b2c92f1006094c022898b131225344c38bd301a60d94442865e86cb25344b480d3043624bc482425384a6292c0f28a5a84a711041298969073e296c022808f078a261c4a6898d099a252c5288b4b0bf61c3c2508793072a2dd41b2894314a5135628084d5102211322fdcb7511e21b7c3868a5b14a2023c0f186530a021a92220ca5b078a094c4b4894b129a29445a58b75099a011404781cf0882262c4c38a5916ea29442c682731696194c622892f0a0223fc5258925081a2132220ca470882250c529458d8c36149a1f3cbd914950f16527825312d22dd45998a510daa2932137c04906ca25da129c0450f6a296c52c8045011e0e8c10e894b129a29445a58b750b1a0f142fd84a10eb609bc1108219099a26344c383570e1e1e4c1f3845b149a1dbc3b68a47149627043c582530fc609145ec836514a6283c58e8643115e0cf414388fd105e1aaa1f3c35714b6296402284cd16ea252c4a68a5116960e8c10e82210b1a023c1e284a10e1e1e4c4c38989131a262c3cd878b0eb609bc49781e316ea23f40b588c506f20cf441786ab050e294c1b2839507cd1ed62a88a4e850f233435d82868f37296452d808f074608745288b4b16ea0f142fd842307ee10345254793839a07422fdc4a114a21eac3c18a4f161607422c6c0450442252c4a68a5116962dd42c68803125e23f22c6ca5914a2108c1ab8b77149513364c58989149213342fd8968899b2924266894b129a16345ba819b14991336524804515ca261c4c58a5914921e4c4a68357099a09cc698467f92a22c7a266c16f188a19fa1c4c92f149a1fdc26685730c320e223c9c423126e2f4a1f6c6c715dd0f9e0af8a4a85ab16240ce8e491baa334406b867d0d0e2bbc66c86e91a2e16ec6c5855b1b3e37bc68888a11bb62e3c6858deb172e) (ReplayFast.packedGroup 6 0x29243c0888f06f61fc2355cde703ad1a6e2c1803b054e321c51786f314a50d6e52b80071a7507fe1ad8a548347293c6678797034500ce22181c907da345c6cb8bfb14921ae436388610ade075c019844103fe12e22fbcd9717f629246cf8dc51a2207fc34342a3948e245415144b19aca17dc25846898486168233cc833163220da004c78713ca0022026c04d086119166258d8a8c47002c4308cb90db10b664bd8750849b22c4126847b05b118866c18a688c2b01fc42c4605945e357a301cdab157a0b5c1408d448bff161c2c18c148817211c4228d5b13910c4651583108657102c195422f9ba608bc68f80328be3188c3dd45458daa1e144a343638f960d8a294c271064e13c46ec83948a4b13c4621451989fe34ba08cc3950c9a046c08c41f183e2134a110c71104421cba27fcc110bfe303a1b3c8b1049a299a0ebc00d08ca16e40eb413586ce04d2232cd970b760db222fca4b064e06aa1d5cd8d1b3e0eaa1f5c4ad10290ee63b3877c83f3339c0fc8ce48047008c0108c12830305f40c08d1e8743064c0cc8d1e8037006400d8c1286db156c256822686c7009c52d43558d563632013c5031496009c1aa8a47039a073c5248a59197e1934301435594b2292c0ad8a4f0d4e02ea188c9190c290c1e2a285290a4906ae02181ab0486146216cce6b1cda22c456889c50bd108d65cb8ea513f104060808a46837306140be8616804f13ec0138a5906aa25740dc858f046a0d5c1ae88690fb61c3c2e1861312be0db41ce86211af21fbc41589df142a1a24402847f05b2143211ac02706aa1fa40dc8311148e08d452542d98e6a191211aca4f10d22b6c27f858f12ba29645078043081a056c6a382d91b962b2c11a85c312521f6c387895f12d204a46bc846519160c1c1be828e8373292c1aa8027148e292452c8cbf12ba06e432683a3081106e63f48d83004e06e46cb8be50cf60c44523856117f602144978cfb06aa21a43c68de7149218ec2828d470c6e249452c8c5504ee38240ad840d07f20b6472d8a4700863a945278e7b17ca19ec032845f0502374c6d58d41006639243398679071608fc5ac807707350c4618880ba8373296413981b886ab296452b86a718010c4652c86a702b6292a17dc67d18dd00a61808028804f13ec01341558fb617c2013ca4b14a6291c52c840d02b61a9c40880270a0629241388cbf0c9a372c3ed82230d362c82013c7e9036637545298a47006e360c5f2867b149e1e5c0aa8a5902b62f442068811077213fc56d895f004d05565248bfb0ac22a5c64e8cb919f61b1c5218cc3101a345c55d8c3f0dee362c1138705067216e46ed8a4714b232fc0ad86a7081a39ec7528e0902aa0d4440c8dcb07d5009e527878506c61b543ed8a1f0aa6009c68a831111a60bec1aa88031b8227fc515860486ab0e841aa485380860c9c1218c43156e318a408ca5914ae1a9c0ad8a4a8fd329641538a4b148e204452985050fd20da41b58503149209c45ac892b0c991fa63f48a570fb6294c1118853084e1a6c590485382b60fc240cc5ad0cee135a408ca4f0fd202ea406cccf0d0e31ba3c7ca1f0aa21e3a2a1cb690a8518164ef8604900b21a420c47e994961fa452c47f98b261dd23f4c15b0d4d1f8e03589ca8faf001c3e347d190d22caa3e5c0070f8f29643e0c9670d4d1ed60f9821e8a87150c1cc479b9ac605ba3c9c3391bb51dce64480848ecb293c50f89928ec3396c52b863b1bce162435c86c710c215bc44a85b911362e3c46a84b90cfa316c68b8c230ab637bc7008b9716a2398c7398aad0d9639bc7308e4f16fe37f46f58ddb1a22367c6c580bb08811d6e394828284bf097c6b44759884e10b441d473784e22702379c87b17d91106668844080e301c408c437998020de2259c58907da12cc0d98a4a80670fb439c8d1700650e861d083f48813140420446ab8d5630fa0dcc6f314b1001e003858319e606e43ff8c1f0d261a7c3b6840e846b21a452b89290e1e170c4b48d7912e5001e349876d0d3e001c52786d5081d06de65f8234800f160c34f876d125e001c51788c30ebe06dc36d8b690e6d001e525892f14a6160c52b869f0eda1a6c34485010d2627a427d84450baa28b451586db0dba02545b48c4512d231cc48284a915d20d3400387428e6f1b7462283528967340425940078e6e001a1bdc37b19451d4e09b83868877208c21d473d9a221cba396c9910e5914de56f85368967334466c86ab09651cae121847100e51c7e529832700f20c22242c5bb0909089e6c582268e1f13fc27044419a021102386cd011ac51bd618d81c683b31c1419c41bb83b206ea379c42d1a49089e38582268d5732e43d146a794b20d7438f41cb94b20d440e54197808630f40cb421b94aa090c587821a8c3f0d5c62a435b86b62ef20ddc1bb0a0d180e2788c548b4b169473d861e8bfb266456483f68613294c1218471061117ee07b8d2e8b8f292404580eb0b8d17d63438c3f1b0632c454484ba8b8b0d441ae8cf514a915c60af8a4a8a7f32c46158caf182514de6e18c40899b142432f40d981b2393a258c5f516f617f44da44a390f62ee2242c7990ab5110666c816e83af37bc44e8e01171e2e5c0eb43ff90d217121fec87b1b0d0f3e242848114c90f163ee85728537090c14d401d94ae108c00e43a9854a03820bdc7d703dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c09f80050b7e12445a5801701be24cc335854f145e26ac529861b0f121924306812d07122c2c11187db089a343428b418b897e20743b1413f81be001405980170c1a033c2df84911696296c525813f175a0da41b5864d0e6e0e8c4d58a5281bf001405980170c1a033c2df84911696296c5258a49175a016409f836906d6193439b8b590746294c06f8869127a1eb209fc0050166005c3068a2f036d04b61ae81b0819f001405985bf09222d2c52d8a4b02b6293c2d78d070e2e1b543c18a1f12f60e642a586cd175e17cc1ce895f0f7a1f4c30784450baa28bc37886ed0c66112c32040b38166292c0938a5a8167295c2128a4b0366001449782a70fee294c067858f01522bc42ca858314922fec52d8be5152e05841ae8585193a39ec096814309121cfc291821104e204843ee8573108e102c6ad813f0fee24bc52b835d084a148c3ee8573108a033473681430912048452482110e7e2fec2c486c719f60a9c6ea8e5d02b606cc1888e090d3a1a2c4f6851b1d4a222428b83d70862193c1cd80531c9202cc57f8395197200046618a43183e379c68b81d718de17fc3cd413f9062141412d412d800a0a9c067858f1496160c52485930fee04fc52d80a9149e1b540df8a5706ba294c212815b0d4e010c2068377093a126c0c581950259033e00287f7125e033c3fc813f14b60b1c52b835d084a148c22287dd0d3e1a842ab42c7800a033c3fb87f9027e32cc52740cf94ae292c0ad8a2f019e296a12dc5c7086108f645a88b70e2908be2c780a90ed5077e26b871e836f296425541b194b228bc255415799f62aea08cc9111009005e52d8a2f002d036e2a1839c8103285c4eb4005800a2962013c059149e084452b8027149e050c5eb40279a1e293c52b8027028612242198157039a1f8a013ca5712820cc41ca400594b6292c093800514ae292c1ae8027197e1094040800514ae292c0ad840d0c0a0d7403887f9027e036a040ca4f02861224090808104ee2c6a040ca4f042212240a1815b084a02044a8808b011a1f8c08c8a8a827f25ec34986950abd04b65298121047a0b1c22484510615046e529832704ee103402184f116b2046c03c80c881b7001452b8a4b02b61034302812d0daa1b1424d892f00860d74013842501b60f4409f8cb30f062ccc0df81ad01522da40c5866d036206dc6a840db9496001452b842506ba2b0413b815b081a181409686d50d8a126c038892f0086009c65f839516b21e0c0df81ad081e027c06d818b023606c40ca88690c6e249433081b7946603c41e78120825b001452b8a4b02b6033a08dc04314a60c9c5e784d700f22fdc59b828f025a0c3a019c7010e0622ea013ca5b1492163c499800514ae0d74525807102b6103430288fd10ee1dd44bd8012802f1f5c013400594b600140938a4a800b296c525815b081a00cc5298017000a0d7430280710ff2046c24881b7143e1b543ed892f0f0618bc59989e9134e0cd40f789af0e4106de65f835d00e20c9c02187db125e293c0a18489042214a40e6806b06c2025c2b98b69073219c431f89f68237296c525801706ba01c43ed892f15b22922038c8031635005e05d84910066294c6ea8a4b036631bc4978d971d4a296c6c185b11c12293c0388a97197e06dc2948cfb002e0cf43398cb91bce046c72481df02b61f6c4978a5b145e0d8c25b87b907e1077e0ef8a4b081a010c0ad880310021ffc22783f7183e17c20efc1df125e025a0efcb69115a2bb46db8bfb17ca161c5e780d70966304c73d86f7184613243b08d9305a901c6525815b081a1f6c4978a5b1492077c0388ac915b2163c021880310021ffc1fb8c1f0be101c652484910066294c52587db125e296c1b18ad91492163c206804302b61f6c4978803100231140388b39188617444cc861f16d215042a78a0b048a32a441985d9186d077e52484910066294c52580430fb624bc52d8a2f14560d8c56c80719492163c206815b0fb624bc4018c450ba2266430f854f10662be442a88510de500ce525840d02b624bc52d886912ba00cc212835d09222d2c3a440338176396c4ae878d10d231bc2218a4b02b606cc4978ea514b618ec6c185b11c12293c01987af17ca07243638aef00e2374c0ef8cbf19f6345c24882f915362d2c73d83a312521dd42c3880308822d3c4a28e490d55077e4348a0f149610340ad87db125e296c524858f03be24a46e0895b12062d3c36d894d0c26242c4898245045e2b243a48949084e168c2cf87f504b60e046bb8b3e845f29242c787db125e296c1b18d2b13321fd4447883280e321a45078a4b125e296c0388a490b1e077c4948dc112b6240c43e8c430db62534309890b12261fd44a485a28067293c72d878d149610340ad87db125e3a9452d863b1c122bc45178e7b06c61c145248cbf19f601c46e9870f14b6292c5278705149201c46e98cfb18de2fec06b815b145e0d8c73d8af11cb61e34507840d0fb624bc6cb8ea50c7638241178cf310622f940198dca8e1f12dc679883117ca00cc6e544b7896e351a019c03306a23922019cd8318de292c0d98de7006501c665f81b700e214a2382c95d125e124404b84e0845f253473d8e5b0f1a21a46378443149610340ad863b1b06382440188ef1a5620944cc8e4900ca35e41228de7045d0be662282f9128501c60e680708de7) (ReplayFast.packedGroup 6 0x295452c80170806295c1a48425125e29244348a5b0e7e01b43d7805d149619cc2bf802b00e213c43278637122e01da036ca2f0f8d009e52c800514aa295c1a48017054e0f9c6cb8403006e360c7048e7b17f616243c68e4b149e333c36a8a5b149631bc0d9815b01ae32e430286c71486330c67d85ff03462aec3d184851846362c6e28249044222745c78a25004d01764978a59002e21a429e805c80b32f3c0d540279c96295452b8e5d077a146a010ca55082a05c200bc00514aa005c1878a58802f2964525815b002e294c0028a5510a60254010893910f221dc4bd80128043009c5258a53000a295400b8a4914b2056c202842d175a025413f802110a6296c339806c804301640108a5a80b3005c5258a5902b6001452a838b004e03a4524842d042201644e6813d0f5627c2036c4711492084403e8b57045e01b2039cddb08162e3c6f5840f172e311c46e852307b239b404489bf07723654259406d814e2d6447f84d704762cd2013c02714f2005c5248059004e292c0028a5514b629640ad840507162eb4216827f012a008427489f100e601b40548717011e0abc073406d8032292452d800514aa292c52988530a4e0be423888ff124a007c0528b7d00d901ce52c8017000a29545258a5b080a29245d6802113e209ec0ad838b09d2294c2388059004e0e6c22c8d5b16b20a74073808f0e2d008652a8a5308e2292c010808708b2135a036ca5300fa292c202815b14920164039830d047601b418e83151382047c0c78ba9066608540704095945e26da043ca5314aa09040ca4017800a29545298a4b0226009c37e8c6f08862fec06b86c71492001452a8a531496044c52c80270fb624bc6cb81b31baa392c52d80170ce609c47048cfb0a4a379c3b4869b1972161c6618a430f36067c68b84650b760034264840b171e0254517811b0ae5005e00b8027149e287c36a800514aa292c52c815b080a1f6c4978a2b145a28bc5ff8dcb07f21d640f783e30d99005e0138a590fb624bc2b98a5b000a2954525840502b624bc52980170b06149c47f8b7908be24941954017800a29545298a5b08e22924525815b071610140438a4f0daa009c3c18016810f021c621411b9cf6296442388451ab60f4c0668a27172e10c41ec808907721b947398c471cb613c42bf411390061fdc62140878d12046c08f841680c7219c5c784be804f001452a8a57004e0d2452c402794b6009c499858f14ae292c529800514aa018c01e81af14b210940ad8405032218145968545149e1d2443d8bc51b0d018e525800514a6295c52d8a5508e2009c499858f14b210940ad84050c6a01f43a4887b0611009e52b800514aa009c1a48a58803f007c6de405d81521d22029c01f004235ca013ca4914ae292c529800514aa296c2388053086629640ad840505f22eb401380191ab600f40d7845905920b2c0d684d7079e15842e7860116b2270424e805d076a018c1d9402794a6295c0028a551496292452d805314b210142388635175a009c429815b0c0a10cc13f85270b3210e464d892f0ff235cc43b811314ae29240ad84050c0a10cc13f892f1ae621ec2b0887705f20c8c49288ff01522d2c1e889c11436021c3e6820f042a2a041da82af05660ecc22989a482272fdc054868480a7001452a8a5314b611c45258a59080a077c52d8a57149629640ad800514aa10143028a53193610944978d970b3231bc5fd80d714922a5c1de8e5d0366375472587690fee39ec1fb8e0900762f942c38cfb0362161417d8d17112a16e41aa8143091200ac08981390aae014c1fe41df98861a241218277177e077c1ca4355949e333c55d879706aa119468e8ddb0f8512de20c8a6b0dca0ee425b808880a7292410881cd12a22d6402985c685f716243638c5b05f512fe5cb84be8b630ee404444c587b213122cfc3b902a5158613d8a748aaf10143028d728a83333c66c8a4f0f2e292454b8bfb1ade32e403445379bce148e2058deb171e103c291430994a60c9c184416181ae2ad40b0452391aa2e5c67042359136289c5c78234898b13140a9451b88623382262c6e5077112fe6278e4b14aa106453586e50772054c25bc473096b237421883bd1cb512ce5c086e51c9e29aa255ce4f083112166cb8895095a1bda1edcdfd07b5112626288d888632d4446c441996a23992207cdf11c05102e6f7889e88131ae4430400b801621821eccea511c90f2e752882687733a9441040e58ed603921c4c3570b890346068839885b30b645284363884e17f2143c8c9050d0cf636a83b88663056c563432b8e56294a187c35114b50ad63c482b482d305dc0b442f989360caa16ac40f14a10b1e5668a58853706c4351425b99c60f62128c1830c0d075e671898e836f121423241b1839219f2072c0e50b8e24f4601408597f616242b0808519862aec6c58d9f149e287c36a8d1103020e844fa86cc832b1d4c547416182c232720c5c5b9113904fe20a829a819f0f2c4e3885d0a6d02ce17f8a308057056c108802a802f293c50f87651b11001652c80050166005c0678a4b024e296a096ca4f0daa1d6a06fc19b0b99033e2df860d0fee1fe42044017800a02cc2df84911696296c525815b062228b451780170c1a112c09680df12661e2409f866b096a153c30d8995019e0d5c128818b0831033e52580b314b6)) (q (ReplayFast.packedGroup 6 0x4fe5fd813f190231bc5258be3148e0ecc27f8322876b338c10143b398de2fec5f18c81027e06b4404438b94a2080c2be897a8013089c14e8ddb00110de600387b886c7108c6f140d799a22f8c63781c9198633645278a4b1816015c06b84b9030617ea0d6cbfb1492355c0d6430d97c60c34523435b8ab6089c01183a119da11021aac67b03921b1c0d88c5b1a2e089c2ad822118950c3606c830d0f350c266688be30392291c5fc8a6d03620c22199c1b119b10cc62208a6884bb2e0465a82bc84231b54392862714dd050e12e8a5880d7293c031c4eb02e9013624482110286109403587df02420134031430f94a61c4c1874323987e1d0424f40d98f361d0463780d8804f3754013431f8302185a18eca4f0a961c9c38c431988d612040b24317943e18bc3c18720862b27a43ed8c730c4a0d5c1118ca08627379c11a430f941a1f82186cc11181e03d42fc8d088613336402b42fb855e2e5a169c46b09061802056ca510f0602b2165ca470a5615a2004ca271bd62e5c2678b811a5a23741ec808907721b9473980090593058472442bd90ce3602157cd55081d0a766f3840a8533257417e4295884e31ca026c019009905c6527839915a618a414140d781ae330c5f18a4719b2302c37481f902e100ae5ba8e4b1cf600ac7048c4e84f709ec52c4281833a102213fc40304e608fc15e829880830b0c020427b88462fc212ec977012904fe6408be3149631bc0a482408083010409f40b597c602d45234259804635820a5ca4907ba052c0ac424198de068a110c023074233b210ac1c70da1083e290895a83f7160c67941df945e27ea0d9cd971a2e308c1b6855b181607e456f41af8756376a0d6c0f7092d04a60948460835728bc49785830f0606ac497858317061b8c370890115da21dc5b4897b192e16ac58441ab91e22bac3dd865116d20dbc0b58c450b4e2d9a05fcbfb0aea1e2405f41a397c6291c0d187a2817f15242ef80be834728e4343825303261b020cac2130a0d0026739863b001106466fb8df9062e0c7c086418f9b2e0fac25d418d8862237431d8e5c82e31b043434161877a2e2a0adcb8118ce0c8467f884e82af010c5c2413d8d9e2bba09cc4650ab62aec011829482370b0c61940e99bee37e4190831b11b6071c074411394922fec54b829a81d3370c1ea405d90d20172073c6451b3d017650f805c81b30a6c60540a790d2238a043c47b0739021643b851e80e721ec6c340718d960f2c2cf406d90d2299c3898a1705a501a61f189fe804f376c013406394ae050c244873f024231aa02ec7db125e231a02cc869025d00ce38882210ed22e32013cde71cba37ac2078b97188e237400484c4802f0c4c18c8a648013397452b8e731cea39ac7368a631cc20f3406c400594b6005c00489291266163c4348005145e0dbc3ff8801188a307c2a64005800a295452c835117fe292c202815b00120de437e8d5f14ad002652d80270fb624bc73d8bfb0b12292452c801710d2001452a83510012292c63781b302b6101433980d7071633ec70482a70d8e360c01b83e7197e010c2948cb9035a374c5218cc31a2e12142dc8033145e126c24e87af17ca161c3cd8d8b08ca365c6cf87db0f1a392c52a8de711362e3c5138b970056393c5c08deb1bb634442fb8abd05ae2b7c6098b8919a230b40fd848313d2287c30488d1076a32f2019ca4b0ce610140ad835114922ffc6e583f9082620c403280a5011a141411f84390b9100ae72584b714a900265fd858918de035c3638579149606cc0158e5b002e009c52788690fb624bc50f88c70f2e1b546678a59000a29541a88e7b14922a5c3c68e4b006e0f9c6cb8e09054e32e46c18cc3034633642428c2300b228bc3d785ff19f62f94034816f010a30fc6c58221049222745c780330ece1dbc031890b00ba36145cb8c4711ba0f6404483b90dca39cc00489b480c7292c52786d514b2001452a8351125e005c4348a9b092a18dc31687451006044c14189590de21bbc0d44033800a29547048e4b002e1e3452c835107ce00dc5fd858918de035c36385791972330c0d184851b2e0a9c6c18c23149606cc6678cd900b233ec52786d5145e17fc0b78d8b049221a43d78be5004e0214110815b071600ac72d87db125e287c73d8033113a2e3c6f3860900da18740398e6a806728bc525840502b6293c54d86370c5a200c1b187eb04ba09643a780330df501766cb818d0b5e347a02cca59000a29541a8801707ce365c1538d8317f6162463780d70d8e15e465c8cc30346308c01b84851c122924525815b0056293c3cb892f1cf62a5c3c68e4b17fe34ac1f881570b660d6c6c5824305022f941248d9f19f620346e98dab0e66344461f8ddb1b0a32c444e80628057005c0138a4f10d21f6c4978a1f118e1e5c6678a59000a29541a88e7b17f616245248a970f1a392c1de84250056382415387af1b062f9401b83e7080605846cb805d0d8e15e45258c6f02b615fc198804300e2161c0d88cb9093612740d686370a82068c0348cfb122e16ec6c5800d1b8a30fc1248221113a2e3c02c8ddb031a374c5e78c0880b336145cb843107b202241dc86e51ce610647278b810c0632c44338dd300b215ca036cde70c12289c30e8b971bb610c46f583d91702022472783b9083229ac372402b945e1f1a013c027000a) (ReplayFast.packedGroup 6 0x9246b3429989220a6225fc4bf0771059e0ed816688e72da41838a3e87ff24441ff443b9a5a10ea14ec73d08e60a72283cb97144e0abc074840889a733dc239840887fb1e346c241c9970203a465840b187fa07245fd80b117c9047608e8670843b29641398a4707ae14bc269821c871b0d4423885ad069621ec1c6812e832b24bc00487db148e07bc0ca852b1889099e1a88266891b294c24684e70fc90f9e139842307cd13264f081e8862f365c2dd8316898b1db45d042d7997233444f98d97149e293402b8a6905ad06ce68b81b285af33dc55e82d707422db412cc1af19ee096461f44bf87660f641648a5c876f374c0d78deb076d12ee6f5840f172e133c5c084491a5a0f2a25ccb9d07650f3e1dc84ab0765087e66b821e815f2f8c11980af03f206ea0d9c465079e06ca095caa502b204aa0a5c78313d2052a25bc3b30b61117e5c78b9708bd0b261648e4a8017002c259c2330d9d12b61fe86ce894b133c22fcc470862117a241cadf12f905be386816e88a7289c157878d08a50ede6e983b688af24c465643ed94a6253c26b8a53048629fc19584d287c31cec1f0428199720a02104cbe30cf608cc1f68d170e72003420b8c6e83772f8c1198cd1149e291c4f98c0b0dd230ac22b80dc832b06ec41982090329120629084e088f7294c5078c730a1509f613e8a46812f24bc04b43179b2e0c5418b84ad14d111666cb8cfd08b109f6396827c86970d2c58f441799022f8c0a48233088228e46408be3029208cc6688a4700ae110420b833288c30ce44fe82271bee37e419086f50881102619b879286630cc467b430d8f1a0c320bdc17b07390ede1db818502b50f566ef88e719b506be6cb81ae876f374c5298b81076e056e6cb815a856b283c2aa84e6852b10241ea8cb0836b311c46e839301120ee41d983d91cda298c0da8a5c80132934523829500122924528857516ea33e40cd86dd149215d415a804c85bb09cc0244295949a29442308a5905ba293c0048a4914b6295c523876d03c21b7c0e681cf09e20a52239c0230742371a230c0091492291c529846116ea2e92230ca5714a2291c526876d14a600245248bfd100620043ff8c1f05290f2e1d983cb0b61117e1d983cb0b3d116639e84ad0539114e6ea8cf6887f219c628433d9bce0cf221dc3b307710b7600482dd148d102e25284971b1a10fa1fec2290b121dca1f1ce7508e50f6673a88be879739cc1e543b39ce622fa1d5cd8d0e150e4e73d83d8871739ec40f43678992102a19ec71b08150ce62dc840a862f132444d43158e36226a186c71b113906c60d88c5a853f340462d429d86721cba0cec3391bb903660ce80d8852b0a7c528427f862a295a029c6d5062d006600c805284930ecc525423595c20ff2108cd7d14b506b613f8b5a8357287c10841a388460a5200fc019003d067e19e8a50833b08cc3ae40d789861212019cd17033e1212008c30100c9002652b8a5b001200440f28a4a804f296452a82670ae235b2008cd9714ae06b452c8a5b06ba06ac5278a5100122c7c36f81cd039e13c45238a4d0eda0a7c5f1867b1972067467d8cd11cf639745258c6f000610342bd86b307d6072409f801105be08dc4ab8aef0e7236341d58d6d1ab2379c1c98d17001a1c2c12480331c9239ac14e8e09046a2e3c3c68026809b2da4219400994ae06b452c8a5b06ba06ac5278a51149a291c5ba8583182a1b6c36e876d178a382467d84891cf639745f1867b149631bc02681c919021b1c57787390292345c06b8273084602f45bb858d03be10cc0098d8319aa37540398bfb0dee10f42dc8cb914aa379c18681a30011035e52b81ad14b2296c1ae81ab149e33ec5f1867b18de07243638aef1a2e2dd45238a510b0629343b68bc51496013464081490e72305436d86dd188a382473d8e5d1b2e12142c681df086623fc6c18dd510ee2da4039891d121e308c1ad85b912f6066c65c8a551c92230c5fd878b0efe035c1b381a31bb614da0d5ca511496296c52b81ab03ca293436a8783035a29641ae8a47015a080c5158a2d0caa2eec1f8880304f209dc213892f07161f542af857303de1a341f1867f050506ae52381ab14a110e64bb8048886724bc62288fc80e3237403843c1875a1e8c06741c392ee0f02038ce5d1ca2398473a81c300e110b65298a47122a21a42c18207168110965ba80ac835b29440d68a53148e07ec3ff838b149910665298a0f10e23232186ccb917c631bc0e48cc314960c3452644179a9e115a0d6c1ad14a10c4e018897707e106b65258a5714b6296452381ad14a6077c73d8a4d0eda2f8c119813d0c46365c3c68a4f1ba6397420b86df039a073c6f68cfb197213c42618485053e16e45fd80d7036e38244348565141e295472583bd0625105e52c840d14ae296c1ae8a4714a6077c5268535149e12242de84e703f61ebc48a88031a4606a20d6c1ad149507663db8ca4835b296c52b81e516ea294c52388690f5d068e6c581d917f633445278be3148e05240d181ad187e14641914415948e247c21d43eb94b210344bb82c6853f2964523829f0caa0fac5254413948e160461d44099b2e127c29f818e87fb29f43f243f790ce033e7358e6d14c6033a1f5c40d058d0f9e1af804887bb088424f43d59a9e34820d6c01b035a354a1e7cc2b18150ece20283810311))) (q (q (ReplayFast.packedGroup 6 0x295c52d835d0912292c193808b14a209c407e80350dbe1b6c36e8a31188a0c141808b3909e20fa41f78141026a048427480ff08fd00d60458a5714b609c407e835d09120c9c528803504ee09e427883e907de25440a0813514620484274830510b203fc3dd403594b6022c52b827101fa12741ae848905f2010c1938a5116721de42e8823706020bdc18189770c0221640e689510f762d6401a85830186031c5fb820101e20efc09d83b1029e04340fb849881ff02a42c180c681fb296c1ae8aa900ce0c042788b38816729446e0863c8117022c52c409b9bd6346425d863b0055022e529808b1492026c68c84b6813729440458a490136292c1398a530086174416280b310a6295424880fd0dba150207eca5114a6026c1398a4b0086174420680fd0caa0aa41fa40fd94a6026c525827300861744528808b14921e240598a5b05ea0bfc51581d51266163c162885314aa124416a88eb085e0e8c2a040d58ab633dc19e82af08bd0266525827300861744160840d064e04240ab85d701fa040c07f80d50c8e061c04c81ec885f0814528800514921e245258273008617441628b39046e09144298a55081a0c9c4bb81a51a7e2cb421383d7020210bc424859d0fa61fb4459860e85ff2944529809b04e6292c0458a490086174420680130caa0aa41fa42f5813609cc52980430ba20aa435941f38daa06ac0b3408b94a6026c1398a4b167208dc02185d1064e296c17c8c0d04e22eb439b897712a20b4c17a8d19093a055c1068201065e274403e808b03e601ec5d580ad03d90bd611b8a5b14962eb44a882d304e219344bb82c1057e0be4021827315322e7c2148c5d05ea0bfc2cd4507881a191c0f88c28838737541138cd114a611845c788d50726054c1dc83b30a0e311a059c09b14ae108c529892104e60c9c5288a5b09120d740e18d19093a126c5258043081a2ce45bb85d100260afc1608a4904e22eb44e0895106c21804059864705ea028a0e1ca5714b6294c04d8921098e070c525409b94b229442bd8005013634645298bed14aa124452d8af113d21f6c4978549012e2da413885a7100631141838a4b0086047459c85d10a0a08dc5e58ca90d6e174c1c445a794a2026c52d8a53000a15ec2a48271012e34645f68a5509222da449787db13d220c4282859f023a292a2cfc7db17da295452d89e904ee09e43268951021e09a413f84a6823b010c59c823712ee1adc500864c8137296404d8a53064e296c195871f17da15ec3ed892f1496100c12185a106a20c9c621804318c6200c13b84f107de15cc4a8811c813729442bd800514aa124404d86dd188a1b7c5298a5b13d20c9c3ed892f0a92025c5b485810dfe15cc1388c1f1b6e091428280011496010c2068019167236cc4bb82cf051d056652881590025166e0518201065d0b3e278864d026619c204dca530af6295452880050922296c19387db125e152404b8b6904e2292c021840d0afe2ce414785a1100609dc278864d12a215cc4bb8731059e35cc04d8c648aff292c206804314a2001404b849116d215241938245046e18fc2c0897716961fe43dd8803040a15fa2c4c95106c1160604b89690cb515ee52c8a530af6346452b84c700ce13c42b08a4a8af7296452d8a5714a615ec6c3871f039a13c46218a4a8aff21642b4cb2d013e15a22bdca5714b60d7472e857a896f294400986510ca6163c49b87890a0615fa1e0cd831b2e29a47248a551cba295c6ea80dd09a60abc5cb8c47036a06344338393078212da2bdca5314a224bc2bd85030f12004c2c786530ca215fa2bdca51000a32e47048a4b125e320436c8d971b0633ec5248bfb152e08a45218d170066308c2c086530ca22da4637857b17ca160c57687ff194916066cb8d8319f629440028c8119721b645fd82291486345c611803314922a5c5298a5b1c12292c17c8de71c923754637856b0af62f9410186c508c20d6c4258b8f05ae0f2a2bfc04d02ee1b7459387470c2a1d7a2bdc56b1bce39246cb8dd501b20d545348339171e0f2c0d7822199ee088424b45758db61b7402643cb9bce392452a82af1bd62e5c0dac1b5188e39ac0c683ca8ad301f45aa4561967208dc1f54557813e2d52127ca490b1e093a2aac5030d010b4e1698a5a84cf099c52c431f944e0c7c229440194b2100420d83fa8a9329242c78dd08a8b01bc5aa40878bd2021a2a0c9330a0627a43ed8c451079122e65c818e87cf16a42cd890480d301a44fa43c987ce29621e1ca550486103403c830504af2ef427841f59cd639b41e18b5f0792284c4b041838852107431881f4819f294c0cc818304ae0e846e98d8519ee033c310443f808a15b20bdc92f14ae27a452785af1a0e1c5c3178da1188a0bf42a58c2f02f510be33286a9085e1afa0b3ca570c5e059a1acc6f1046902ce17680b2805b2954238802d09160d621ffc5eb00d90b0e27d895e81db33dc1d08258819f0ffc529403f81da00fa027c0cf087d00fe01f82c3009d06e61dc83b31a5a2e040dc815a83eb07d46158caf142606b2053c0a714a514fe2828a70842b33dc3c98023042914f623e84088a6f0eec50e4529982e35ca075c0ed01d618d2040ca4f1a1202046ef45259902147c191452397f60cce1998c6e8a3f32042b580dd0bda094a28dc9291355146652489370ef5142e52c8a4b080a) (ReplayFast.packedGroup 6 0xd20a7c951125e1f6c43488290d661adc13480750f9a28dc03f879f124606a209ac56b01b229a4061410d94b6019c1a88403003a022c525810d1a32216c1be8100821b292c045801d14b60234033410192ba29442488869012e01941cc83fb07f20e8c13b8976811b010c4ae8a5105b61244434809700b60e6460f83a30f76081404683511766043435b40679496040468c808b003a29544ae8a5105b612445078a5b13d200b443480970fb624bc1cc83a30a5a11d41838067100609dc13c81550ae62544326895f150a11742e98bea80cf103452a8a0f00ce245c0d483fb06d20692080c08b003a00b452580fd94aa257452882db092221a404b892f00b60e64296847500ce023640187f880cf1f6c206804314aa283c4f48997052608d41228bcb116614243128b3d008a328200ec01d14b100fe528800519022b5c5248a9717f633ec65c80d8803b295c033842304e6294452d835d029e295c52d848906ba019c211827314a203f400e82310776100c1b1849311da13a46918013093a292c5d6815d138225445ac808d0f9a18045418537035a083401f8325038a30b207eca5714b60d740458067084609cc52586b3029a379c6378a51000a3204033827314ae296c1ae8423149610346918b7700262fec25686b3093612740218e4914aa382454b8489011621a43c68e5d005a374c01b8d8319f62f9407e81b11a2e1bdc11389fd144e2e3c5cb8c4711ba0e4c04483b9076607d41068201020204d411781c11361053e5248a4b081a2ddc6918012829b077c5284135807e39ac0fa89b1077e08343da410184e6016c14982a505560a84070809d196d019e0338a58804330b401040679496103452b802d01162944002810114921e242c78b230a32296c1ae8a510f1221a407f8d1900ce131c41484f11a462eec21380650aaa2e9c12288cb18910406525840d14ae296c1ae808b10d2040468c8067098e13c41f58d23026a08e403241358202295c52d835d1496103468c8067098e13c4691842714a200146408cb90db22eec04588291b36144c5168a2b10d21e3454b8043005a374c67d8a551c9231bc0018031048a2a345f282331486345c0198465031638245c7812517f61e2428182d50d521d9c1438235189214cc2aa41259b2e397452b8dd31b06033c5cb8c4711ba0e4c0a983b907660f641d68a5d092e17bc5c081af07ed040604588690f1a2a5c5258d971cba295c0168dd31b0629440028c8119f631bc08083bd19721b6470487af01fe2f945fd8233053606c407e81b3006629a40c58125005a374c6c18a9718de022c4348a5114ae292c08087af17ca00146408cb90db203fc5fd81b119f60a6c0d9878d046600cc0c58d9701fa38241de8e5d141e033c5cb84cf11aa0e4c04483b9076634b46f38102824b392c5c788d5072602241dc83b3188e2e5c6c280c399ee134c01180c2821b25dc21c8249016d04266cb8d8314a200146408cfb0a4a0a52081cd831b2e29a46e984bb04420eda067ca691ba6033c6c28cf709a6008c36b410198de022c4348a97149600b46e98a5119f61ebc5f284b301fe2fec0d880fd0202294404588690f5e2f942598e0914aa3924637878d152e292c6cb8e5d005a374c01b8d8319f606c468b86f703162e3c07e8a691bce006a080cd1708c903fe4348a510b1e004c0cd8a870ca2138207ecc6f14a200146408be502922a5c67d8cb901b1030e1d086d6818320043ff8c1e8037289c5cb8c47036a23746f5839319ee022400d81810772334c1d940ab81522d641e889428133245c54d405b922e125201ac8d50cc6311c1d9838b011216947378a5d07b6379c427402d94b200b45288273006a292c42980430ba2295416284910156292402d86dd0a81016e52580430156292452880fd11d60c9c045802d04e62ce4181878905aa08140608659060200d44298c0d14b6030c42d8a2d145634642c782f9126610bc0e7805b05a6118c243809881fb00b452582731672022c01a8853064e303402185d10156030c68c8a51081a195415483f481872944524858f0f1229542488a0f048a1034021819b0ebe251c4c1876f03120cbc09283d703aa24cc270884906c902ae01682731496010c2e882c1057e022c59c830305ee0c0411b8327175a296c13882f912a22e7c169849d02ae2acc051820d0402141a01ac02d04e6022c5288a570846296c1ae8a4b16722ddc07e83011a3228c400986df006a2922016ca5914a200140558549011602ac0168d1917da29544ae8a510922283c52d8a4b081a010c13880c306ae0da41b5864d09e22d641cf8db30b4217441cc8505048a0c0c2968475167a216460f89e9125e1f6c2088ca9179628f2061c02d1a32292c055808b10b60c0459c880310d224bc2cf402d9496103452880ab13d2010c193808b0186296c0558a4b0116294413880ff081a0c9c52880a90b060b6c00f8a55005a090c1a8847104ad03fe07f83031672200c23f40ff90b21eec36d86dd1285030e52487890b1e004c2818159033605a459186550dba21cc40b8ca5165a251c6e081010aad02ae52c8a571496022c52880fd1a32030c0558a49112221fc2c784948157292c2068043064e022c52880c314921e242c78013126e066c59186550ca202ac3c8895b100614b436e8b39029a251c3ce8101065d03f626380fc8187)) (q (ReplayFast.packedGroup 6 0xb61ec83e30059026652c8a4b081a010c0458d19058e15840af80a501320d7452d409994b2292c2068a510daa2eec32e8203037e13d2045c32714a2292c02187830daa02b44a3875f176a15a45d5401f8006007a044ca4b146601844bb401f803e29445788a4f149629641288869125e02245228ced098202643bc4089949e295c00f8a51000a38246c18d970f2e33ec5248a97199e2fec2c18be50666302c5348c81095a15e468b8c23006e1bdc3c68de7062a2bc46378a4b1cba1ddc14e8a27172e133c0448c43077a374c26984ba81131e345138b970b062f9423e8af11b06295472481b51bd6122c0ce401f94a200145278a4b14a60c9c02186671c92365c6c18cfb19022fec25685791a2e308c3cb8a49152e333c2c18be50666302c53480370dee08a4637856b0152007c6ea8139067a32e410a82af097a2bc470483c08007000c52c4075978a32ec4a84067988e00d61d9802d877200760a98d190111000e00e808b14a2001403a8a490b1e24a40018d19041d000e5288005011600d41398869000601d452d835117f200b46e980371b06320467d84930e1220a45548e5b1bce1074214806508d211b4122837d06e20cec5468e4b1cd62f94704806680eb022c00e8a51000a055c2c7892900ea34641074075806a2944002808b003a055c52d8e0900060d440ea858f0f1231bc5258bad0086100c13981e710d21e340168dd3006e360c6408cfb0e120f1c4148aa30b8601942228245047228ac0a18cb9151a254403a87cd0db22f9403f81c70466052411a829f02de233446488cb1a2e089c0f486f7031633440a74157811629440ab818103be2f920c0c03514a2022c0ab8e09000600146408bfb095a31bc5258a97080609cc0f3878d005a374c01b8d8319f606c401f8d17044e1bdc0c581810116000c525801d02ae346452d803506a2023a0c0ce4b171e32e40acccfb14a2001464084ad0362345c1138de7144e2e5c0158deb0812125c2928ced04a233420abcbfb152e000c0458869006a09cc0168dd314a200dc6c18005190233ec2498e5b1c12296c1a887091bce20a4554806506e209141be8e6b151a392c5f28066829f000c52d83510806022c3c6803504e600b46e98d8319f61c24554818319721e8c61f83370f2636145cb84cf029e392c0558b811bce37aa0a7c37d056104be4338b810875000e00e808b14aa292c206803504e6043400e808b14aa296c0018ac91a32292c01a808f90d209cc52882db092a023c49182a916ed023e528849110d20b6c2198495088a11d449184a1011e0aac1d44003803a022c01a812f006a292c00e808b14a2295452d82730c22396c6378443081a010c31d80050922283c72488690f1a00b46e980371b06320467d8bad1c12000c1b4864d12a20e8c03a87cd00fe32e411a88cf1a12074c058814f0db2110c0e98a431a2e089c0b78149188a07ec5f2414f83162e3c46a839302a60ee41d98c47172e379c5134003806a00740458a5114aa296c7048a4b152e09cc3088a0f1c9221a40168dd3006e360c0028cfb0d662a8c1e38031048a2a345f28c81046602c463781491cb6296c31d88690f1a379c0338bfb0f1224cc2e189fd171e23541c9815307720ecc6238b97144e07cc001412f84e62954525840d021a2922087cbe50a6a142462c410d94a224a44ae897b14a224a4499858f000a124443489e90fb62574622850309022b2c4264003827a345c11380030882117451c8a45091e2752058c6f71a2e02ec09e4067896631bc3c681b100ce31bc25981b11a2e21a411380031896117451c8a45125e35d2033cd17144e1bdc5cb89fd094900d600e8a51000a15246378a4b125e00743ed808b10d21e3452880051902019c52d8351006a32e436c8d1910522bc40868e4b152e27a46cb802d1ba6360c67d8de7029e200c13b82790856375c05881fb107609a44a8810f1c122fec2c38a4317ca197c097845d0536036409a8d170066233431281b3062e033c6f58beb0fd62e3c5cb8b81068e02ac286825b1481053e525892f0fb621a41a88d191052100c691826700ca15c411c86b7029e01d42b9807f11de06a2055c4ab096a0e4c0a983b907660f647358bc914b900d60868a9714b6019c5288005003a27a46cb802d1ba6022c01b8d83190233ec3c688690fb624bc07f8bfb095a00d413b827902aa254470487af17ca292c63781b11a2e1bdc6118355031632e409a8d85172e392c5c78de71bd600ac5628513146e396c2e584ba806b31bc5258a51000a32040458a5b00ce0d4407f8bfb095a24bc00e87db0f1a04347258a9713d2365c0168dd3006e360c67d8de7006a05dc00087ff0abe02ac41d85051b66053c0ef8e0917ca06c401f8d1714d2119437b8c23061a289c5c78b97005637ac65c8134806b379c52880051902022c07f8bfb18de292c256801d012e1e340868e4b152e365c0168dd3006e360c67d8c1f006a077c7048be50362345c37b8c2313fa0d545c78a27172e00ac6f58cb9026900d66f38c6f149629440028c810116296c033835101fe2fec2568229125e00743ed88690f1a04347258a970806365c0168dd31b0633ec4148aa90d66099c4bc806502be1b1465c823906e209a4087895117ca290c019803f0d6e39ac51b8e5b1a2e27f453484650f9a342406180cf1812125c6f584bd1962) (q (ReplayFast.packedGroup 6 0x1bc52b802114b60d745788d19149609dc40188690052051c0798661014a2d644bb877101220fc4666842714bd00a6037801f14b229440108af110063214485878d1b2e360c67d8003000a3204527820317ca12cc2bc8d17184600dc37b8a4b00861b540df8a571a3200a46e98a0f14b60d745168a2b152e31bc70482771cba1e0c3cb8ccf17f6148c1aa8c0b031629a404c815d12ee2d6403b8061010232e4666818f08fa033c0618de7063a213c433815b172e132c69684cf00e10266528800518de292c6cb8d8319f6320425985791a2e308c6e9835514b2295c52d835d0086142c7248cb9171e01fa017ca2d14562bc452787830daa24bc15d897b0faa36d40f7868d005d00a65078a5914b60d745288a4f1496010c40186d5013205d432a86530ca20fc421380290b660e3c2338245091e0aec02c897b059a196a04cc27914a2216403c830509e22e7c048877080df294400f8a59004228b45158af11a32000c7048ab904ee200c72e8a570126365c6c18cfb000629440028c8117f612b42bc8d17184600dc37b82291baa296452b801f0042296c1ae8a2d1456346454b8a4f149631bc70488031cba1b543cb8ccf125e16bc03786550ca619443a683f116d2109c65c89f3181629a4113833d00f62f941f3857d082225ec03484fb1b69024e49b8a510a06296452d835d149e16bc0a380f3049a024c32a86530ca20fc42138a71130a36d410987cf01b5024e6ea8a5314a2293c525804314b2365c3c186d50f2e333c6c18cfb04060b540df8be510b2198411984b3197201e45ac857913e600cc4bb8c711a2e302c04f8e49184629a456f80d480f7360c6cb8a69095a15e468b8c231baa0d545278797199e17d406182bd055e2e5c2678d2d11ba0e4c25f801c80df365c6c18cfb000629440028c8117f612b42bc8d17184600dc37b8dd514a6296452b8a5b06ba2a5c527801f1496010c7048ab904ee39743c186d50f2e333c10182d5037e2f9442c852300f2302c278897714d21dc463883f1013e024c7248adf072239ac06a402180420c9c5298a51003e200c492802d925e21a431b40218006293c00f8a510daa2ccc401802117ea2da445640218006007c010802d100611fc5288a4f0daa2ccc32880d310062d2c02dc92d149e1e0c497805b0c6e27b44f1868f122604b202dca4f0f061b544978db504c218dc27d868d122600be0348282805b294c52880210caa000c527879719f6007c52c80ad17ca333c54b852318162fec52580431c122ae452b8a5b06ba00b412184710e3e27dc2c8802f08aa13c2016ca51000a293c52580ad1b2e360c67d8c8117ca12cc2bc8d17184629a401b86f718de2a5c6ea8355067a32e406182af172e133c0a48ccf078100866c18d970006293c3cb8cfb14a2001400f8a59015a2f946678a970a46302c5348bfb190212cc2bc8d17184600dc37b86d51496010c6378ab904f209dc52b878305aa06fc22280a91aa2008452d802d14b20d7452580430eae294418184db09ea0be44fb85b312ee1dc41fc8b2d012212740a88319156500b66e98355061a31bc5258be51b06365c25985791a2e308c6e98355166202a403789b114d2382465c80c31cba1e346f384ba804329445258043015201bc5988a5714a6136c27a897706be1dc403d8b2d1466027c197809113ee00bc52d83190262045c23788df075d007e52b801f14a2000c527858f004202644e9402194b229440028003149e292c20685030f061b545298aa5004229541a4802d1a3228ac5168d2313de25e452d85b30d5219bc16a8245188a1d9c41a855506ea14cc2a387a50a1e2c72016ca4f154a29442c786d50a9a256a010ca4f14a62a942818a5914a21e0c36a8a0f004234645158a2d058e296c671835d05aa348c3b384270d5219bc62288350aaa0dd42d985330f4a31a2010caa514a2163c36a82d910e22a1a00fca4914b2295c52880050006293c3c186d51496103400f809914a600b468c8a2b145a0b1c52d8ce302ba0d7416a81bf1a461d9c21385b3048a008448b832d00b6360c6cb8003149e1e5c67d8a51000a292454b8ccf17f6296452b8a4b081a007c0168d19058e338c1018be50666302c53480991ba6294c52d835d1a4616cc01082891b5633dc7048037190212b42bc8d170dee308c6378355061a108420086d5037e057402181391972147c61f8cb110ce103c5cb84cf00fe39241c08239174608fc0c38b59142606f4276405b94aa08e45d18b5911be21a402d85390fcd01fe5298a0f0f1a0492010ca5714b229440018a4f1496103400f802d14b60d7469184211a32100436a82c719c606fc3c182d5040605740218a490eae01fc09c8a5517662d64330806f018a03bc07880208273000c5278a51000a292452c8a571496103400f802d1a320b1c671809914a6296c1ae8d230b66091421387830daa0b543b38a2d1456283c58e805b949e1e0c2d7826b0a1100b65278a57149202646e98a5314b229440028a4b081a010c6378d971b0633ec6408bfb095a15e468b8c23006e1bdc54b8e5d0f061b543cb8ccf088a02b459989470ebe2ed43288be5013e2cb4069833306aa016c605899716aa15145348321061a32e470480c31b0a2e5c2678139197231bc52c8d970f2e283c124838f1c9217d46238867031a2e0452e802c827329545d98c6d16b1) (ReplayFast.packedGroup 6 0x12dc5fd8229027a345c61180370dee007c2a48a970fb627a431d8a4f125e379c70483271baa21ec637857f0ad62ce41ad8461100605545bc8aed0ae6016c5f287311972396c09a80cd0975016e206804300061f6c52880050a92124449782df064e0b8443d80a91696113c5e7863f0ae62ce44fb85a109e21624338402986f613e200fca4f0006294c1708a5914ae0d7400f8d19163e073427885611495007e0018a53125e21ec6cb8a51096e292c00f8583182a0304576401f8006294c1708a5905be25dc6c18cfb14a200146408bfb045204f468b8c23006e1bdc5248a971cba295c6688a4f1bce38246ea8be515ae32e406c835b08c2037453484d3055e00bc5cb8df7099e0b941e58b39069e13c2001ca5b0052000c00f8a791491012652c836b0cb9007e0018a4f14a200a4317801f14b209cc525840d00861e0c36a8079009234645788063003e29440018a4f1496012468c81e515e22964139802900f22eb4317840d0922016c32a86531776042c0eb83f50c9a16cc1d182451b1e034202dc029003e29440028003149e292c3c18a5904e601e420680430daa0b5402d87670115018e52a806f06a2018c20f80c6809329440018a4f14b2007c139802900f238240568be500fa374c0248a5506a2034c1b18bbb1cb632e467d800314a2001464084b30af2345c6c18a4f0f2e333c11989f31816089c5258e4b006e1bdc637814914f21c5c3c6854b17f6062c1298b8f187e0cdc3c98d85172e379c04d40d394b2007c52880050006293c5258043081a09cc03e8783005201e436a82d5033e022e3b78a4f0c5e1e0c36a886900e20a0c06386f10dde076c6a58234809301f45288003000a292c00f802900f2010c5288491149e1b54599862f14b209cc52587830e2e341c50f8283073225a417387d9011619540698ac90092109c211870681a72964139840d03ca075c168408b949e294436a8b330922341c1cc87b70f0618bc141872312d201c40698a0f03fa0b540df856d09a21dbc6a5407d94a2000c5278a4b14b2007c139802900f2103403782db011501e600f8003149e292c529885314aa01e468c81e5017501e652880030052293c683801f14b209cc5298a4b10a629542488b390daa2ccc5b4863f0731016e5288003149e007c3c186d505aa06fc42c807d00f234fa01aca9714a200145278a4b14b210346378797199e00dc6c18c8119f602b40458be50152163c259852319722f3c5fd85790d6a302c06e81c70dee089c61f840b13fa1e4c25d402994b6296400f8a57084639741398a510006293c525840d00861e0c36a8797199e00dc6c18cfb03ca0d745f98d19084a2ddc0af815d180a38245f281fd037e137c5248bfb0966294c6e98a970af20ccc68b8c0b0dee089c01a8a5114ae007c0028003149e292c0f28d190daa1e0c52c827308460d745bb81fd084a10345f9815f008606fc0ae84df1ba6360c01b8cfb19022f9425985791a2e1bdc3cb8ccf180a2fec5248a970666302c1138a530f1a062c7048e5d18de1e3452c8273081a333c5278d831bce09445138b97099e00a472482c903c612ec676853c806b295472583bd0f1a062c5c788d5072600741dc83b3188e2e5c6f38a26805f36145cb84cf00360b2425d4029944e2e5c6678a4f0036311c19b818d08fa0e4c010c3ad0069007e52c802114aa100c00f8a510006293c002814b1496010c0148a5b00de00bc68c805b01b500be001802114a2007c0148a5b14aa29641a889e901e22eec401802e81e3000c5288005149e007c36a89e90f06076c16a876f01e2200c06240f18006293c52880050f06007c36a802914b6292c010814b00de0b544f481db14aa296402184030c5e031a02dc6511a0e311402d40db94a2293c36a89e90f06076c16a876f149e18bc3c186d5018a200c063402f805e016a063c76510d20a0c28486ef06b103164f48a4f0c5e1e0c36a828300d201c6516845680df295452c835114a2293c525804308061e0c36a83270cce090c23883c3187209dc4fb85b31862086c42c813109d2029416a80c70caa10941fc40299496010c0108a5514b2294c193866704ee00a452d402194a200140018a4f003e00843c782988043294c00f8a51000a2964001802080c3133c6968449010100865278a5b092227a431787830daa1d940bd8097125e341c3ed8a1f008a2da41cc8c4503de1f24390401f8006293c52880c500c2295c0108a5514a2000c00f8a4b100601bc32a80711a321e54017406f9b2e360c67d800314a200146408a4f04062f9425985791a2e308c01b86f718de0524119806f1ba6018452b802114aa0ef47258a4b1c1239743cb8ccf197227cc6058a69044e0c345c788d5072600741dc83b3188e2e5c3c680ed1b090316524855312a9027e5c78b9701332354048cc4701030e4c01a407194a2016e329865101a611fc02d8b4a80df018452b8a59004229541a48a510006293c00f8a4b10061e0c36a8243078616cc42c82d50caa194c32883f101a634643dd805b16950186010801f14b2292c13b8a5b0053294c1938a550e3e11c410d402194a2000c52780211492154c4aa402194a2007c401802115e200a41938925190a294a014ca5914ae294400f802114b60d7468c8003100601bc014865507e2109c017402994a200140018a4f0f06007c52c86d505aa))))) (q (q (q (ReplayFast.packedGroup 6 0x292454b8a5906a21034527887b144e2e5c05b8af1145601dc29a876d122a33cc21587ff0d660fcc5dd8c1f00ca06a4055815f05aa09140828a07170225443bf848d195637ac46588c907aa0cc203bc0031c1233ec52880051b0632045fd8229027a345c611856b06b6289c5cb80370dee062c5c78a49152e29641a8804319a221ec5f2833300ae29a40608deb170212ac05584b50e120fc41c988030222057400e8acb12ee2d641dc807700a20ecc0648d04816f382467d8d97190208a409e8d17184615ac1ad878d144e2e5c04b8a5906a227a46688a5100aa2f94199805714d203046f58b81095602ac25a870907e20e4c401811102aa0074016847f12ee0ee448b805107662bcc1e9405994a2013c00f849112ba0164046c09709c10166528800517f608a40278a4b0062007c52c80591a32023407e4059803e013c0018a4f0f1a18ec52580311ba633ec05b895d14a2124404b83990a5a11d41d187db141e27a452c840d10f60d740228101048a04143f2897707d622cc40184f100b20d3c59e40b79cb602dc00f804f12ba29442488097073214b423a83a3183e1f6c50789e914b2292c2068031000621ec1a8808d0202091408283810fca190c4bb8b3f116623bc102826500b102de7248e091972379c019408b8cc6379c6f5404f94ae39740188dd3003e294467d878d009e295472583bd011624a47048de7197200cc1198be517fa20043ff80b68117360c528803719f600145fd8229027a345c37b8a57009e29541de8e4b003e1e3472e80311ba633445278e091bce27f45c788d5072632e400e89f3077206cc25c40338db233445278d83027a27cc01981b30115013e018801f14a2013c49480b917fa106440080b68173292c5288005003e38243c68e5d0062374c6688d97006e360c6408cfb17ca08cc09e8d170dee308c637814906b6062c05c82c9197227cc02b8a691bce289c5cb84cf11aa0e4c00e83b9076634b45c080631bd502e65f28a51000a3204525804f003e03fc6378149046638245168a2b0f1a00c46e98cd119f602e402b8cb913e502e66c18a51006e33ec5f28233027a345c37b8d9718460d6c0c58b8f19a229a405c8cf71b5a0e846488cb904b102e672e8d85172e311c0c68393003a0ee41d98e6b1bce016a05bcc1f0869018e26980ed0e821e8a027c01f141e24bc52c8a5706ba292c018800310f6294405b8d1915e2013c29a8915035202e2027c0311ba6360c528803719f600146408bfb045204f468b86f7003e1e346cb8c23149631bc2b5835b031638245248a971cba33445278be50a46015c53480c11b0a013c5cb82c9099e235465c83930212018a060ccf707ba1e4a027c0311ba6360c528803719f600146408bfb045204f468b86f7003e1e346cb8c2314962f9456b835b031638245c78a49152e33446c28b97009e32e406e40b988561aca05bc0311ba6360c528803719f600146408bfb045204f468b86f7003e1e346cb8c23149631bc2b5835b0316292454b8a0f1cba3344527800310f638243d78be50a46015c04982c91972042409a80cf10ce01865cb8b8100c1024e6c18d9714d2382472e8dd3171e379c00d40918a6a12241cb826d020a091c4a882b480ab24bc5288583194a1ffc02a408b831601f6513809e80f712f46f5806991aa198c0484063825e0072027ce5d14ae365c6c18c4711ba0e4c00e83b90766013c1ec405b9cba295c5138b97188e23741c9801d07720ecc1ec8e6d14c629741e684828063007c0018a5905d60b8417882df0062086c5254031800624bc16f82e1003e0bbc43d8a5914a2016c16d8a4b006210344bb85a10c9a1d2202dc00305be0b8400f82ef149e296452b8a4b081a2ce42d0880309e225440a0836100b6346403c405b94a207ec52b848914b20d7449782df05e60b8417782eb10f603fc5bc8a4900f202a42cb80b702422fda00fc00310f629645288a5305c20c9c16f8abf125e007c525821b0176016c72e862f092227a450f87db0f1e011427c8a3705861bfa02dca59003e2944002800314a60b8455f832705be292c10d80bb06ba25dc2068c6f0daa1e5c4978de71c12375443d8c8119f6016c68c8af1145628b41f983f100f2274c4018427199e16bc54b809317f632e411484ad148627cc68b80331816119419c807b17ca1db42be820307ce25ec20887d503de01a202dc01f14a200140018a5305c22afc52c832705be292c10d8c6f0f2e379c7048dd51b2e360c6408cfb015a12dc5f28a4917f608cc2598a97036232e468b80330226308c605835514d20ce4061802f1bee37e4190831b11c2071c05c849700c5007e0018a53157e0b7c19382e114b201f4527800314a624bc16f82e110f62964528801f13d21f6c02d8d1915e2292c03c808b100609e44a8864d04fe088c253408b8086000c3ed8a51000a025c2a489e9092224bc16f832705c221ec52c89970ba21adc08e824517960d5c282865b18e632a4183839c80fb086c525407994b207841f5827912a101be4a882230719018e6c18793055e37ac5cb84cf11aa0e4c0dc801c80b7000c529801f0fb6294400280970a921244527892f05be0c9c170887b14b2292c021840d12ee016c36f86dd183e10cc622863f0152160c2b98b3913ee16845e782ce80b7000c52982e114b2292c2068d971b0633ec52880051902) (ReplayFast.packedGroup 6 0x34646c18a51006e33ec0028c8117f608a409e8d170dee2a5c6688e5d1bce1e340a689fd17ca1b4c2918057044e12ec2048c6f1972149200dc00314b2007c5278a4b1492008424d849d1592116c0118d1914aa006c529808f14b1006e528800519022fec637856b1c9229540018a59003e293c5258a490042126c24e8ac908b6008c6e98a531c1234646c1803719f608a409e8d170dee2a5c6688e5d1bce1e340a689fd17ca2e3c2918057044e289c00d8b97066e311c027849e80472eb4206804304e60b8419382df1672135c2e8897705da0b9415f82c1014604cc32340218006007c52c8a4b149e09cc0118a5508960084384402394b2292c00f800304e6293c0118e4908960084384402394b2292c00f8a49175a000c139804903ca295c528863b09ae294c507878d1b0600dc67d800519022fec114813d1a2e1bdc6e98de713fa382472d8a9719a22e3c46a8393003a0ee41d98c47172e289c1138c6f0ad6110402b8a39148a043c2914021885210741a88a49175a1034021827305620aa4010810512e208344a88c571425008620682b9056e0ac4070810500be25da00fcd971b0633ec5288005006231bc52c8023084a2f9468c801f01fe292454b8c8109662fec0d88d17184600dc37b878d000638245258de704a20174018801f1bce33ec6378023084a2f9468c80ff0f2e00846058cb90225008600180231c12007c3c68a51000a00c45258c6f1a32296407f8a49152e360c6cb8cfb084a2f9464084b317f606c468b8c2308b601646e98355144e2e5c20382991cba00dc37b89fd099e008416488d5072600741dc83b31a5a32e4081405d94aa392c0468dd313fa0d545c78a27172e00ac6f5805b00ba336c6258a691972030a02dca571cba0ef404c4021944e2e5c623801b031a29a41c980211895016652880bb141e24bc2038a4b081a010c36a800305d60bbc17985a11756135c1c78b39051e06fc1b08803194e25ea011c00314b2007c52880050062292c02d808d1ba601640958a5714aa0ef4725802280b7000c43d801f14a200140188a5900b204ac52b835d00ee374c6378c81126e02045f28149096608cc36a80b3145a28ac5258e091cba163c01b8d8319f61e340a3824d1bce094402d806713fa0a7c68b8cb900c2094450786d51b2e32e40b78a6919ee36ac6d68d2710aa01b41c1876700f901860b78deb08ca103c030407d8d5e021a011c05914a200142c78031028e007c3c68c6f19022964001887b126e04ac52b835d01022f940a484b304661b540598a2d1456292c7048e5d006e33ec6f3825100b627f45c788d5072600741dc83b3188e2e5c5138067053e345c1288a51000a31bc640800310f624dc0958a5706ba02045f281490466292c6cb8d8319f6308c232855b004633b465c816e80cf324c64a8cdb0d861b241ff405b9b2e121444a8d17004633b414f4059803e1e344978a510062101c0028c8118de2fec2b584ad0452292454b8a59149610343c1800310f6365c01b8d8319f6379c1288059053227a402e8a551c96023466d83511ba60a7c0408e091a2e2f9437b8c2306aa27f45138b8f172e016c52c8155083d016e5bd84310156019a02ccde7003e1e344978a51000a32045fd84ad14922a5c0188c6f1496000c43d8d9714b200dc6c18cfb14ae39741ae8e0901022f940d88d170dee308c03e8d971b0633ec5288005006231bc5fd8a49152e32042568a59000621ec00f892f14ae0d740408be50362345c61180370dee292c7048e5d0f1a01dc6e989fd06aa289c5cb84cf00b2058446a8393003a0ee41d98d2d1702022c6f5405994a2007c018800314ae29547248a5906ba1e34497887b01262bc402c805b17c901660018a51000a292c7048e5d19022fec2568a49152e31bc6cb8a59006e360c67d81b11a2e1bdc611807f02be057426b8dd313fa0d545c7805880ff365c6c18cfb14a200146378bfb14922a5c64084ad0362345c61180370dee295c0018a4b1c1229641ae856b003e21ec1f8806505de374c4fe8355171e32e406c807e8127294400f8031000600145258a551c92382472e878d19022fec2568a49152e31bc6cb8a59006e360c67d80ad17ca06c468b86f7184602dc0af815d09ae374c4fe8355171e289c0498b971896311c02740b79b2e360c67d8a51000a00c46378bfb14922a5c64084ad015a2f940d88d17184600dc37b801f0006292c52b8a551c9229641ae878d0ad621ec1f8806505de374c4fe835519720364049407d94aa392c1de808d1ba627f41aa807c80cf0e4c72d806681570ef404584311bd60e4c5c083cf0039023617582e105e20b7c10d408b98de292c65c8134810329442c1805a80ef292c52c82ef05c20b7c189405b922a080c2158bba80b3289c5cb8c47031a0e4c00e83b9076639ac1d680e700b5013e1d6818d010100c600f8a51000a013c4f480310a0614840b4808c8063007c3c680591c96000c03b8e091b06294401b8cfb000a32045fd8229027a345c37b8d97184600c46e98a4b10f634643d78be515ae0d6c6688a49152e0ccc02b8a69061a2e3c52c849d093602ac6c2808b0056379c6f540ab9b0633ec16b40779bce016472580031496295470480311ba6360c528803719f600146408bfb045204f468b86f7003e1e346cb8c2318de15ac1ad818b171e013c0388097125e)) (q (ReplayFast.packedGroup 6 0x14650a83e080233464206827300ee0fec008885a809f159c0504045801e35b201dc043081a0c9c13986b707f60aa431c40318fee24bc28b844c804729445818031004500de211827304dd00d6534845319ee2e5c6f58431072600741dc83b30956072412e403194a2124400185bf16961fdc49789010ff2135451f402994a2000c01482a714a500a6528800300461dfc4f487db0c1a1a5c3fb892f0ae6210442180290062295452587890d360a9c238827106a2211c28280970942204c31b887b16d2216c1e888ff0152039401a8a55080a08ec32b83870616280c09b84e9073600f45cd40359b660e52018c31106f62c82014ca51000a000c011877f0f1627a430686970fee24bc3ed85731082210c0148a551bce0ef472584fb107e2d743418c950ed232043c1862319f61e245fd8229027a345c06b8d9719a22a5c65c89f318163824153869b1baa2f9423280dd067230fc5c78cfd035e114c6f58b9708620e4c00e83b9076612ac12e818f18dd00a602283110b4600a2017ca510a4e1b143fe8926805b108c1ae81e116161aca011ca510006295c011842306ba12243c18789125e1fdc1538a5304e200b468c8a4b175a00bc43d845b09ae36dc05e8141153a04841598b451ae500be52b835d16c625dc1e4402d925e108c1ae848910ea2c2c3598a4a8047379c5288003005a294400182a714ae292c52982710046346401782df00f100be0118a5314ae3464138800314961fdc497802a805b0a9c52b8a5506ba294c01682df005e34641a589510ae2225a017ca5114a6000c016892f10f61fdc31b827114ae2df46db8021149500b652a8a5308e2375452b8e4b14a2001464087830c4633ec3c48bfb045204f468b80d71b2e0d742448cd116062a5c0b2885b19721b7c36289f317ca2b5c06e86e9036e0ce47048b8f00b62e5c1578a2701d206ba015c1e1039a0d740018043081a0c9c03c84f1003d008e529827114a2000c52b8a4b0fee24bc011887b16fa36dc0108906804732e46ea8a51000a32043c1862319f61e245fd8229027a345c06b8de71b2e000c01d8be515ae292c54b8cd10a46015c0db83391c121fdc4978e5d18de149467e81af0046000c3b48de714a6114c5cb84cf04e21fdc4978e5d14ae02a4015827709e225dc1a783ca8057000c3b48de714a6114c5cb84cf064e103402182f904e2375452b835d1cba007c21c802f079637dc6fc81911b0e0c6c10080888047240401788131bf222942b9402185be1fdc497835d102615cc3ea8b4b07a213c426b84390a7e36ca00fc63912ae211c1e2401b949213dc10589c2802733446cb89f300ae29a4031400394b6007c5258a5100261b54010885314a6101c0158d190046000c0428b4c800729440098003003e292c43d802300362a5c52c802b084a2f942598e090042214c529878d1ba6103413981e71bce31bc01b8d8319f62fec0d88d170dee27f40168031005a02ec00940319c962e3c72d8cfb14a20014637842517ca006c54b8c81096606c468b878d1bce24bc5ef8ced1896089c5138b970136102465c8496805b379c00f8a4b0042214c6e98a530f1a360c528803719f60014009800318de2964015842517ca21ec011801b152e12cc5fd81b11a2e1bdc4fe80711c121b5468c8b33080e103413981e700861e0c1b1874f037e2a540cf876f007e089c5138b97107200b45298783141e12441cc87b70fb213444d488cb119223342648712805b32e40ac402394a2004c52c802b0006114468c801f149600844298a53081a09cc1a886d514ae108c6028023149100ae00f8a4b0042214c5298a5906a229440028013000621ec02187830daa09cc0f2804909d61c2452b82d5037e080c21380650c5e01c400d87670ede1ab4122810516b20a1c35b84d100a22b8c3ab89250fcd008600f8a4b14b2103452880130daa09cc0158d19159200845298407006230145a68423005900c652a802114a6004c5288407000a0a64001802b0042294c009801f1496296452484511592008a016c08514ad008e52880050f06346436a8273081a295c2118bc303fa000c43d8043004624bc3c189250cda00b4314882d105e1a92011c7790526354427482a101390086001802b1c12116c52c8ac9093a126c68c8a551bce007c525887b0086004c1398a5105c20c9c16f8b3900420a5c17284391baa37dc2118a571cb618ec00d8023006900ae52a801f1496004c0f280ba8037287c52481ab049d004e00d801f1496004c4298a530056346407f402b803e292c528801b0026214c529892914b209cc00281e50e12295c29082a9188a248c016401380362964525840d0086007c139800314a200ac68c8ac910f6163c499801302d62f0c49282a9052500ae52a801b14b2292c206801f04e6079452b810d0006007c5258a5904e6010c52982e105be174415481a480430bbc59c401b8036392c00f8a591496000c5278a490042126c24e8ac908b6008c6e98a531c12360c528803719f600146408bfb045204f468b86f7152e33446f3878d13fa2e3c637856b0056015c65c89f2805731bc3c68a51000a33ec1138a27172e00ac6f5840903be2f9465c85248037000c52c801f149e292c524802109361274564845b0046294c68c808f0036058400f8a591496000c5278a490042126c24e8ac908b6008c6e98a531c12) (ReplayFast.packedGroup 6 0x792015c015149e294436a87830406006c0fe8a4b037e295c00182a7003e294a010c3ab0ab60cdc204833d055e027a00fc35d0086136c01b401b802a000c3fb8a510b5e293c3c1801b0042194c328801f16d20c1c3fc8bb907ca28ac516890d13c61a3c0964021803624bc3fb8a510b5e293c3c186d505aa32cc3b3876f145a008456e89e3006a00844f18add125e1fdc2d78a4f0daa00ac26c853b063a285c45a8530805721e449787f7149e1b540158b69108218a40184035977224343948a67142e0c7438c853b0aa22ebc0154031847a15ca00dc92f0fee294452787830daa2bc42c98595003e067c16a876f003627b44f1802b121a2104483857316d222dc45a8558805716bc52787830daa1ca45338171142e1f5418e8668804324bc3fb85af149e1b541f2817d03260c742608a170ac628ec2b985010faa150a00fc92f0fee293c3c186d512f61f542b986b105061a3c346855e803716542c98af1125e1fdc2d78a4f0daa0f94130831d0a961c9c50b8be10ac62f5200aca590036007c52880030db60054524858f0a35007e010835114a2006c36d801f002a29242c7800314a600ac68c80de805700b4525402194a2000c00a801b00421b6c524858f0a350086528801b0db60054524858f0006008468c80de80430054524893314a629440018a5500361b6c36e86df0b1e00140f08a57147e194c083858b09fa08944f48bdb0061006e00f8a51000a0054001802b006a292452887890b1e292c2028351122224cc434827302d6072c30886b312f200b44c18a57084e019416a801b145628b41228767014e18940104035800600ac52a8a5112220054524858f1496007c499886902d609cc3088a570922146a015ca51002a29242c78a4b003e000c529802b06a200b468c819b17ea1732016c9b702be0112015ca51000629545298005002a007c5288a490f12163c52587f712aa153c0158d19005a295c4f4805d0fb6194c6bf402b94a2163c0cd8bf50099007e0018a51002a292400f87f70231007e5298015149229440028503126e000c3fb858f0f12152452b848906ba007c36f8b070b6a230c1a988770e8d007e0018a51000a0054524854914ae294c52589550a9e24dc3fb802b1a3207840e7801e805729442c7819b17ea0132011c04b14a10086529886915461acc356802100c9005600a8a5300060a9c5284021848a0a1c60e40199472005e6408cfb092e31ba00ac92f14a2000c00a86510ca6195400b827114962eb4326801914aa02545b487a70b26186c31b8911008100664978a51002a000c328865316d209c45258017175a193400c85bf16961e9c68c83c68033292c00b8a51002a19443298b690006295c0168d190b9a24bc52b8423091209c45d6864d14a2194432a80030f4e02a42c185930e962d2c30d807500021cdc0a0836115fe2a740908d730a522d140bf82ad1785005e52880150ca2194c5b480030fee24bc31b80170fb6204c2b9401794a2005400186510ca62da43fb892f0c6e005c1b78b4b0faa204c2b9401780061fdc52b892f04e2007c5254015802e292c00a8d19175a09c4326803a802f00545258bad14a2000c01184450b26165400b805d054e010200bca4b002a2eb452b82710c9a00da00ac00314a200143fb892f002e1f6c2b980151a322bc4515802117da204c251401594a2001400180170fee24bc3ed8573012e292c011802f0ff2017452a8351080a00645258a510006005c04b87f70ff2017452a840508e20d440118445015200bc49787db0ae6211c30685050f7e166464d80eb01c600ac36f80731b0e35cc2948015007a1f141768179070900ae67d8a51000a320400180170f7e2fec256802f17ca2b5c11487f7125e1f6c2b9883f1496025c3fc805d0b3233b414f8d1714aa10141a8847101d60ef464d8e4b1b2e1da42c288950046111405488430c1a141403882a71baa38246f382d5154e08143b78047182e14a4065803f13fa2fdc1cd807308ca2e3c14685c703ba32e466880348033006436d8b6910262a6a00cca51088a02a43fb892f0fb615cc42089e9012e01c416a8aa7040a1dbc2888c17142a00645b4862b0d5a1fcc12f855d07ae0b8a00cc9e90032129c2ae86bc80431fdc49787db0ae621044f4809700e22954248847316d20b8c5dc8a410c32203c4058511140a190200bc003125e1fdc1388a4b14ae005c68c801f80560b7c03c40178046292c52b8003005e1fdc52884450b2a02a41ae82a7125e0be4138802110f621dc5b48c1f07a20b541028c17008610341938d51005613c45e7801f01de12744bb843906ee0cbc20d88df002e11ac185402194a2008c222859500061fdc5258a57015224bc13883270c6e204c2b987dd0faa2d2c60f83d100be00842b987dd14ae0d7422d84f112ae10e44bb839514e2141401c40218042294422280a914ae0d7417c827106323544278895711be10e202fca510152295c49780030fee0084015405d892228fa011c02314a62944153800280b712f4034402394a2000c153802280531e6439e40238052292c0118bad00832954202847106a20c9c1398243095e30e402081ff09ae0dca02cc3ab00061da43fb89e9125e1f6c1b683671ad62e3c30b8a27172e311c25a8393003a0ee41d983d3080609cc121811a8047008c68c802904e2292c5d6864d0075))) (q (q (ReplayFast.packedGroup 6 0xd5c4f48c72800b293c2d78a1f0406314c002402d948e14d43b68915040e283c004841514521f42012c7b7167900665788a470eda296c68c8a5904e62954007835100d500566ea8a470eda292c52d8d19001233ec00a80091496296c093849115e2291c3b68d1914b209cc20689330f12006427b8ccb0bc217742a7802519c6194c4bd83f516d20aa431f8328804b13dc00484e5042e150200cca5914b63464525800909220794139840d148e00643aa865318a6075c6e48c73073a311419a401999f62bc4523876d118223ac0048a4b14b6049c53c8a59081a09cc36e802d189a34bc5f182330cf61ce464084b315de345c6c186f71a32009c724863b03ca396c7048c6f029232e466889f31816379c0e1401597f6005452284ff18de006467186530896392401a891b006100665f18a4b14b6049c64084b3148a08cc52384ff0da60a7c0058cfb1a2e130c625800d001218ec578876d1a3229641018a4f19a2009c24f8e490056246c5d78030802b33ec004863b148e1db400a8a4b14b634640f28a59081a09cc4af801919c6194c62981d7089631cc2548e49073a18bc01c891b004a017441182ca80732f8c5258a5b024e08cc33d873909662bbc68b8bfb18de105c0068cd1149e34640158cb9027d00660048bfb19f618ec00a8be31496296c0938c81096634640f28e5b046629641398049081a1e6433d8a470406293c6688aef0e72009c68b8e49007207e451c8c6f082e003401d83570d660fcc20e842902be135c42d846b08de32e4403801908160eac70480d48077292c52d8d19001207944f48c728073296452d8d191496049c5238203149e009c7248cfb17c612cc1198aef1a2e19ec39c8cd100122fec248863b15e2005465c81bb001a04fc027802a806b2f8c0938c81096608cc369829f0016345c2618c4b001a002431d81e5005602ec6f0403189c60b2c02e402b83ca396c3cc8d831c12008200aca511496296c0048a4914f224cc52385771a32079452c82730eda28ac5168789001e176c4248027002a291c52485770012292c52d8933145628b43c488490bb634640f28a59081a09cc671875518a6075c1fa8dc9086a068c59487d9073a001434687b1142a19ac4e18763116600c42f14015802a14d40cb8869162600444948a0f06ae00b42e882c512e631cc59e89e1110e01442f140159496296c0048a4914f2291c13a8a591a3209cc00781e504fe292c523876d149215dc4608a5b024e31bc2f38cfb06122fe45f184b30362345c52c82731a32002453c800f11d6375400a8035004e07945f182330cf61ce400686dd001229245238e490c7615dc5158a2d0f12176c64080b51cb6001450a802b00ba360c68c8cb91bce38240e140359496296c0938009149229e452385e717f22f8c64084b318de06c452c8d19004e09cc00784910aee24cc5158a2d0f1221242ed876d016a08cc33d8cfb118223ac39c8d170612334436e800d002a1d8c01a8619073a0ba42a04035948e179c5f18a4b14b6049c64084b30362345c52c8d19001229e40138e490c76079472d840d04e61e643d08763140a1bac37382451972339c37c8de7048217942f183231bbe27841d5840b18e6156c19e8cf7063e185c03d403186861fb2016c009148e069c02e402b94921e240048a47020e13f42f1834509c900565f18a4b14b6049c119867b148e1db45248577118233ec39c85e717f2320425981b11a2e0c2400688eb0dba33440048a7904ea296468c80271c9209cc007863b0f12176c05a81e51cb61e641ab89691546088c0d3860b1b06185c6f38cb906fe118412083230029009e1a8802c803f296452a835114a62f8c5238a4917f6127c60780f501ee092c07c80fb0736232c61681151781006e52d8a5904e6284472d8d8314a61e346e9840907fa016c6f38dea802b379c6c18009066e1cf4229805b1bd633dc6ea88690999003e52c8a5506a2100c133824308e20e140418026800b3534004400394a2001400a8a4f0f061b5400185af005618bc38b8d07050600e452c8a510006003c1538dd4801f29440028015005629e45248a4f0036003c001803114aa0d44275842517ca00d400f8e5b18de110c67d8bfb045216dc64084ad0af2345c3cb8a97199e148c605800d0b5e392c7048de700b100e65288a53122221a401c865112f6186c3d98637115e307201cca5310d224443918a5100e21e0c36a82d50ede1bbc37889bb15c2352c0ed4035802a00ac53c8a49152e293c5fd8797199e33ec61f8cb901b9007e5288005002a00ac00d8003006229541a8800f0caa292c21182dc801f29440028003002a00ac0188a5508e2293c525840506a229e4524801b175a1b5450f831d0c5e1e0c00f80a5152a07f4007814309ae1eac11d82550c22107c55181d1070d007e5288003003e0a9c6ea401f94a2005452786d5149606fc101801b003e29440028015005629e45248a4f1496080c3cb8cfb17ca31bc5fd8ccf1972147c61f8443045216dc64084ad0af2345c54b8523181600342d78003006229547258e090036396c6f380588063293c3c186d50c5e0a0c3918d070e2e287c03885af062212442df805d088e186c4bd8b4b09b2014c3e98477115222bc0188daf045500c621f8166805729645288a4b003600ac52b842306ba195416e402b94ae006c525802b1a32) (ReplayFast.packedGroup 6 0xd042e88ca9073a2dac35d8a0504c5001e5238a510eda001400489e90fb600645238a510eda001400489e9012e292c49787db14b2003452a849116d2065400388311b6a1bfc6a38c1f060e0e24348869905a900665278d0702ea194434986fe802f15d4011401594b22fb416f824308060d4400489e90fb6200c13c806e801b29641a8892f17fe0032008cde71bd5001e52c8a470f82001a006ca591a5609dc13c895106a200243ed8a471ada07841bc8162800b29440028a47002a14bc1eb8a5b14b209cc52988cf122a21a41518c59045a192c61e8479048a206c52a835109e500165238583002a005c3b6800514b629640088ac900461b6c2c6801b001a291c2c18018801b291c3b68583002a296452d80111592001400b8a4b00461b6c2c6801b001a194c026401b94b6296452a8403048611c4501821c802300540c9817d030a291c2c1800514b62964139800900a6293c0078019149600540be81850012064c0298a4f148e160c00280230db6005c008865300990066467891510d20a8c45188ff0342076200bc879060d005600a8a5310d2291c2c180050046005c26e87fb1675005e00a8a4714a6077c5f18a4b14b6049c119867b148e001400a80ad19f61ce409e8d171b061bdc3b68a530a6a065c52c82730032295410c83511c9633440048583122a081c2e5878d1ba6103435989790062323c0cc81f9147229245fd8de7049627f41998c0b044e006c65c80168033291c00280150b06294c1518915083232940d088fe802b291c00a81df148e296c52c8015000a008c36e86db0b1a292c564840d0b0609cc00c8a47002a001401186dd0db6292c2c1800d0ca6013200cca55095e048c08f83ed124a311447f400d948e001401186dd0db616340048583001a00644b4400d800a296c52c8a470b06323c524876d118612846ea842500461b7436d858d0dbe293c24e849b001a00740ae815f09ae0b4c00f8925188a23fa00fca5b14b205740af84d708e2090c20682730cce30d4530832b02da05cc16081f11586087c13e401d948e296c52c8425149e001401186df0b061b6c36e858d0eda230c0068ac904e623b413d8427188a11c4121877f148e1634004807114b210342c1827311fe24943a1894f14c212a40a286970cee265426b87d90251006652c8273001224bc62289750a02113416285d0801b001464784a114b629647248bfb1492002431d8be30cf6291c212828119f6360c2b78127046604f468b86f719aa001401186df19a2293c7048ac918de105c11380191cb600dc2778cb9027604fc21e840903160bec00640199b0633ec5f18233148e109409e8d171c9219ec140856f0dee33445278e090f32008465c813e802b001452380ad149e296c52385830eda001400a89150a6a081c5258197054621a452c82730012008c013800f0dba00b42e882c512e600640d08ace8033283c0048a4712d20094652401594b2292c2068a470b061db40028a5b04e600240f28015003219443298a470b06001401186dd009900660088a4a802b293c38b8d070c5e287c0f586d50f06131438e8c5303ae1f643834011800a291c3b6858303d633ec647802f14b2296c1398011001e375452c8be3046619ec39c813d1a2e360c37b80090c76296c0138e4917f629246688c6f082e00ac65c813e8023049c52d400d9c122e3c2188393003a0ee41d984ab1702379c6f5400594a2291c3b680050a5e0f5c52c8a4b081a296c1398af1001a233c48a88690546065c008800500122bc4523876d001a245443483070a5e233c00c849111461edc1cc892f082500460088c590fce295423c824510360d44148828b183100365f18a4b14b608cc002817d032600240c28053027a293c68c8af119f6345c33d873919a2079472d8a59148e1b045ae861714a6375401380191c9218ec2488e09001a360c0588de713fa2e3c46a8393003a0ee41d98c47172e289c1138c0b017e0cca006ca470eda14bc004891b184211ca002ca47000a294c29a8a510eda00345238af1122a081a006c0090b9600145258a5b024e33ec5f18233190229445238d1914b209cc00a8a5503960ed409e8d1719a21c24214841d06a22a8c2758e4b0eda079472d8a530a6a1e346e9879915e224544348b13001a00c451c8e091bce007c3c485c10ce9007e5fd820913fa2e3c46a8393003a0ee41d98c47172e289c2ad8c6f00ca105c11f801f075500360028a4b14b6049c5288a2d1456291c3b68af114a62c4c43489150a6a33ec5f182331902346452c8273002a29540e583b5027a345c33d873919a20d4427587091c961e346e9840d14922fe405a85e711d6179419986db18de06a402b8a070dce379c0068ddf19ce32e44fe849f0a36102c1d58029003500d652c8a5506a2291c52985351a3220a40d4403194a621a452389150a6a296428487e7086d0056002801194a6283c523851d1496296c528876d1a32079429a8a59081a09cc0048af1122a21a45898c59145628b42168857040e2a341a6833f119a189460c86bb058a222439a830f13c211ec4a983de800b29445788a470032005429a876d122a081c5258a5b1a32079452c840d04e600240028af1003200545258d1914b62964013802d1496296c5788019002a296468c8a470a6a1db448a820710d2065c00481e504e6174416289730022)) (q (ReplayFast.packedGroup 4 0x392c3c68dd31cb638246438de7197200ca003ca510002294c5238869141e10640028009012e307c2b24001948e00042c18a508003000468c80050012291c5288097002d000652d8005001227a45238a510eda0074002800f000e291c5288a4b00121244005857d01760bf4000801880170014003800d0a062fec5238a510eda00244f48491032a025c5b4863b17c6002c2a4823319f62964525840d0fb6365c668813d1a2e035c00983a302ee14ac18386dd12be006c1c48beb0b6a07342788cb907e61acc35b80af02be0b7c11b89a10422340c08083a71c9204fc30c8dd50b76396c67e8459035e185c19e82af0022016a009c005000e00342818a4714a21db400489e90922065404b8b6919f62964525840d125e1f6c622805d12d216041cc8573050a360c19a82450f6e1cc46ea80cd19722f8c640800b046604f40028d1701ae33444f981b3031600045fd800913d2292c52c8a470032396c63986c10da6004c157801f1c920d445f6801505c21ada00fc0090c76004402d400f94aa0054007401d949e341c0ba80ad0ca228ac0ca8c450189006e346869705a9006652c81e1039e01e2006ca4714a21db4002800913d212440ca809716d201c4525892f0fb6296430688310cf236d437f8803194a307c2958307145623bc1658515187a) (q (ReplayFast.packedGroup 2 0x29340018a470002160c528400194b6294452c800714aa100c1a880050012025c497800114a621a4523891502d610ac29a876d04ce1c242b880550102293c00583a5006a06a404886df09cd002e0038a55148e0024038800114a624543d48005012e21a44978a5902d6015451584b106a2020467d8be30466) (ReplayFast.packedGroup 0 0x14b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040008808000000090000000000000000000044020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040008808000000090000000000000000000044020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040008808000000090000000000000000000044020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 90, 172, 175, 207, 215, 219, 234, 242] 0x4040008808000000090000000000000000000044020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
