import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10ce12422)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1a61cc2d853) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x149e8c516)) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12e25449883) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x12ce52278)) (leaf 0x1be33c6588f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14f86e)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1378be)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2d81f) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x14a8e4)) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1762744d893) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x13be704de)) (leaf 0x1b23544a855)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x15687c)) (leaf 0x12620c09803)) (.fork (leaf 0x1d22a453889) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 26 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 43 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 35 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 39 7 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x111e1c436)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x152e9e28e)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x13f84e)) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac2782f) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1528f4)) (leaf 0x4f01e)) (.fork (leaf 0x1c22844e891) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12363f272)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14c8e8)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x143856)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623c45883) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x63e)) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 46 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(finish h)⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1348b8)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1b21642a849) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x14685c)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13e8cc)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1736df2a0)) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1822844f89d) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x11ee36270)) (leaf 0x1aa324628c3)) (.fork (leaf 0xea1a432863) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x14b866)) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x142854)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x18ff1862e)) (leaf 0xba1340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 55 6 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 31 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x115623444)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1576a7290)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x140850)) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1d432835) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1548f8)) (leaf 0x79072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13b8c6)) (leaf 0x1b232462889)) (.fork (leaf 0x1d21c434865) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x168eca29a)) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1be2fc5089f) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x144858)) (leaf 0x1b235c64859)) (.fork (leaf 0x19e27c4788b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x14227c1081f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x10a60d264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 28 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 47 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 59 1 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 52 6 (by decide))⟩,(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10de14426)) (leaf 0x1722dc5a899)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x14ce9228a)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2744a893) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12fe5827a)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1b435865) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1706d929e)) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11c63126e)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431843) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15e6b5294)) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762744d81b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x13e675282)) (leaf 0x1ea35462855)) (.fork (leaf 0x14624c41803) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x15787e)) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45582b) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 26 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 44 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 36 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 54 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 30 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 49 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 40 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x114621440)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x148860)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x114197) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x137e6827e)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1538f6)) (leaf 0x5d03a)) (.fork (leaf 0x14e29451883) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x125e44274)) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1bc33863) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x165ec4298)) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x145e84286)) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744888d) (leaf 0x124818))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x10960b264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 28 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 38 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 58 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 33 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 51 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 42 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x110e1a432)) (leaf 0x1762cc5589b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15069928c)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13466127c)) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x176ee65ca)) (leaf 0x85)) (.fork (leaf 0x1822844e899) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1398c2)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x161ebc576)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x14267d284)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1922a444809) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xba14426845) (leaf 0x2b9)) (leaf 0xba1540e815)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 27 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 45 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 37 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 56 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 50 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 41 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 46] (by decide)),(start h 4 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x117e2826c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2d81f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x159eac292)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d88b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13ae6e4da)) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ea1d432835) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1558fa)) (leaf 0x640a813024043084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12a64d276)) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14e8ec)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e25c4781f) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x148e8a512)) (leaf 0x1b23544c859)) (.fork (leaf 0x16224447889) (leaf 0x12589a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2dc4b837) (leaf 0x133836))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 29 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 48 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 39 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 60 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 34 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 43 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10d613424)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x14be9028a)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12de54278)) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x16f6d729e)) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x11b62f26e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x15deb4294)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762744d88b) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1418d2)) (leaf 0x1ea3746a855)) (.fork (leaf 0x14622c41803) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1887092ac)) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 26 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 44 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 35 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 54 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 30 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 49 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x113e2026a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21742d81d) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x153ea028e)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x13766727e)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17aeee2a4)) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13a8c4)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1656c3298)) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x145683286)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19626c45883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1328b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 28 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 46 6 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 38 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 57 7 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 42 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x110619430)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1b617c2d853) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x14f69728c)) (leaf 0x1be35c6789f)) (.fork (leaf 0x16e27c4c897) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x133e6027c)) (leaf 0x1a233c64851)) (.fork (leaf 0xda1942682d) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x151872)) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11fe38270)) (leaf 0x1131c5)) (.fork (leaf 0xd219431825) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1616bb296)) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x14167b284)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15226444809) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x2b5)) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 27 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 45 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 31 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 50 5 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 41 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(start h 2 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1368bc)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ba1742a84d) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x149862)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x13a66d280)) (leaf 0x1e636c69893)) (.fork (leaf 0xea1942a835) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x181efc2a8)) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x12964b276)) (leaf 0x1d234464889)) (.fork (leaf 0x1d21a432849) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1696cb594)) (leaf 0x1161f5)) (.fork (leaf 0x13e26c4b81f) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x148689288)) (leaf 0x1b235c4c859)) (.fork (leaf 0x12223c46889) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1ea2d452895) (leaf 0x10ae0e264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 39 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 59 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 34 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 52 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 43 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10e615428)) (leaf 0x1722dc54839)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14d69328a)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x130e5a27a)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3282d) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1508f0)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e899) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1388c0)) (leaf 0x1a632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x15eeb6294)) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d893) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x13f677282)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18628c41803) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x18bf102ae)) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 26 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 44 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 36 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 49 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 40 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x114e22442)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1566a5290)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x13866927e)) (leaf 0x1b635c69893)) (.fork (leaf 0xea1cc32835) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17e6f52a6)) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x126e46274)) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14d8ea)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17e2844f897) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x146685286)) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x109e0c264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 28 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 47 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 38 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 58 7 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 33 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 42 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11161b434)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x14785e)) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x134e6227c)) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1776e75cc)) (leaf 0x87)) (.fork (leaf 0x1422744c821) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x12263d272)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1626bd578)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744d895) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x142e7e284)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2bd)) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x105e04406))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 27 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 46 0 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 56 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 32 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 50 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 41 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(start h 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x118e2a26c)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x15aeae292)) (leaf 0x1d239c64869)) (.fork (leaf 0x1b627c4e89b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13b66f4dc)) (leaf 0x1ea3646a895)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1857032aa)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622a453889) (leaf 0x1005f93f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13c8c8)) (leaf 0x1a233c6588f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x16c6d129c)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x14968b514)) (leaf 0x1f63746d85b)) (.fork (leaf 0x1a224446889) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e29c4b837) (leaf 0x10c611266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 48 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 39 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 60 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 53 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 43 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d613266)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1458da)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x13625c49883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x12d653278)) (leaf 0x1be33c6584f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14f8ee)) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x11ae2e26e)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842e821) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15d6b3294)) (leaf 0x10e1ed)) (.fork (leaf 0x1b62744d893) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x141852)) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x12622c41803) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1568fc)) (leaf 0x14620c11803)) (.fork (leaf 0x1622a452889) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 26 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 35 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 30 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 49 4 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x13583a)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xc21742d84d) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x15369f28e)) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x136e6627e)) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x17a6ed2a4)) (leaf 0x5602c)) (.fork (leaf 0x14227448821) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13a844)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x164ec2582)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x144e82286)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15623c45883) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62d459893) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(inc h 46 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 51 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 42 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x110619268)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x1b21642a819) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1468dc)) (leaf 0x1be36c6789f)) (.fork (leaf 0x115195) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x13365f27c)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x173ee02a0)) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1c22844f89d) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11f637270)) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd219431845) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x160eba296)) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1428d4)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19224444809) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x2b3)) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822c456831) (leaf 0x103e003fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 27 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 37 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 55 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 31 6 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 50 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(start h 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13683c)) (leaf 0x1822f45d8ad)) (.fork (leaf 0xba1542681d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x157ea8290)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22844c889) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1408d0)) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1d42a835) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1816fb2a8)) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x128e4a276)) (leaf 0x1b234464889)) (.fork (leaf 0x1d21e434865) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1696cb29a)) (leaf 0x1141f5)) (.fork (leaf 0x13e26c4b88f) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1448d8)) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4780f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x10a60d418))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 47 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 59 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 34 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 52 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10e615266)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x14ce92522)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13065927a)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x150870)) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x138840)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd619431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x15e6b5568)) (leaf 0x114a27)) (.fork (leaf 0x17627c4d893) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x13ee76282)) (leaf 0x1ea3544a855)) (.fork (leaf 0x18624c41803) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1578fe)) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x102dfe3fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 26 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 44 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 36 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 49 6 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 40 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x114e2226a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1488e0)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644b889) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x137e684ce)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xea1cc32855) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17def42a6)) (leaf 0x6a054)) (.fork (leaf 0x15629c51883) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x126645274)) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c31827) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x165ec4586)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d897) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x145e84506)) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744680d) (leaf 0x124898))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762dc59833) (leaf 0x10960b414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 28 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 38 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 58 6 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 33 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 51 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 42 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11161b268)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x150e9a28c)) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1346614c0)) (leaf 0x1a233c48851)) (.fork (leaf 0xde1ac3382f) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1776e72a2)) (leaf 0x7)) (.fork (leaf 0x1c22844e899) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x121e3c272)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1626bd296)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14267d4f8)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x11e23445883) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2bb)) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 27 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 56 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 32 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 50 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 41 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(start h 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x11862926c)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfe17c2d84f) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x15a6ad292)) (leaf 0x1f23a473869)) (.fork (leaf 0x17627c4e89b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13b66f280)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x184f022aa)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1131a7) (leaf 0xffdf83ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13c848)) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x16bed029c)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x14968b288)) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a224447889) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1338b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 48 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 39 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 60 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 53 5 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 43 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10de14266)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14c69128a)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16a2744a893) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x13d84a)) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21b43584d) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x16fed829e)) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x11be3026e)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xe61ac32863) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x15deb4566)) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x13de74282)) (leaf 0x1ea35462895)) (.fork (leaf 0x18622c41803) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x188f0a2ac)) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x1025fd3f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 26 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 44 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 54 6 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 30 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 49 5 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 40 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x11462126a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1546a128e)) (leaf 0x1ce38c63867)) (.fork (leaf 0x10d197) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1376674cc)) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x153876)) (leaf 0x5b036)) (.fork (leaf 0x1c22844e821) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x125643274)) (leaf 0x1ae33c63847)) (.fork (leaf 0x1ce1dc34867) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1656c3584)) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x145683504)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744688b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762dc59893) (leaf 0x108e0a264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 28 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 46 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 38 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 58 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 33 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 51 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 42 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x110e1a268)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14fe9828c)) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ae27c4c897) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x133e604be)) (leaf 0x1e234467891)) (.fork (leaf 0xe21bc3582f) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x176ee62a2)) (leaf 0x5)) (.fork (leaf 0x1822844f821) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x139842)) (leaf 0x1ae324638c3)) (.fork (leaf 0xea19431845) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x161ebc296)) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b627c4d81b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x141e7c284)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19226444809) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x2b7)) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 27 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 45 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 37 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 56 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 50 6 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 41 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(start h 3 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x11762726c)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d84f) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1498e2)) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2744d893) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13ae6e280)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1ea1d432855) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x15587a)) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc53827) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x129e4c276)) (leaf 0x1d236464889)) (.fork (leaf 0x1d21a432829) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x14e86c)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x148e8a288)) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1941a825)) (.fork (leaf 0x1722dc53897) (leaf 0x10ae0e41a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 29 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 39 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 60 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 34 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 43 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x134838)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x14d693524)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x13165b27a)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1da1b435865) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x172ede2a0)) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e891) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x11e635270)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xda1a432863) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x15eeb656a)) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4d88b) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13f6774ec)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x18c7112ae)) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1035ff3fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 44 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 36 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 55 5 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 31 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 49 7 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 40 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11562326a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742d84d) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x156ea6290)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1386694d0)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x154878)) (leaf 0x7506a)) (.fork (leaf 0x15a2a4528a3) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x13b846)) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433865) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1686c929a)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2844f88f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x146685508)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x16e2cc51833) (leaf 0x109e0c416))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 47 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(prev h 38 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 59 0 (by decide))⟩,(filled h 52 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 52 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 42 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x111e1c268)) (leaf 0x1f62ec5589b)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1478de)) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x134e624c2)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x152874)) (leaf 0x4e01c)) (.fork (leaf 0x1822844e891) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x122e3e272)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x14c868)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x142e7e4fa)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19623445883) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2bf)) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762d459893) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 27 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 32 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 41 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(start h 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x13783e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1be35c678c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15b6af292)) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13be70280)) (leaf 0x1ea3646a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x185703604)) (leaf 0x11620c05803)) (.fork (leaf 0x1722a453889) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x12c651278)) (leaf 0x19e32c6388f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x16ced229c)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x149e8c288)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a228448889) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x10ce12266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 48 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 39 7 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 35 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 53 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 43 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25825bec99f056e26825bdc46509a92de627985bc957f26bc55f89b096e32dc42d04b7787e60fc45514b75968e15625b5c4b116d52dce214863d085d2dc61c0862d07052dbe2cf843906760d825b6c5a9029a2d7a5b5c4af15452da609685a495f311a457c4b518b5210f45a84a7394e62a9a5b3c4dd0c92135a5b2ca8f154d2d8e0c285a896c32d1c57a4b5f830216a25aec3e90b612d6e07385ac96b301d419185a696af091c1268af50b612a0e26a8a8309b52d562d3857d07fd2d4e2d380e902d12d4609e818a969f118c26a4b4d89ba190c26d4b4b8af2127c26a4b498a9204a42d24b478a42148c5514b4583fe07ec26a8b438af216c25a0c3650b3d2cfe27284e9154d2cf61b4859e967703340678aa4967312742508aa2966f09342d64b3595e62cce0fe81f915412cc60f581ed15492cbe4e889e095df2bbc4304b2d95de217a595caef10b92ca6577885a95932b243c34b2795921e12592cac90f052c8e564878096432b243bf4ac5958a1de258fcac50eed2c76562877496372b143b94b19958a1dc2565cacb0eb52c5e5658758962b2b2c3ab4b1395961d52588cacb0ea52c3e574874a961b2b4c3794b0b95a61bc2584cad30ddd2c1e56986ec960b2b7c3684ad995b21b02581cad90d7d2b6e56d86b2959f2b6c3584ae38d462b8c567869496032b8c3484aff8b32114a57ec59d06492bee2cc831095f3166c0e64af7839616b257ac57908ca14a2579c22704312bc606185a095df215c557885895db04942d249fb8b4202fc4fd80c493ff076c4ff81e295d71b243658a51861e01ac2d54acb8e9e2ab43a84ac58eda1dbc563c5a501de0edc2d34ad58eba17d43af4ad18f121e2c566c10b0b492b263bd8ab50ef92b5e1a480a50b512b9e39d87390e1a17bc3874a4f8e4602ec3924ae995d21cd4391872515ba2ba45708ad30e6a293c37186f30e0a2ba45698adf0e6a293c39b871b0e3a1c3438787010de22b9c3704add8dee17b437c4a4f8e4a1c8c36c85df0db52ba65748a4f15a61bd457086e715ba1b5c56c86c715ae2b245668ad115aa2b1c56289df13ba195a562cac50cc92b1e563867295ab2b5433e4ad195a21a2a566cacd0d352b2656486aa95af2b5c35c4a4f95a62b8456f8ad915b61c2438586f70df21bcc37186e50db21b6c36986c10d66293c5678acb0d261a54347868314a21a02527c6a30d3a1a7c05e8a4e95d32b4c5708adf0e3e1c84386870f15ca1c1437986e515cf1b4436485db0d952b96387870d0dee179c37c4ae395c619fc554868095c72b2c3414a4f86e61682569c6e915661baa570cadf15ba1b5256fcadf15c22b4c5678acb0d4a1a9c34f86930d2a1a3c3418a4f0d012b8656d86b495bf2b643614add95ba2b6c56b86b695bb2b643624adb8d5a2ac43574ad98d762aac35e4ad795922b4c3544ac9959a2b2434c4acd95a22b343444ad195aa2b4433d4ad595aa2b5c4ee89db0ca92b5e562866295ab2b1c3384ad395922b3c34b4ac9959a2b243434acd95a22b3433c4ad195a22b4c4ed89d90ca52b4e562866095a32b1c3374acf95922b2c3424ac9959a2b2433b4acd959a2b3c4ec89d70ca12b3e562865e959b2b1c3364acb959219d45658acd13aa274c3264acd958a196a565cac70cd12b265648acb13ae27543274acb958a1972564c66b158f166c3334ac58b2e1962561c0090c3a002a560c0090c36002a55fc0090c32002a55ec0090c2e002a55dc0090c26002a55cc0090c12002a55bc0050b9a001a55ac0050b96001a559c0050b92001a558c0050b8e001a557c0010b8a000a556c0010b86000a555c0010b82000a554c0010b7e000a553c59d0b3216e2552c59b0b2e16da551c5990b3a16d2550c5970b3616ca54fc59300152a762c8800a9537160c0054a998aa6002a54bc55100152a562a7800a952715340054a918a3e002a547c477000d2a3623a8006951711cc0034a8988e2001a543c46f000d2a162368006950711ac0034a81889a000a53fc3c3000d29f61e0800694f70efc0034a79877a001a53bc3ab000529d61d4800294e70ccc0034a718662001a537c32f000d29b6196800694d70cac0034a698606000a533c3010005299617f800694c70bf40034a6185f6001a52fc2f9000d297617b800694b70bd40034a5985ca000a52bc2e300052956170800294a70b7c0014a5185ba000a527c2db0005293600382d90009292e00382d70009292600382d50009291e00382d30009291600382d10009290e00382cf0009290600182cd000128fe00182cb000128f600182c9000128ee00182c7000128e600182c5000128de00182c3000128d612180089467075c0024a3183aa0012517c1d3000928b60e88004945706fc0004a29837a0002513c1bb0011289607b8004944703d40024a2181e6001250fc0f10009287604280049437020c0024a198102001250bc07f0009285603e8004942701ec0024a1180f20012507c0770009283602b8000941701540004a0980a60002503c051000128160278000940701340024a01809600124ffc049000927f6023800493f7011400249f9804600024fbc021000127d6002801f000d27ce002801d000d27c6002801b000d27be0028019000d27b60028017000d27ae0008015000527a600080130005279e000801100052796000800f0005278e000800d0005) (ReplayFast.packedGroup 6 0x32d62d68a2f1462097a5cccb9917612dce5b985a899672acc0434cb18806169a657c4010b4d32b655c844a99570f3c2d14ca9840a16aa653caaf089d329656082be994702d42cf4ca186c2167a64fc35f0b3d32761b1859e993710ac2d44c99884e16a264bcab30669325626885aa9927133c2d54afd96b22bf2648cac70b3a0ee2647c25d0b59323610185aa9917081c2d54c89841a16aa643caab00b13216059859e99072aa40124c8184c616b263fc25b0b5931f612f85ac98f709842d64c79956a03e255ecabd054931de09385a498eb04542d14c738232168a638c11b0b4531be14085ae98db09ec2d74c6b84fe16ba634c27d0b5d319e55683ac98cb05942d34c6382c6169a630c1670b4d317e14185ae98bb15742d84c5b8ab216c262cc42d0b51315e2b185b098ab157c2d84c538ab616c2628c0c10b41313e05f85a0989b06242d44c4b870e1682624caab0609311e1c085a098870e242d04c45885e16a2610c3850b412b7621485a8985710942d44b15962a30ac3a187450e761ce45738add18561d0c57387390e761d141ca85a10e4a1ca43898c210dee2b5c37c4add8b3e034439187290e26308456cc6f701321be2615cc2b15b21c943918add15b21c8c6228c2b1886308438a86fb160e30345758b03159e3074580868d0ba61a3a622cad90e4630ac2cf870f0e26310c6104add8e1a1c4c56e8c2098871bdc04886f8988304f40d5818c987f23c45e388f2987b16a421c8bcc9877045c2d14c398b6215ec1f48bfa986f028404e8aa0986b11945a54c3384962a82618c0c50b4130be13f85ae983b30743504ad995b21cb25becb7d134930b65be89a298572b643974aeb95d61b32606cc0d0db9280e0188a0303b92fa60b7816d154a07145f481e29853056c2fb815e984f22c40f788b2984b203c2058810984723c427588f295c7076c51781dc961f2104565883e949f206c40e880f1022200c30387fa95cb0ffc2d34ad3842e179410f4ae183c617440ef4be397c60bcc2d04adf8ad6159c2de4ae98b5a072415a825c9617139c27185bc961b157c24f85aa96ab169c18f8b5495972b2c58681b90b492c3622385a0959716a40d681b10b4e11242d04ac5863e0e02564cb5b17a92b5610884eb0b55307e60f8ad515922b1458b876b15962c345858ae915be2b84569874b0e721d3437b8ae5149e1be437b873b0e721b2436580ab06ba167a527c6d10dca293c37c86f70e761ce436c86db01720dac2d04a4f8de61b8437887070e36293c3984b0b96161c045878ae70e2d2c365878ae7161a1c6c3998ae90e992b5660a8794983f1ea43d38c1f0f2e2b543cc4c1f962e1d9c58f8b2715b730543c94b17962e2b6c56c8733183e2c3438e4adb8e922b6439687230e4a1d1c39d85f10e712b6660f87190e2e2b94610cb090df9307e5848b0b0e052c265848c1f18422b6456d8c1d15c5308657586ce983f303436f4c1d983a168434e82f30d3d307634e8be30d3d306e4258ab91099306643d8ab710f9305e60b85a1123a090448f4c17923a146448f4bf58b5a25dc5e9897896fb16b45be89a117ea267a5becb7d0b612c164e08ac113852b464e48ac313952c365858707161a303457086e296172c2c5688aeb16092b4660686e095d71b24575859f00d21b2a60ac789182a1e2456885a907921e2a60ac5a30f1604042d74c1390de119c4384c1182c2169a607c80f02fa2042606c6d916b21b6a605c7390e760e8c1ce8aa6981322ac45d88bd116222cc452860f1141301e5538c0595662a925dec59f045e089c5de8b409807257c138896098030db45a04bff8b562ffc32384d097ff13342d54bfd83ee07d45524bfb8b621564323856097f305a42d34bf78b5e0a641414bf5855e16b25f9c3cd0b452b3656683c90b512f7e2d0838517be2fc61c78aa697d305ac0b68171154a07c45f485ba97df04fc0a08aa09443078c4ff85ad04c609745188a2115492fb623284de97d70d9c2cf4be9850e07cc0f14be7828201625f2c08f0b412f8e02185a497c316b4146824904b92f7e2d0838514d60e025eecb3103b92f6e26f8b6509a92f660b78aa497af13dc27c8aa697ab05642eb815c97a70a3c2d74b37966e09ea5e8c8d10972234a5e7c3d307ae16f25e6c5a9078a0fc42134b7d933e26845be856f0b552f2e2d4844307d210aa5e4c439084d2f1e27a84f1154d2f1615a8204969316945a482a30bf204aa5e1c5350a7216f25e0c57914da137a5dfcb6b0ab12ef618585aa97771f143ed4bb9901e05cc4084bb78c420e2a5dac579095e118c5d9c4df0c5213625d8c0c70b412ebe26985aa975b137c31584dc94df167c5388a6f06bd2eae0c185a8975309cc2dd4ba78a5619042974ba58b5e09e430a827c974709e42d74ba193162af44c64b9f8b1616525b2ca6d16c92db62d481a916d92e764af89610a7a14fc5534b8388ca15e45c14b51887216a40d48b50973703242d04b998b4217740614b978aba18f42b14b958436184410b4b5996b20c842d04b93919a237255dc929157624aa5c6c9ab17192e4620285a6971f16a41a3858d08552afe55f89b4971b2afc4d94b81970216aa5c5c5a9030a18145af4b898af60ecc2944b878b1615dc222859494ff168c1e68a7f07952dee2bc8b7a970b0cdc1824b8396d613525c0c2090c1a082a5bfc95f04de)) (q (ReplayFast.packedGroup 6 0x168c5688037160d36ce4df8b2e9b632c8c6674daf8e76034439c4dad869a0d445514c47989629746234c9d8c4632725d7c625175d2946528830d17012f7e2d08aa705de2f7a6d5c5a1071a0c546254da9804e00e46414da785360a126d2c4650a65368e2d481091b4306bc5c54d9f846a142c2d54d9d8b420bbc5b84a638056320a519ca3304262a92532ca6514c6327a5b8c5a1063e2dc26cdc31f080d35762d481a91ab929b626a8a8b09be29b45534d998afa365e18f84d49b2b256467e8d531b2725944b38b7f12a225526c8c451194d30363df813b0f812b9e3d68ace962f2c5c5738c0c9b1f22544524d8d8f7e0f443e04d8b994627f46424d898f7e04d43e04d87967e2ecc5a6845d062e2a9a6c2c4e9062e136a6c1c94512a936065938b149aff14342de4d7d8fca1fb26bdc80f081e20425ebc8f117ae23ca6bcc0e518f529ee6588a7b15c935de0a28147154135d60388cb29ae7123431f848e9ae3234c46b4d6f89be29b426a4d6d875e319a5aac57d063e2d5453d8cb09ad71cec39c80d701b22a926b3cd670b412af609c8abc9ad32a9c59f845909c1359e0d78c4e9acb23a447d4d63863a2a8a6b0c23d0b41357e4318af710c935760848b5e9517116426f8a8b0925356e11482189ab325244ab89649aaf08f45694d5595aa2a926a9cc1715d62afc6648b27171a2c52539c7ed100534be69785ae9a9b16bc14d8d4c9507168418f84db150629cc6254d51967e2a9c22c84de9a9f16841c683171895352e6a585ae9a9b16bc0848ba29a9704241508ba29a930ae42d64d47812602545504d458a9231a265ec54905421222600c59f0612300465e4d43985618d464d4d4185d232e269fc1a9031934f61e383c5154534ee0ee860b03c134e608480fd0b4610d45668c449a6f0a2c6974b91972218cc6584d35821203f42d18acd179134ce528859e9a6302546914d2f98da17fc62f4c33849230ca696c43f08662dca693c02b1a4d31d62d1829501ca31d42fd8c3a9a5704c40998aa49a53019c6544d2783920a540ed4d25966e0a2c2d64d23805204346414d218696312268fc507046a16aa68ec8d111ad2fde14585af048a2fda68dc28b18d534660318ca29a2f250c4a94c199272245460c4d1591ea2412689c8d511cd344646a88e29a1f22d44634d0d9126228a60dc893114d2ca65948c1a9a17204c4124d09902620a2581cb030ffd341e3f487fe9a0b1fa44024b1196221f6a60acc150f6d340e3ce87b69a0330543d84acf8f3a1ec260ecb01183a2052580cb0316022002581cb03159e1faa581cb1116061f72588cb1916221f1a58ccc1516321eca60acb21182a1e7a603c1f7092a126c0fa8c06970b12c41838aab07c60c6c5c24cff8a3a0c4a5bec54b08a92c162a583ba97eb163c2a14b09857a068a58bcb171611303658b8729181a2fd43a04b21962e2c84582872a97432e845be4ccb9742332a60bcc17199533f64ae896a99f7256c4b54cf992ba25a267bc95b12d133d649f894e99e724fc4a64cf1921a2c6a677c8ef120133b6476890099d723bc47f4ce991da23fa673c8cd11bd339646788dc99c722b445f4ce1915e22fa66fc8af1181337658e889c95df20bc5774cdb90622bba66cc80d103d335e405881e99ab20344104cd38fc61fd260fcc1f0fa5334660f87d096131ca45904b17962e2c2437f4b178df61c52597c9b9165d2c564db8b2e963f26e44de4b27936e26f2667cccf0f752b6e66787b8983f333c60f87bc96472c8c3d04ccf999e2b6c5938b1f162a2c5c3b44ccf96461e92666cb230f452cbe4dd8b2e957f26b455f4b7d933a2df2665c99b16f930b64cc8c2c9993265c6164ba192ea2e8260bc97317412bae4b88aea962725bc5894b1b92362c6a609c91918252aee48b8abb182e248a55dcabb125d2c764368b1c964b21ac5924b0f90d22c3a60dc86718352bbe41e8aee965b20ec5964b2b90722caa594c837165130763fe8b018fce2b3e3ec8b038f862c463d78b19982a1e6a590c73f181930565fa8c1516422c643b0873d1621305660a878c97eb1c9c582c6fb0e212c1e3478b0695a31a345834b2f965e2b4458289c695a32b444e74b2f965e2fd458289c497eb2b444e64ba1974226245fa897e97432e844c94aeb95d6261c5fa897c95d72e844c84b13962626145fa897a96272e844c74b1b9636305c4934b1b957624ca609cc13182e2492609cabb1261306660c8c171241306655d892c963b2c7460c8c1310f1306660c8884963b221c4474b25964a2c746098876963b30644414b25910e2232587cb0f164a304c43a4b2598322202587c8871115306e60d8b0f182621ca587cc1910fd306e443888895df2bbc60d8b0f1091306e60d8854965b2cb45928b0f108d2c9660d885296572cac5928b0f10892c9660d885096532ca45928b0f10852c9660d884e96472c8c5928b150eca2c72591cc150f2130366068b2316362c4c3b14c0d982a1e3a583cb07181a2bac5818acf16023072663c2eb006a167a662c24d0b59330e4c0854913053306489822f12212c3615682b9056a2c325f3caab00e62f9a65fcaad020a03ac06d4bbd845a2ef25cfcaab17cd2b0e5618b9e997b2aac5c24b57848a2d5a5c3cac3170d32ee14e8ac304760b0265cc59f06c6189459e4cb78b522eac2fe8186958308ac5608291057d) (ReplayFast.packedGroup 6 0x209a732c8b1192622ca595c0dd191d285e6548a17191139267248b2a965339245944b2d9c922cb266dce4919b52bbe7248aee9c1b0cf47064e63851616ba730cc3305160a12661cd5f198625044a24e5f8b5206a45af4c83814200f46414c6b851a31aa72ec5b10ada127c62e4d5985422e92672c8951156302466f88cb19ca236467488e9198223ec67b8e231ab2354a72dc5a10082359a72cc5b10b1a12ac62d4d7d9036293c6128d7c998b33142d74d178b5236fc2f18d5c96271efc1ea87c0975b11642728bac985b22c424d88b29b032ee440b4ba18936122a68ace4912a2341440b88271656225445288b71192235c47288f71bb6357c4ab8cfd1a0e342c5948d0d1a1e344468a894712aa259c5758ba1157e36045c68c2d1626258c4a08d169caf257c4b0853f1c8d35466c28d509cab2adc5534e5380c202da728c0af0162076a6bac0611ae9393e0b8816b0b75319e1da8c669c9b16c42598c5a9c970e641cf8b9c9c9320d471b8832999f333c3d687b49c8f257c6f889609883064405180ff1881289e0ab8a2702b13916033819702ae390e3018154941f0d2c1a78aa298930c246244a1d89aa191426b4a15942a28745078cb29c8304240c64b1d844e07244ff4cf5895e2d3a5bcc4ed16f12c3e59f8aa708ba137a6ecc22b0b752dc62d0851516e133562d480a31b452eae2d48bab0bd2313266cccd919aa203c40888070ff6181c3fc4b1b96363762679cb1b19e52cae5958b0e95b72b6c3e64ccf999e1f3a6eccdd919e9357e6ec894a964b2c946af8b1d113d38fe592889a9c7b2c9444c4c139216304a70fc0a71c3d38ee56b833f0b4138e656b83570b4138de0cd85a3033e10f42cf4e3595ae0d542d04d3f8326025c0848d3e9bf737ec2d74d298b560ad46944de3835e378a60fc197183d2d565aa85a698430cec21f8391184138ce14585ae9a5b34b42d44d1b9a3616ba69bcd370b5d38c66a48570992712545fe849b192537c613b8df098ef31dc2d24d439a8616a25fbcbf70b5d2bee6998afa95ff2bdc57f4d03999a340a68ccd190b3d30c62d08071186132be65785a69c5f06ac2d34e2d8af2315a715c56d18a938a62be8c549c4f16bc712c28b18d9388e4848c129c43127c2be84da9c3f02a45504e1d998e076a70dc49f0b61386611e82209c2f026c04f8aa095af026456b859e9433168461885d5176133066608cf29427224444a4e139c26308c2d54a0f941e284c0ad4abb91ee376e6ed890715752f3e3df8bcf0f81287650b8a1d02b5285650a8a1902b538562cf8b410c3e2faa6bac9f313e227b45ec8d749c2723c410988f29ad727cc4f8873b0e7235ac069859f1b861682707ca151c1d384656e863b19312b46458860f1165345668a8ad09c1f28640ac4e0d8a2614142814e0b8b5237540528da0985716a4615862f18b13826068839d0b3d38061a1830707b63802703c5a70ff23094702c803102d36562cf870f1b292a0e5758d599bb2356253dc02d026604726bacb3b1ae92f660b68bd8988f169c6238a7b1505380e25484ad15453806256831d18912ea601481da949f207452787f91005300e4af896118062ea25eec28b17b937c613a8aa50a7a37c2501cae314062a926ffc90912ae304c6fecdd9129137ee1508d1a9bf30d6c1ac8aa298a3313c2f08c509bef2d6426a4df58a1e13526f9c5ab191217646454bc98b5234f45e44a37947628dc6f985a895cb110c5724d3380d234ca6f9c4351a7a32626f8cab1154d37be2d681c9144137b62318ca69bd7145c26f4de9832e055a6f3cacd18d537960cf81569bc716a456581b31b8e350a5f6c50f17d928465788a11189d378645088b91122343260ec57b18b52fc61c68bf09833072414581da99e31684610862718852c8e2d6828b15d12dd62d8857b16e9365658b8b211b5e1c8a6adcb331ab5324e55a8aa6975f16ac5d78c92998716b46618d94960f2c1c3d685a50b461e646c48b230f6a1f226a9ccc31aa533066608cf095a32b446608c189627330c5894abb99822aea666cb0719992ca66af8b28961f357c5874db5960e36d460e8828964b357c5924cdd9abe337256dcb0715b5377e5838b22982b36d45838c14999f2c1c6674b03960e36d45814b01960e36d45804d019b6a2c1c6804ddd9b6a2c1c60e882496232c1c6da8b1096332c1c6da8b1896432c1c6da8b20962f2c1c6da8b1699a733446694c179986305a5d0ccc31741332e6618cca95d7330c5754cf595a233d2679cad119e5304e6608c12963733044878b1a9bb72b4449d4dd995a224f26ebc341068a2a8a6eac103020e2a826e9c5a90b5e0a2c5d58c6d1ba3029c0548c329b9f043c0888aa09b9b2ee440d4b698a922e8a63bcc770bfe2da263ac5a30066065c63a4c079162301c4594dcb901e05ec4084dc98b620fa42be8c5a9b8f0fa42d34dc5863213626e1c73b072a1ce256cc6f70df22b6419f859e979716a41f485a91796110c31a84249b832a9c22b8bda9b7f16a408481a9189936f66da8b070f5a2c426ddc06102de057a60fc0e500660a5408e4db3957e33245c68db2995f32bc31b8ae49b630f941f785a9196f025c0c98cb69b73145c2878b9499a32c1c6688db90f5636dc6d88c1e9b732b6c60f4db79b121e5a568c5af126a331449b4b078eba2d6c3af4db59b6a2c1c6638ad09b6b))) (q (q (ReplayFast.packedGroup 6 0x3bde2d08a2d1ded28962d680e317aa289463d4a2d945a28bc0f44f2382da3c8a6b6c3b11ad92e8e5668ba2965316840868105154230dc5944f2795ae16b26d9c23d1b6539860e08e611e4b04145504f2381c62f52790c5a7063e110c6234f1f807e34c278ec3e1086a3c72629cc550c96314a618c5a1019a30c278ecc990c62316278dc81716593c6629886330a593bee2d3857f1df52e465c885a69a2b3aac47488fb1a293c5e0cc8ac09e2b35dc7204e938b6216347494f1391763a9a581cddd1606309473e4f11845a3a825ebca4317ad3c0e5998f029e1f0fa462e4b2f8b620f7472e4ca58562329255fcabf165d3c3626d863f09b13bae0198eea962b23dc6094d159c463452752c5791d492c9e5938b149c0f381c75e4f0b8c7e3712784cb17159d3c1e45d8eaa9e0b07ec781c2271d41339e5dd8a84990b00cc1168c84950b1f943f68d0515092c9647588fa9bbb1f945808e7d1d32377274ac4e909b931261a08c48981f203c4088c0f1d29336e66d8b2495df2bbc5924cdd99b6337258fcaef19b92afe55f8b1e964f2afc5934ea79d4e339a780cea711b53aae75388d895b72b6c7554ccf999e3aaa596c82d16593aa63e58ea89b0336042d34a6594ca16aa6d5cdab0b413a8e71a8ea2976f2edc2d44c95992a167a717c3e11c5d35861a38d609dff35642d74d3f827a34fa77ece37034135e66bc85ac984330842d04cc399d633046614a8391d22a0a661c8d711d623ec6898cc29b031fec6e68d811dab20ac4138b2d1da93bee1da8ae49d9b39dc7664eaf9d5e2582572c5a7063e2b926cdc57f076a366a77cc8fb11c223a277bcb3b15e12ca60398c4e97cf017c5f34c8780da321a6eecddd16513a6e07d8e9a9da73b4c4af4ebb998223ec75d4ef5902e3422779c8e111c939260fd8af29b6b36d47244ef194ae2a8a64bc317192d3bbe5dd8d0498e7300c7464c7198e2173c6394b07960e3aa2776cc1b1dad3ab645c8eac9dd708b40f24ee9844e0872773c725162d3b9639d80d50e71342e6858b28980b257c4b08b9d04ee09d46024a8d88b62a342984d1596363452771c1b3189d3b866af895695b3331c6504d0b9d96342a616c8b1116630b456c4cf185de33c26f8c53f1be137867568ad11bc13b7e0d28edd9aee0632542ce971772205a61dc5a3006630ea546ca8d15093b6e4158b2c976f0f6421b8c9a9b5736ac5f88bb69db31f247544ed7916e3ab276ace3d1c923a32631c60318c53b4e75c89609987388c47b8cc29da305642f9815a9d9f2eec3f74cc39bb6330a766cebd1d193b2e5dd8d06974f0ecc29f8ba69d9334347328d0e9d8f225c4524ec59a0e39f2761c8b71d5a235a74bc7ef1d2d3b0655b8c0a9d2f1fe470388031d2d3afe4728aba9d7b209c7244c8780b6321a75dce2319ee37f44ab896515d6332a75cc27504ee2a926d0c5a901463682691c03d0116348a652c23119493ade6868d0e96bf08b40ed4c5198a21682717c5a91d060f747178b5e9897168428a831f18953256174838f197137660b8816b1bb2325275ace1d194131f663e85ac9aa314546a84eb3844e37ba6e2c4e91b8931261f38c489b7b08e4111821a98930c746244ea386760d1c7514bdf9b3e141410d4d2186120c6c6904dbf8b5204f46df4a1b94362a926d5cdab17bd2a165428dbc9d13203c74488109d632acc5534e9f9d3e2d02757c5370a7616f26dec48f0c42124a56cc495154d33962328ce493fb1ce46b589fd1549339628a8b8d863e15fc50e4cc999922e32747cd49191d3a367468e8f19c9330e7478cc29a2b3a3c7468d149d0f3a1c56c8dbc9aa73a3c6a94d0f9d1a343a6dacad91d0e36d2673ce8d19cd2e4e7468b92982b2b6460a4b0395b23a1c5814b0195b23a1c5804d0195b234026eecad91d0e377258ccad916312c5e56c8b1697773a1c5dd4cd39d0e334a668ce8719a21f8c3fb4abf9d1e2afa5c6ce8f17193ab674688c89d573a1c3f04ea99d0e1f7a753ce8d119532560f189ff14622f62543cbb7189529965328b3f154e2a1c64a4d7397c635ca752c4650a613a8e2d0823d042d3a8610c85eb043d3a7e6cf81da9d3b29742474e9b8056320a6d9cc37042d353e2d0833b0a2a353c5ef4ccb9d1e332c6d94e9997721fe274bc8190fca341a588ce8715b234045dd8db716213a560bb85ba9a1334247244c3b852a30ea749c5b1094a38aa748cad111413a3e4d3858113513a364618e8d1186128c4624e8d8b5607fc4624e8b9012293a6b0ce35067635845ca4e8982f605e45524e878faa3a0c3eb4e858b5e0a4c6974dcd8b4e1fec4038dcc9d07052c2d483eb0286169a63ecc810bee31f2541c8fb15053a066fe89569cff11e423d8aa2975308cc5d44e7d9a162ca25eecaa5005e2f72663ccc7006e168a73dc1c903c539e64078175102139de3f28bb90fda38126ddc0e51b7535e612382ad1af136ee0cb8dba9ceb050c31e8d169ce708f4047821a95af16bc1238d369c072a8c7018ca6997f037c65f4d9597b22fe2590cad91642365256cc6f70df22b6456b85a09b031fbc4018d809ce338f44544a839c462a0a6bcc5ad051a35e2737c0e51c892c865908b171b861c92736c31f09c139ae1498c68940308dc112821a93fb27f450081de9c2b2fac5a08e15006e38dc61d4dd984463762734c8b117fa22ca733ce49102e) (ReplayFast.packedGroup 6 0x16c45a38e749d7723846118eba943f2b5c2d64a239446287c0974a0b88ca2d2a69ac3471a6931de0748c7695830acc5604c858b3e065c6424c47972633a255ec50f1cfe140a67acd4704313cae6c68b13154d355e6ab8f2b1456331467a870d164233346678cd1157a16c4259896d0b1a240c31e858b0b0e265415088e1184615e42d68941188e317472e8eff048a092c3f2810d021203f4792895116661fc44118797141628244688cd915ce1fb44048a4f1db6336c5d885b10af2167c21c833b1a5a32547664bb18b42010411e8bb10436313c51a81b3034e06dc08f87bf0f5a2b3c5dd8e971d7a38fc448822b18e53cae69b85ac99eb2af42d8858d19ea355c7958a2b198a2af42d884b312da1634481863d0b16161c4ca85ad1dfe0914125810d021203f479289511666208c3cb8a0d140a23844688ddf184615e466789411cba317466887e51a9215943f88f2119b23a8c5dc8ce50ff6201c40d8edb19b6361473b8ebd173e38fc613822d19c22b945c9872319d22c5c6608cf71aa625944ab8dfd1c4623ec4748eab1812225c73e8d0717761eb45674cf58b4208b47394b9f92be258412a82750a7e05645ec8ab11aa136166ef8ed90f5a1ed2751cce50b4d379671b8de49e5734dc2d64ccb88ca0dfc1bd8b4a9e4336345898bcf0a1a361a569c73b072e1ce26abcabd0b6218f42c585870b1a355c5698f21198a332c4b68f270b5a3cac77f82450c2a042407e89510f2e2b9c2cf85b11d4634b421c8c951206127c2bc89411cba317474988d11d993c862d0823d042e028404e8c330b593b362d885650b3e3cbc22185a71afe3b32749c4cb098a2dbe1138e1d16dd2b4e69b85ac9aaf2af42d8858d0c7a127c6ab8ad30b42145c74985ad1dfe09241258f251a8e15e402e8f210b6201746c28b9f16b230d26c2c5790b4e361418f8cf49e433c845cf8b5918693a4e69b85ac9b8b15fc6e24abd95ae16b26c2c41b1df6283a665cb1716421c8c6ab870c99fb2f640ac4c138b620f845d7c56d18a528565ec8a15154939d62bc8bfa97ab04fc65f4b2995422fbc65f4bf78b6230e429185211a96283c5e54c9988723262793c2a11e4e311e79685ac9c5316c41f48e289c1b39fc7064f279e4e16c424f8c4717ee16b45948cc50af22fec5ea8f2717ee16c424f8b29198a39d42d6857918ae182c1508b41021231a25eac5a1036601042bc824b198a070457b823d186e313c5ac807318662aa45bb8ded090633d25a0c59f067616c42bc8439093e2d047974b298b5a311c59482a11e4e311c73a859f17ee16b44a081c911a2182c3868b21199a10e461385b1093e23844ca8af7067632545ea83e107e60fa43f287fb1772289c4118add0f5a1ed47948e771d7a2ebc15085ad0c1639d42cf8bf7144e3c9c2d8843917aa0cec56e849f0aaa2d025d7cbaf09d22cfc5ce8d8d0af2315c5a38c6b05ce1e5c65c8cf306e20db46098950965316840d98041038208f45948dfa9827149c50e4cf398461c345908ccd199e1fc4403881b19a2335c76d8cdb1c7e33845c98ce9159e2eec6838e7d112e302475588e911f633cc60988f711ca235c76b889118352d0628a8465186a2ecc1b684b7097a2d02609cc131bfa255c67e8965199625b45754d7f92be25845ce85371afe3612513c10905092f5619d8d35050932666eb8c989c5704dc5524bf79cea1c345908c471e4e16c4150858d0c7a39ac481896d0f2e2b9c2d681c9038234dc5d28bf711a23314129810912a2257c4a085791cba38ac766c70d1642333466787f30fca1fb44048a4f19a233644118edb19b6167c61188e1132a16c47978891088638f43fd8ecc9cc32b2c0d48f2e9c57168402081b3047a2ca273acc471e4e16c424f85791cea38ac2d681c51cc2331412b825917f63a0c5ea822d17bb05b45ee4a019b1a2c4c5874e619a6e16b273ac5b10af20a842c68e75045a3c7c2d681c50c1634dc7308cc50496095c129825901263974500821b043208ec5068a05144e3c8c5ea815702de05c45ec819d16622af42dd4ae58b1a39ca5eec16f17b928b60b78bd49453329c5bb4e2b8b620f847154ebb912a30244558eab19be23a47538cef1d7537967218de4940308dc5008ad31452351a76accdd1da932ee15d81b51975311e79385b10542169c1f4857d188e163472c8cc50b5a28b479385b10b4e15f41f48c470b5a070457285a11cb233141508e9301123c9468d4e939d263c9c6238ae5047a1682749cf270b62169c2be83e9093e311c2c68c5515ca35247498e590b5a070430585a1008233142c682a10a42148c6fd8df91e4a378c77b8c51140e2892516c59f068e34d468d4ae58b62169c2be83e91cb2127c2888ae50a4a3662623cf270b62169c2be83e9188e39746628d370b59311e62382a10b4208f40208a2d0b5a070469b82450496095c12c8c371b66086c5d28e6b045a076411581091e4a07a45028a0d15f2055c51381cf16123bf2623c5ad0b4e0c7c2218f270b6215f41f4849f05422e9408481051e5e167c0e0822d1a8e086c77d8517188e2d3c5074f2f88720cec5b94c478a2e08f46234c6b81fa31aa796cacd17493cae5668efe9e4b04347924f2995ce36dc76c4a2f92da2baa63bc13718ed28560308a149cd703f47354e058fda381475e4ae79a062b9c7544ac588862b1263dcb471bd9)) (q (ReplayFast.packedGroup 6 0x3232632cb59063e319251dc5790956143c232847b1476347c2d785030b1a16a42d281091a4a32f42d7828b0b5932f66e18d45197a0a6c7528af505da29f45ed4d1f89fa347a677c8d711d633bc6608cf7189e354a68fcd1f198a16b469b85a49a3f16bc68f85490b4a32fc6e1828b0b5932fe2d285a90b5e119428784ab155216b47198ad71b9232fc2d34d1f8b5e11942878aa91a3e16a42d28c110b4e16b47198ad7197d347e2d2847b0b5e347c232850f021238e42448eff0b5938e6232850f0af212ac5f182f11c7216846b380a31c3132fe2d68d1f0af212ac62d8b971d06352465f8def096e137a6f7c5ad0b5607245998ca9142e017c6198dee982316a42bc84ab07d216b456b8c5b198a34da631cc6318212df67418b7c9c73143c71c847b09562f8c17682f10b4a168408481af1c22369c14585ac9b4f15e46a28da715163a9457a8a7d154d369e2d2829b1b4e09ac5764d678b42028c10a8d6716b2135271ccd25021216926d6c5791c5a18e462d4a3b8b5e169451c8a3b1b5a16841ad8e391b452de618c8b7909c12df61548c5a95ff2bfc7188b7d0ae53c2e18c84e90afa127c7858e209997392c7574add8b5e39ac50f85a2970f151c5c34c01894e30025c3c51b170d31ee6638b3c98af0ad462b4d7b977235ec2d34b0d855a2c342d84b9b96b22e6a56dcadb0f7e333c6ef87990f2e18043e04bd38b5a2f4c2a04f15812e3c5276fc18f1dbd3a7e74f859e9c573c947154c99993216a251fca3f18f52d7e21c8b5e9b87370c2d74c7798ee169265fc24b197d2b1656285a09e5f3cbc2d44e6b9cd616ba5cbcb970b612f561258bd4989312846244d559aaa23c2730c2271a4d38b671685b0977f28ec52085b10af22efa513c9f513e230326cac5a717de3652574c5ad01ca0a545744d21851627fa560c19515812d062d782491a6d355e6ab85b09b2f15fc6cb4ab5956a30fa629cc530b612fde2bc84de9c5316ac0e48bc49c4f09247134e639cc634ba5f0c5ad056a16b40e18be09ca32f0c5534b5f9c6e36fa778ca4b17e129de53b8ef09aab23cc7098d5498871164245849503c52fc62d08bf1154e0c5c6214a2981fa168a505c5ab039234a2508c5a1047a01045084d19819a346262bc06502b13c560c98f149b2b36542d34d4b8b5e0a2c1238d2e9c23143c2bc8465095635ba787c5b10af63c3a73dc28b1cf5313e4b289571bfa388c77988fc9b8f2b2c0d781b30b52371c6154b9b8a1e2dea6fbcdf71735376e47c8dda9afb16b41468b2b965616b256ccca903b634cc56c4a21942e28825f0c5ad01ca2f82794cccd0b4a1eb43da8f289b9b1fb46e688091af931c62d1828d01ca34ac07e8c70959b07241074e5b8b4208f40518e5a9bc70a5c6344eaf9d5e257a793c515062e1382771c5a100e63b8a638cc710b45335e662824718b938ae6418aa09a9b16bc1228d4c965330cc5944c6f8b5e091414d8c6e981b1efc3e085a5181a38aa60ec5b107d23072609c2271831355e1f48c5a9cb316c42bc8e589a13091c61a85b09d3307ec7264bab82a2053c5d54db58e1e167c2d087251b5e3772762c7e50b4e1fec5dc8ec496032c8466687b51db22b3c5dd8a850fca2c046da8e991a11282671a809716e5287e50f85b11412355c24f8c129e3b34f478e4a099412335c79385a10082355c50f85b11bc60a845668aed158e08f42d685791bf633141248245049630dc2328c4f0a522d642438c349e4f335c2d0823d1aae287c2d88a091bc601042d6849f1e4e167c21c857908ca38442d38d4b198a09241258bfb18ae30dc6278b5900e6282c26c8c33090612ec5548a289a9716b4150828b18bd384661c8e11198a352a793ccd70b4208f46ab8a1f0b6228246f180410b5a3c9c0478af1142215e41458ae116be394459880ad01c638a42d3816d185205547418b0c9c5316c424f8c391c5233147474cd78b5a0a847968cd70b5a2fdc30a8cc5143e16c424f8d570af2315c1508b411b8704246344bf7943e355c5fb85a717721fec66b870d16423334504859f087232546e187e5132a16c42d68f270542238424f85791282348474183f3184e0a2c6f38a2718fa34b47308add1046332c3d687230f6a2c447948a851d7a32ec4a88c6b0f2e2d342228579093e23842b485651d2635fc7908dd8969b315c5a382e719720e341b8836d173a28045a68cf317a223442608ca09bb323446794cbb8516169c65d80ed04da099c6ec8c609a4316c42bc849f17f634842908d4b1791335e50f85b10b5a355c7938cd7198a092430a8c390b4e2b841168f1f03da07ac6198bef17ba017424f85791852315c7288d491e462a940378cb309d611945d94cd7854216b41458c5e994b0a240ce8ca49413287c2d885ad1aae38d45048cc51872169c66b85a1008208f40d98c4f093e15e42328b5900e6316c62b84d509b230cc1f883f309762aa455184831bd9288e0718a2318fd37a60728de8976b038c0aa4cd79aae28246628a1f0b5a091461c85a717721fec3f2833b0e1e2c846668ccf0fe2201c40d8cd319ae167c69f88231db6336c1a9890306960d3c4a88e35132a16c424f85791cea250462b8e8316ee35245da84e9097e2344516896d1e3e30cc02e8c850f2e2b9c73b8ebd1c7e224475d4a2d92be258412a8a2d1be12826504828b0b5928261508c5e9ceb) (ReplayFast.packedGroup 6 0x2c846668ccf0e4a23444488903132a354c69b824516ae3a8c4a883b511c23c2c6eb87ad1e5228fc6c884bb154e302c26f8f0d15622c4428b8b591d2e085c50c895f1da6283412a8e0e99873adc6614bb195ca16ac5cf8e350b3e127c1a08345168e15e45cb8465176229d42d78ae50b562e7c71a859f0676168424f8341068a2d1c2bc8b970ada16b42d28b4111c22ca40398bef0366352423288d1112234cc18584c7097a37b426f8b691a6e145c0e2825913f633f25d8cbb1096e37ac5ef4bb19c6a167c19d85a515ca16ac2d785a1093e0d041a28b470af229d42d68b41165239dc470807317de119431788d111222ec42d78ae50b562e7c2cf833b093e0d041a28b470af22e5c2b685ad0b4a23843868b21199a333c66887e50fe233644a08c230e4a23444488903132a2bdc6f68e9317fe375c2118d3709ca25b4411824516ae3a8c65d87ad1e522c7c4a883b518162c446c04bb19762331c64f8a6b16d2364474e8ea31a6d2ec653a85af15ca16ac5cf8e350b3e0cec2d0849f06820d145a38579172e16b42d28b4111c22ca40398bef0516119431788d11122077c5d884e9156616840d98b2917de01cc26f8dc516a6145c5fe8b311ae63b8a5d8cb69147e12ec26f851717623b8c5f1848f14ca3a8c69b4e778b4208f45d84a6b89d229ac7864ea3848a3a8c5ab4b698b3e0cec2d081b30e1a2c846668ccf19a22e7c24f8341068a2d1c2bc8b970ada1f943f88cd90b5a0a2c4a08c23120626546eb8b771cea3ca42118d371b9a25b45b4882316ae254456383b1076a1fec5fc8e7702de391c76a4a7595ca16ac5cf85af1c6a167c19d849f06820d145a38579172e16b4232862f14ea39d4749841916ee114426184c70b4a279c4f185ab0b42127c2cf8f2519063a6c01e8dc71c4a331c2d18af1048a2d5c64f8a1f073a3a9453e8e9c94eb279c4f1870d164233346678cd115ca16ac5cf85af1c6a167c19d85a1093e0d041a28b470af22e5c2b687e50fe233642d6894118461194392862f11a2224448189950c7a108c20f841512da208c58f85a50f5a3ca47928c831d3600f469b8eff1b9a2e9466385a30f2e2d5c58288a11db62b3c53e8e3d1776337c5428b931d7a225460488a51d5629d423285a10b56290451f8d910986131c64f8e9d178229bc7048a6b17322e4253acdd714ea0ed465585a71d8a06cc7568d0d18ee330c6038d0e9d3b2a9c5328e9c96d316b41228c5f04ca31f2572c5af15ca2e7c71a8af3096607e40fe8db916d215e423284d517ee29a45958e3508ca36e457984b30af213545348d6f17ee07e457281fd16d22e541138b9f0b5a07241458e7b1752079c59a849309122ab46498a5514b2018c1098b47147e2e5c63084c919192cae2cf83450c5e35845a38a6d172e352425f8579044e16b459581c90516168c70e8c81191e14fc5ad8ea51b4a099453c8ba319552b9671a8ae50b3e16bc57981fd0b5a32fe30a8ecd18652b9671a8ae509662bca572cae5155a0d0471a85af1ac22cd46dc85ad08ca15e41228615182632fc4fc83b11a8a29b2572c579068a0d046628e3515462abc23084af0b5a16bc57982450c2a092c60981fd1b722a844fc8cbf1a8a3a9453e8d6114d92e7e2d68ad70b493a8e53e8ea49a2b38f466f8b9319d222a445d8d1498e72acc7694a358a2e1404739c22d043529b65308a6c94b3283c55185a114b22954739848896d32da479285a49587151c5614df78b5a16ac0e481fb14412bc657885171bed3b360e48ba8976316840208ee2949f0a6c2944df1887632b275dc213191932fe5548b61197e351251fca4116d628fa642cd671c6a2dca516c5a9011a368a530ca61091132ce2d4833b17952f0628b8b8308ca2dac5e04de19bc23b5a617c29b185d2f7625985b0979327a44f18b3315e53ab676b8ead1d223432505c5ab0466282a573c5a9143e1692773cee715cd39b62bf8e6c978b16ac02f8bc498c335241558b969dbb06bc76e4bd181fa35625f5cb470b61327664e8bea9ccb1cec39c8d6b1c123992679c40d02e6169a595c5ad052a16ac0e48b2b044e39845998a20996f32dc2d44dd981fa2cdc14685ac9e2b06bc78a4e73845a39ca729c0cd1ca53c860198293045a2b8a6bfcdcd1db53c9e2748f269d2716c473a8a3f16ed33866628581054e2e5a701c4631c052ad655a8d549beb11946fa4cf5845233d266fccdf19c23a444544b4d96422b3a635c7b51db132ee4af82530b592a7e54f8a91153616f2710c2b51e452bb6553849b1cf52a2e403881a9d2f33443f987ef1d2e33647458ed49d632c4c7584da79b4e16ba580c7ad0b4a168c3cc8b009b4f0a847354b05998a152413485309923324458283289bdf359c2d64dad9b5a16c2530ca61092535c66118d70992f0c2c64b4e198b620fc472c4e9f998a39625a9c16d16a5359e0538d67015230cc2d74b019b122c0261dc5a301ca30ea5ddce87177635ac6c68ec1181931ee63d8e9e9acf05fc7124e39968e36b264bc38d09d2325a712ce250b5d34d60848d350b513c7678e85a8985f09146174a9389122a4c2484ac58b4214545624c118b5e042477f4cbf821a16926a9cc331a6d3ac66c68eb1181932de0a48cb6989f12ac6d64b8d8436145c5c64cbd9546117c7014c3f987e2ac46aa4edd83223b7268fc13101c2047256ac1c715aa)))) (q (q (q (ReplayFast.packedGroup 6 0x25b41138903086e072469b8b4118320a2c5d28cc71a8a2c147518529076a1eb45db824b08ca16c42bd83d91ace2bcc6dc8bc9166a07fc7268cbf1cc23c3c5ed84211af92ede4118bb7188a161c2c58a5714ee2dac6308af503fa2d845368ea7197e11f424087250e1a22cc5c18c3517b60ff41fb8a8f14ba297c6058c9d15221fe467388d3114222444a889411a4e168c3cb8b21169a3b045898d0515de3a2c7038df11606338c76d88951d563abc5d88b9319dd2bd611385af18de367c1ec8d39171e2a346b085b1086e3a845b04a8d95ae16b26cfcb8f1b3e16c42d78227086e2a3471a833b068a2b945798bc9168e121423f848103f207fc5a285791d4a2bd471c8d6f15fa2e5c53e841f0b0e0c9c6a48d2717b62d9c5fa8a9517a52a366cf85b10b5e31bc1f08d39171e358421b8a8d0b6215e423285af1a4a0f841138ea103f207f40ff8c5d1a9216b46938d37174a354c65f85a30a922c140508b571d4636e45a28d6f17b60de46be8afd078a3242546cb610b5931a65828c6896c3168417882ef0a2a15e423285af1a4a34dc5d28549160a2d847518a8d17b62a042598a77190a2bca6b0c5af0b620f846378d611a7235642d64d9f95ae16b26a7ce651dad2a362d08a8d1a9d2b7656e85ae971f2e3c2d88ad70b592e3e1a38c6f086e0f842c68b8f0862042c6cf8c4f1a4a16ba6cfcad70b5931be63783e10b622b5c2d64e778b4230dc73b8aa093fb2f9c5944a5193d63c0a536ceff14da12cc7504a6d88ca34bc6a2824b14da30dc6dc4c8b9b1a302a6beca5f14b635f46454eab912a3aaa5b3ca5f14b62fca6fbc5ad048e0a2c6fb4d358b1a34d2767cecf1ddd342617785a11a46322e52e8c8a95bb0a8456e4c6f8b5a16bc6378ad7168234dc2d88f25198a15e472e85ab044e07240fe8bc498df16bc2d6828b086e1194637863106de0df41bb82ef15ae2d0469b8d450b623a7c1258ea31a122d9c5bd85ab178e12cc11381c914a233d463d4c6f8b5a16bc1458c6f08ca10dc2d08ad7168234dc6a285b1198a3a7c1258ea30af23a944fe8c370b562bcc6dc8b350392304c0ff8e991d36348c6638b9717b610542098a5d14be31ec6bec3f519553aae71f8eaa93fb16c42bc8e5c99df234c6774ec1962e3b3c6818a271d8227f2693c5ad0392349c6be4c8b94b62cf26d4c0951b512b3615a8acc9a17169c3fd8bb91a15392e7258b9d07423aba702cbb91c0937ce5dc8e669cb3331472c4a6188c22982644cc891be6322c2cf8d331b3e10dc6504a1593e627c44f68e37086a10e450a859e9e5335ac6064c25984a1f946e64a7b832e039414680fd14f535b66b685aa9bef16b42d582ab044e37da753c461095e365e28a8d969e273c4c7488ea69dab024c6ad4d3b845a34ea52cceb11d953aae7838eab1d233a444524d7d954230cc6be4ea98b5a0a340728c7d18fe33146a48e2c96432c8475487ad169934ee0178d3a9a2b3bbc7338ebd16232ee46f64d6d845234a2569ced91b6e2c5a6d6cb6b1b592b3e7658db71a0d391615a8e449d2b0c5c74a4b0f9ade2c3a50ec515143937b63fc8eca9aff169c3fd8bb910063c6a58bcb171d521eb47844cd399a635fa577ccd11a0a33646128aee982b339c60a4eab917a3aaa780c8bd1e013a9e45e8ea699bf22ec7804e3f9c7e22aa71ece3d19bd2cb640c8b2c9d7b206475e4adb95b61fc2667cccf0fe1341666787f299a3333c6684e879d0e3412683ce871a0d340e74387ee96432c846814ccd9642333258bcb171a052c7e58f85ae9d4733147514e399c7216c256acad50b5532f673f8cbc958715dc5614c2f985e16ba5e8cbd10b5d2d4e5a985a69ab335642d74d199a32167a627cc4f0b612f9e04e8be6950f2a1c2d04c9d993a167a5beccc516f92c7e0848d249e5b2f545344d7f99b235fa577cedb15dd35fe6bf8aee9407280c072811c973f00a40838c8299cf2c5c6664a698b562ccc5054a8b8b4e1fec5dc8a8a984b169c3fc8c251515325e2048c96986b11945fb4a359a920ab45cb4a29943e28a25d8c8a1114a37825f3c1fd17cd2d862a4829b16c12b9671a8ae50b5616bc5d8822d146a086461a84b314d215e423285ad19ce1eb456d8cd10b5e38d45d88579045a08642598a3508ca35bc57285ab0a92169473585a314021e5c6ef87b51db21fcc66c8add114225b42a3854509be139c2718c2311c230d473988d11122240c5cf8995051634dc7968dc3198a09144118b9712a22c7c2b68569097625043f285bd1bda32946e687ed15723b6c567833b069e0dd46728a0f15a61c3c5bb87230b4e1fec6b68b1117723452673cce70a42148c52c4ce78b4a34dc63a8ea3143e29b268acc2d1a292b3e56d8ddf0f6a3b643f987e51b9a334466c89030b421c946de823f162e300c5678ce71da92ec62d78ae511a216ac4488903173e26542cf870d06760d041a28b210e4a2d1c666849f199e33445d8854912da16943d68f2915ba39ac3f98579184622842d1879719b22e5c567856d177616b44a087e5150a0a2c69b8dcd165a370c1228cdd1c7a208c4a88cdf1d7a23845c988951d1a3024452895f12c23aac29e827704ea14fc6058c071d623b5c6ee8cc2976316945cf859f06820d145a38ae50b562ec42d38c390846208c2bc85af1c6a0cec24f896d14ea2e5c4a085ad0ada352461184650e1a) (ReplayFast.packedGroup 6 0x10e43cb889112821c342c6858b0b0e108c2d7896d0516042456b8d371dfe2d046178dc31bc62c7c12589510a920a7c5ca849f08ca15e47528ea3172e302c6c988d11d0e00f46418af1198e32e453583a507460e9c7284e878fca1c947438c2311c222842d08dbd0212240c0d78ccd19f2333c5908dcd19ba35dc76f8e41032a303c6018f1b1c7a39c45c98ce915563a4477a8d651a0e3c1c3fd8f0b18592e562d28dd30b1a16b42d7828b1b8615240848c2f1a6e092c58f8ad70846161c2d081af1ace167c21c85ab03923c0c1138af3172a00f470e84b30a2e11942bc8aeb16f630d46b78af1172e0e8c54d8e31167a15d45338cff15f5329e25d8ca69a9f1e5c2d187250b42353c7724dd38b42169466a85ae9e1f14542578f0e987f16ac0e48c3e9d0b3a142d7824b01fa39ac5a085a91ba6064470f812316c5374e2d785a91ba6387c5318d7696e314545ab831f16e20ed41788b8299170fcc2588c5a9d971f942d387fb17723b2a599c227166608726b5c70d1c9635ac3f2870d0f2e2c843f685a31a2a322c5258b1299171f94386879716421fb42d1859f1c96322c68a4ecb9d9639f2678c38f19e12f865f085ac9aab2ddc73a4edd81463b726c9c49f097e36e461a4eb19d62342a573c5af18222b9a725c7e50f2e2c843f685a31d0e2c647254e13928233b466089510b5a384c46b8d6511ca364a4f9c9410b5a27d44f98d551e01392e7338dcb0fca34547338d7b1625337e66f8e4b156930363f28ed71bc235846068d0a9dcb3b5c6f08d61151a3ac46ee4ab79b3e3b0a679c7e50e4a2c5c3f688030b421c346798e671d7a2adc7448ee51a0d3bbe3f28eef162133ce58b87ed0e1a167c4018e671d7a33cc7644acd96662b32511ca230b5939862d585ad1cc22ba2774c23d0b5e287c2d581c91dd235c41138bc51d3207e46628f251bf535c62c6823d1729349e24f8e2c95d316b42d581c9044e2ba45e28c329d6b131475a4cf9999e33425e1c28b038a07ac0f14c0b8e761ce460583a51785364e7118abb1d02251467d8d9319f13c666398f189c2725444a085ad11e223cc7098c2309ea395c4698d26947b28f41f68b74987f089c5e24cdf99be33b47488c3f1ae23592639cc7318ad35062cf8ccb1a8230126e9c0ff0322374a5c4c8d71c463a444728e8112be2e244b04eed9a163bb275ac1c9044e132c75a4f019da63c02603c8a11db639c46848f071cce33cc6034b119e362c445964abd868e141455e4aab92063c0c74888d115553ca64728dfe95072b9446b4e0d894a3832688c5a9022202a45c54c5792be395c12a816f18ad3b266058d069bb72aec6ed8e131d9234425e2c5ab03fa2f1255acced11a630fc74888d71aca3b5c6cf8ab495d711942bc8cc51d463a946dc8bda97870e9c5e14b898a7e3b6261fc8e119da239476a8e909b1b257c769824f163937fe6ff8ed89bab37546d04a2791c2289c6c68c07187e2e2266cc8a111c2336276cccfb1db2305c4af8961164e09dc5758cc897133c1c5c44cd9912a34244528ced19b2330446b8cf71dae305c6cf8a45157e2ad45414b8999d22e2267ccc1719f1378e2d782871bc536de6db8b209d973b2c7948ace996f32b465b4aab9a123592509ca1319bd3c4e5098f12971333045c44c6b87f20fec26a4aeb987e2baa67cccf9157d2c966758b251d21365e2328d969b6f36dc6354c15962e36dc60a4cad995a2aac5054ed999f63b62505c5ab0b5e16b450581fd197d282e50585ac97e730cc69b4cad95ae16b2693c8d719b12ce659c8d68971335945c44cbf997e34da541ca831991296e6648b2694bf33ec6fe8b7f12a12bae55d8aeb128a364a681c9451a052d964488e3c9e1f117c6cc4cd999da23946608cd9171333dc7118c171d022afc78cc96519f13c066b28e919982388c67b8e811db3305c4b28b2719f32bac6644d5f9abe33e26fecdfd19f1340e6fe89589dab23ac47e4ced91d233b266cc8e911f933466688cd8982f265460b4cc9932a3322754c58d0b612efe20c8bbe9c07380c5514d799af23aa24f4c9e91da936b66d685b0985f30bc2d74e59848e3962631cc630b4d3a1e7438b211a05305660a8ed89cab2e4c6754e4b948a3b5a665cccb0736392a5d4c1c9175137be6f78af293fb29146024a5994b239f2617c28b185d2f865f089fc962736345898e5499bf337c7488f0095871cec1d1873895cb225c4528de099e72044679880e9ac327d44f98e68948b290c5228c2c951b292c5268c2c9b3f27b44f78e689a1322447554e559caa303269ccae31a5531a66348d2e9cbb16c42bc8e5c945316bc5148efe95a71ed45694a1792be32ec7698251142d2efe20f8bbf1a7931be63785ab1a722aae2d8856d093e15e45cb85ad198a34da69ccad70b592e3e1238e2498df10dc6378b8f07be0d042d78d39060e2aac6848ad70b5934262d88b850962168423285b10af216bc2d68d3705162e946a98d45160a02846848ea31b722f6a5c7cb8f1b3e2a342d88c6f086e35841a28b471c6a11942d8857b0b5e0f641138ae515e636e45e4848503f207fc7268ac3168a30d478c852917123c3c20f83f716ca35242d68a5d14be296c6938d37195a2fcc6558cbf152a0fd454f8c9e9ac316bc6cf83d918de34e469285ad1b3e2a342d8857b165e16bc63783d91a722e3c6b08465132a)) (q (ReplayFast.packedGroup 6 0x2dc2659ccb31a8a374c19d83e9183a10e47268ad909f637ba6e9c5ad187e30cc66a8d1115962dc2510c5ad051616ac11381c9056a368c5104eb38b4e1fec6bf8bb9100638f45c98eb3198a30cc554810d13ee374c19d8ea511c238642bc89031c7e06a44ff4e3f904630f473387ad16d622547558b4d16fa38fc639896d19b2384c5138ad11dd93ace2d6828b0b56089c0e482b514423acc25980650a2a32341098c349d4b33141458d450b1a086410d8d590966145c23285791d463a945ed82ef1741374e2d481a91a21368e2598d96967f30d47518b3e9c2f16a470b8da29a9b16b46a68dd3048a16ba6e9c5790b4a16846e98aeb1a9a2844574849f0b5a331451a8d89158e2df4448870d199a1f9467c8ccf0f322c846e68cdd0fda35fc71e87fb1006169c0d988e11d36167c2d7896d15ae09241258c3318822f846458bfb1cee01cc41188d107e222845a98cf317262af46038895120622947328e129b1322443868ccd0fca33e46678a110f322c846e68cdd0fda16945758d8908ca353466287ad169a3bbc71e85a11ba62ba478583e91846127c2bc88e11d3625442d682950e4a25042cf85af12da2b5c07e82490496396466b8c391206369c6a28f0318d23b742b4858b11423a8c4688c0b104639c46168b93160237747838ce9112a306c6f08eb71aca330446b8d131bfd2ba674d8ae90b5d28464a88d4d15d6374c44885a50e1a33343f28cf9199e167c5088db7151633742bc849f0b5a16846628a35158e2df42328c2311c2169c0d98e9b112216bc4b68ad701fa3104124824b143e30cc5f08c8b18b6208c61b88a100e623441f88edb16a62af471e8e71172633a46438ab1026600ec4fd8b490a2e3a8c5874c878b5a039414a8c87140a3b440ab8bd9022607140ef8a311af1321e4818c871cd22a9478389f2958f169c0d98e9b0b1a39ac5a085af0a920a5c14f8bef049630cc5ab8c3700e62b1c6de8bf91e2e393a6dbc57b0b3e16946e98aeb1a9a28442d08e9b12a236243928891128216b43868ccd0fca33e46678c2308ca1eb46db87ed1b9a3374782858d0b16161c7358bd1168216bc4b68ad7120615242ff8b05114223847858edd04963a8c6058c2d10463c0c6808ce31db6234468a8b93112a3aac67488a51aca330476b88d71e5128462d08e9b15d216ba6a6c5a51a6e16b2575c5ad15d6353412285ae9a9b16bc2d285ad15d60a2c14d8c5e993334dc12285ae95d716bc57585ad1932091c1458cc512a222443868ccd0fca33e466787971642373466e8d4d10463b6c71e85a31ba616944a0859f0af2322c5088a1f093e308c5ba8bfb11422df42d387fb07e239c46798abd112a3c4c48188a51cca284c6758cc111c235947118e8119f625b42d682471c26305c4688abf163a3c62508c59f1ba6326466285ad048e2bac61f8c331552169412585ab056a09247928e19120623842d0803d11221c3466687e519f2333c3cb8b211b9a33746a688231db638f44698b9305162c7411381c90af230dc4b68a1112da240c448870d199a1f9467c8ccf0f2e2c846e68cdd1a9a208c76d8e3d11a62e4c2d6828b0b562c741138aeb1932092c2d08249186e091c66289511ba6168c39285a512820fa47268ee90f5a285c5a68d6b19b128462d387fb036633cc44a8eab1c26399445288a1054228445e18a23154938662bc8c8b068e12ac2878bed1c3239fc65e8e2d15362a24281850915fd2bae6e9858d120625b431e85ad1932092c2d08249186e091c662895111221c3466687e519f2333c3cb8b211b9a33746a688231db638f42d185a5128215e477488a115d6127c6118c5d11c2364c4688b9319d233045c489411ba6163448188910e1a33343f28cf9199e1e5c5908dcd19ba35344118edb1c7a2e4c6748cc10af225b464c8cc512a21c942d687ad169a35ac44a8eab114a35946a78e911c46235c4af8e8111ca2e9c76c4b898ff633cc44a8eab114a35947328b8895d71c3466687e5199e1e5c5908dcd1a9a208c76d88910b5a16946e9863d0b1a168c64c824b0b42092461b85791dd222847388465120625b4123828b12a233e466e8e3d0e4a25042cf85ab11a630fc15a81c9044e2c745798db917263c9447084b317ee35146348aeb148a2b0c7838e4b112a229466f895f1b1a09dc5198de29ccb1c942d08ed71bc235847328b191d9532662d28d370b592dd624f857918922b5c1f48bfb16ea148429183c7193135366a685ad163e09142d74b1f8b3e374c58f85a50b4206bc2d68d670b463bfc6a68f050b4e04f42d78e41032a063c6628e331b860a7c14b8549093e30446a5896d11221c3466687e519f2333c3cb8b211b9a33743f68d7f1c7a1fec4018bb912a210e439289410af2349c5ab8ea319162fec563841d07e23ad455e88d1120636f45c98e4f18062fe466c8b591dea3c346838ac3167d3c166628ad7187135362d28d370b592c7e77f85a51ba616b458f8d4d1e092c7e58f85a49e0b16847828579198a38cc2d7850f095628ec7088df50212091c72c8b591a8a322c70c8b771cb63a947518e7f14c23702782c5ab035e3c144ffc1c9044e331471989ff0af211946b385af1b862bcc5608549053e36e42598b57168a2df46e48ac716b2169c5f48bf8963f16bc2d6828b1a5d378e0328c8c9dff16942d081af1ba616b46b3859f0b46) (ReplayFast.packedGroup 6 0x16b466b8d370b4937b66f685a5193216b262fc5af0b5a0a2c0e4824518be099463e4ded9bda169c71785ab15ae16c42d68bf30b4938be71785a49bdb16ac56b85b11bda16b45f985a49bdb16ac6f685ad0b5e0a2c57685ad0b5e09242d581c905162b742d085150b3e089c56b85b108ca16946378a49187a07f47928d45175d30f62d58227187a34cc7144c3d8b56089c2d78ad70b620f842d0859f15ba2f6c61e85870a2a3084124828b039238745c28b870af210dc59e8c7b072631842578d3d16e60db45f88add08ca310c2a285bd09de135a5f8cbf118da30fc0868b2898c333142d581c915ae16c45c3851507c215e423285af18c231746448adf0a8a2fdc7518bc695db34bc2d24ded8b4616942d681c90b5e0a4c56e85a10a2a089c56b85b108ca167c63780fd1bda29245d74bf3839216bc1458e9f044e3a840fe81ff14a215e456e84650b3e31bc5f98f25014235146368db90916310c6b78aec975f31b42458c4315d92b5e2d28d4b0b5929262d0851514913a7e74f85ab15ae16c45d7858d0b522cbc2d24ad78b4a352c2d64e9f9d3e2b5c2d28e630b5a380456b85ad0b5e3a7c2d281091b7e04f45ea8e5f02a22c8c1248e1e9c03072456e85b1147612ac2cf85a71c0238e42c485850b5e04245d58cf09cc716bc56b85a502122e3c2d64e9f8b4a3a7c2d785a50b5a091c7314ad78b4a16a474f85a515ae16b274fc5af0b3e16c41f08e9e95bb16b456e85a91822169256ec5ad0b4a16bc56e8d59168230fc7924a498b3e29245214a3d99da28f45174c279b4216a465685a49d8f3b1c6138ec2996f145c2878e729b4336842d24e259c4a16ba6b4c31f0afa35a2736cf091d9d36862d78da11a7e169a5d7c5b1094a2ebc51d8e6c9b4316bc0848cad1b42168465b8ce50b552d5e51d8b46996f32dc69f85ae996f32dc04b85a716ae168418f84650a2a2d145794cb796ae16842d3831f196e16c4255857b1be92d5e2d78cad021236825d7c5b1094a2eba736c3e31c7133c62cf85a10a2a0cf46788465095639b42d2831f0b5e0a2c2bc8d2f18d235146368b57151e36ac1da8aa7088239fc5bc8a9909252f6e11385af0a2a0a2c2328579021234dc5a08c691a8a31b41258e1f1e3a2ecc5ed8d6f151e0bbc576848a9c5f167c6378ac4971f2e3c2d74dcf94a2028c6e78d258b6216bc6928e2f1cb938961238e24965f16ac2d8849f0ada15e42d781091a4a39745978b971d06169c6ae80a9014e16b45f9cbf30b5d2eae0d785af0b5a0a2c70a8109175605147134a8d9d8635845468ef114b1389e2d78e271c2d2eae5c58bab189a026c04f81531866323a5c9cb9311ca35946608abb162a340c7708d5f12a22dfc2d64e799db639e2713ce270b5d357e6af8a5a9dc33b8467d8c17164e332451789411b052f5e4688a8311ca2f5a52dcc1719da296a6f6c5af052603f46a24c079c463a046764e799a1239e46034b3d8b3e0ba41c78b3c9d9f3b3c6f9cdf31bda3af26eaca5117923752778cd611b3e3a225ebc8d117ad290e5218ef097af2f5c5248dda950722845414bd791a216ac55d8bd71bb722846ed4a3d96fe25446c14a398b6228e451e49e393c627a2569c5a519ce2b4a517c967145d33b64b28a2e982f25b460b4b93972633b26aacd550b61322e64585b0944b289470a4a5193ce294266dccdb16c9334e76d8cd316c93a7e74f8d351c4a16b25e4c0a717913c7625984ab15e5305660a85a498db35147518c6c9cf339e47334c3d8b520cec2d88b85187a3c7451b85211b5933c667885a09de73bcc76a4e158b4a38542d88ad70b59300e6018ab91d5d38562d285ad193238542cf8d4d0b5a16946668e85067616bc07e80e505162b5c6fb8d371bb2351428a8579093e349c7518d87186938562cf8d4d0b5a16946668e85067616bc07e80e5051637dc69b863d1a8a14542bc849f1d4630d466b8d879b0e12f425b838f1c2933362d785ad0516169456b896d11221c3466687e519f2333c58e8a8b19ba169c5dc87fb1bee35342cf85a30f2e2b9c59088a10fda35fc4018e3d1ce235045e685a30b5e16b41458b1d0b4e37dc6a685a50b3e34dc6e18dd1035204242a48b5117160cec64a8b3e979b16a4411833b0872399c3d68bcd112a3c4c5a688a51dae284c600890311c2145424f8e13186a234426084b903922dba600c59f0a0a30047064ed78fca3b5c6f08d61151a3ac2600c59f0b520cec1f98c01193535062cf85ad0b4a37dc6a685a315ce22844488b1d0e1a33343f28ccf15161e5c59087ed1afe39c467c8cdd1c7a1fec40185af05162b5c4b685a7177225444a08d3716be33146a08d370b4e167c2d78b5f0516370c6e881a9021215245c5833b192a2cfa6a0c5a910460cec5c3858d0b0e399c3d68c95120622547898b4d114a35045928ae51dae30346858a8d15663caa592ca130af2127c6118b97164a3ad468e4d418b3e35045ce8ccb19762ef46904b3f8a2a127c59f4b1d9a9a33946fb4dd18b5e374469b4df78b5e16ac11385ad039230fc46989511a9a22442d289410e1a33343f28cf9199e167c1458df7163a304c0f18e610b461e5c59087ed1b9a33747598e610b4616b42d581c9044e0a2c6098df7056a30fc2cf857b14423314619810d13ee32cc2d582271a2216346d182189a230a2c61f8c33021a351466a8d111596))) (q (q (ReplayFast.packedGroup 6 0x32a46468bed1d76084459d8aa5007608540654cad9a5e39045ab8c5f195934be2d685af051639646974b2381be092c5914ebb8b56019475d4a8d8fca2a347634e5d98be39725a1cc5f19ca2d0c69685a7143a2d6418d85ad184e385463a8a1f0a2a329c4818e1b16862ecc47084651e4e28245a18a4d148e3542504cf2b1412355c3fd8bb91142208c14587e5112225046118e751aaa2d1c7418aaf097e347c3d68adb11a21e5c5458d8519a629cc6238e671cf233046c78d651c4637f460b8b27199233b47408d0312a22f5c75f829b048a30bc0768d0b1d86379c0868b4d1ac2367c5658d94947b317c51e4aa198be28f2629cc5f18a536a662f8d2c93eb317c5a14b9398be2e4a625cc5f189616c26ddcc5f1b7530a662f8c2899eb317c67a4cb198be32c25abcc5f16ad3c3e62f8f0e9917317c6454d9398be364c2d84b7b98be2dea61acc5f18693c2e62f8f0a970f317c5c34a3b98be28ea5cbcc5f172d38b662f8e2c9737317c5cd4d6998be35a2726cc5f1c992f7662f8bdc9873317c61c4b8398be2e0a5b5cc5f16d52dce62f8b7294bb317c52e4b4b98be2d2a5aacc5f16a92fae62f8bea95af317c56b4c3398be155c2d84a7198be29c25cfcc5f173d2d7662f8b5c9c83317c7204a3598be386a712cc5f1c49280e62f8a029d53317c7544cb798be32da755c5ab11a23aac77c4ac58b42283c5624e5d9686385472e8a351c8532b65a1850f1d5232b46534a3d9c2a017403085ad0b5e0a2c51e824b049230cc7928d230b4227d46d48aa0947b34dc2d64c539c362d0c2878bed194e140c25b8c5294bf25042d68d0314be28f471d4ef998463be2721c0e5032e390c6f44db19b4236c42218c671b3605cc5644e559846395253dce1514f616b2702c5a70ff63812534cda10b493c7e78f8a6899ef330467b8c071c752c2e6768e3b9c76317c60b4cad9d5232b2763cec7150534b62d285ad0b5e386c5a18d2d172e331469b4acd845a019c5664d2d8b5a0a2c70a822d173e3524178834f1552386c5a18bb309ca33942d384651e4e2e1c28a8c7513ea34fc1e38d2d16161514549848b14a6126459b8497152e077469d8ae1154e00cc55281c114fe2fbc50a4ca788ca386c5a18a3b16ae35545a38479194d27d64fa85ad08ca2d0c69b8ea90492092c6a3822d171a28742d38b591c4203a44f7814117de318c7928d3102462e924fac9f513e216b46388a871c36355c2d384651c362d0c50e8e211d062df26abcd5714722f2c5aa8a0e9c4303a46d0816d0b5a388462a8c6496fb2df462d4c558b5627bc2d6828b1a5d316e2d6828b1b42038c70d8c5b18aa2c347478a2503822fbc5548d2317d60c6c2d049ef9c3616040748da102da27c44f78ce11a9216b4071828b1e4609245f781411e4a11946348ba51a623ae40908c78945716942d68a2b1a6d2b8e5718e149c7733245934ae3811e16846cb820117b92cbe28b84ff04352b6e3d685a51b421f9456d4c27984e2cba664cc5f1991282650485b0950f312c2d84cf5893e16c26a8cd510b6132c62be85b0969b2d342d84b5796ae16c2787cf0f0b612dee5bd85b0986b30d42d84ce199c216c25becb7d0b613c2e78585b0970f2e1c2d84a3b947616c25cdcb9b0b6135a624f85b097972f2c2d84d2d9a5a16c25c1cb830b612dae5b585b096e72dcc2d84a5d895e16c25a5cb4b0b612d5629085b094e312c42d84b9f8ad216c2720c3f30b6138962c585b0940718f42d84dbb8a4616c265bc3f10b6139b63d68e6c9dcf377c6678a8b1b9a365c7734be58a2a2f9465b4c538b620fcc2538c529a3f08b4145819701fa00cc68f8dbb140528262d78c4b8b5a127c6258e15141216940848d3f0b4e15f47124a099c2a0fa42d38d3f0b49312e70a85a50b5e34fc2d3857d082e108c31e849f189616b42d781930822108420b8a09035e39040a38b9f1aa5312e2d08c4b14e22b145aa851514ba35a2538c5a70b420c545388cb09d7f23846118ebe976711945d949e593ca279c67a4a7194e22a1a550caa115492cde0e281f515c12d1e2d88b471c593896712828b166e316a653cca709bd30a60b78061185139160728e44982b16843928daf182930a661481551a923a0c62a4aa1845a2a840148ae29aa3127c6a84ad7895616c262fc5af0b4a16b41238d369aaf16c42be8d56995b16c425a83f318b53cbe6e68cd29b4336845974d6d8b56070c6b64e53811e394a5a6cb4d1e121c3c79787249c2b2cbc70a4da19b4232b42d44b2f965e317c2d5859f15ae38ec2d78b8b0b62349424f856d1b3a16c42bc859f06820d145b64d9d8b5204242d24b6d968e2e5a5c5c5a50b5e16b41238d36965f317c2d5859f15ae38ec2d785a106760ce428a85a90b4a04245978b8b16da2b2c2d38d9d0afe0c7c64b8caf076a0ecc59c4c5f98be2b5c74f8f1d17e62f245288e491c1616925f9c5a91c9339242d88f1d0b5a2fcc2d24f1d9c9216c42cf8ad71c7616bc23285a1067614542d48f1d1b32169c09e8d5d0b4939262cf8ad71c763a7c7244ad78b5e2b5c2d485ad1a96375474f85af15ae16a45e48b8f1b9e2e3c2d685a10b4a16c456b85a915ba2f6a6a5c5a5021238945974b8f95ae16a42d685af171e04242d24dd58b4a3a7c56b85a90b562b746ea85a10b5a352c5ed85b095af16bc56b85b10af20f846f6849f0ada) (ReplayFast.packedGroup 5 0x16ac2d78d970b42023c5f389e70b4939367268a691a86322c71a8d2918be2efa694c0671a5230ac62c8b81038e38dc6f28ca31b16038c50d49e79d522b5c23289e719623c946dc8ba516f60ff45274d979866365a737cad71c2a35242d58c271cdd3a8670a8ea904523a82787cf0f0b4128a62d28a3519ca28a2527c549149d28a656b8cd50b5216bc5ae85ad1452376451e8e5c94532b5c66a85a9104616bc2d68a291b5e31242d18b5f1b422d546dd8d3d1bae2dca6d0ce1519aa208c6d085a9196216b43f287971dce3b6c3928ce7199e2c5c79785a1011e25045cb8c39153a364c4688e251c2a1e5c58b85a3196236843f28be5140239b2712ced31c2a3aa44708c23188e3304712808f0b5e32946848ef91c4632645f28e731b7a254461a823f1d02138c67d8c03161536be56b8ed31c2a36843f2872519ce333c2d0808f1b5e16bc5ae8cb10b5a25043878c151b9a3cbc76d8d37198a335c4708d93184628f472e88d10b461e5c72587ad1a122e4c5418be5140236d269bcd370b5928a651485a899ab2b5c70a85af1a7e1692769cea912052ade55b8ed29d5316bc70a8ad71d5216a469f85a495af2b5c2d38cd51b2e168266ac5af1c2a33542d28a2d18963c4266accd51e2216bc2d58a510b4a38546918f1499ab16bc7548cd50b492b5e56b8cf50b552b5e70a8f11012e2f7456b8af2965f145c5978ae3043d3c4670a8f110b4616b42d285af01fa065c61d4f119e221c943fc85a51b421f946a98a730f5a2b4a6a9ce151aa616946d087e51046399c6bd8dcb162637cc78887250b5e1eb4784879714f63c847444d538b5a309c2d28f110b4e32c42d48b5d0b42354c2d585af143e35a670a80fd051a03940cb822d1ad200cc60f8e531a5607147758a31196a31fc6a48cd6943f1eb450f4ebf9d7e297a50fc7971e221c947848b170b5e16a46a985ab143e228446888230ff2309454688911b1d30962d48f111aa616ac3f288230e4a339c6678f2f11a2309476d8d091caa3aa44818ef31c462c6c75f8a5e9aa7354c2d74b23964616b26a9cf110b4216a42d285ad1c2a348c6a949e79c2a279c4f58d5a9e233c442d44d539c2a3aa44f18d529e233c442d38b5d1df63c3e28a831f1e1e2e0c1788ac49e2338542d38ea91b2e2f747884ea99d52169268cce15056a019c68c8d8b154a2f645da4ea98b5a3aa42d38b5d0b5e396469b4ea99d5216bc6978e41196e32b42d083530b5a39fc6298ba99c2a0a2c2d58ba91e593c7e70a8a1f1e3d3cb67968e14995b385465685ab0466019c0d98d2f196e39045ae8e831d5239fc56b89f514762d5c7168e031736023c6a48af716a6)) (q (ReplayFast.packedGroup 4 0x208c2d18a35175a3cac76787ad1e112f565ea85ae9adf11946b74bd597aa16842d28e151d522ea4591808f0b5a348c5668b3309d6145c61a4bd597aa3b3261acba9146a30d25eacad70b5a2f542d24ecd9c2a2ea428a85ad146a0a2c7668acd09d630d25d4c5a515ae16bc5d485ac9adf2b5c6588d6f18d633526ecce5515ae38543cb8b171c0a208c69f85a49543345c51a8a031542376472e4d179c2a2b5c2d4813d0b4a345c2d74e55984e1f9278fc8a11cd7169470a8ad70b5e39ac2d18d3f0b5216b45ea8f1e9cd716bc1508e6a9cbb397456b4d099a123952711ce231d7d39567698e551df233da75fced31d7d335670a8ad719aa16a42d78a290b5639145ae8b2f1a8638d47378b551b76283c2d08229184e2f9c6eb85ad14560ad40338cb108ca16945ea8b29036638ac554803d15462dac18e8af11e1a02bc56a8d18965f2b5c70a8ea9145216ac73785ad04522d545158dbb0b5e2cbc4f185a516522aa46b18b82945738545158d6c9c8b16b451485ab0b46309c70a8e4515ad39be6138ea915ae385466a85a9145216ac6588e6f172e2f744f285ad00ce0ad46b68e4317de168c5388a5d1a7a385456b82b50b4a3a842d08db11e1d39be70a8ad719aa28a42d68e6f0b4635242d582290b522d746588e4d1c2a2b5c6198a290b5a) (q (ReplayFast.packedGroup 3 0x3422769ce5517523b4c4688c23146a23847738c471db633047558e22984f2ea456b8c271c2a27d451a85ad032e039414680fd045a2a8460f8033185234e2735ce6b1caa2b5c70a8ba91a2e2b4c39285150e46208c51a85ad08ca27d46728da917662d2c74a8e0509ce138c275831b1aea2fac72b8b97173e169468b8e6b17522e1c2d68b4314062c1c5e78d690f2e3612569ce5510462b4c6b78dd90b4a2ea468b85150b422d746588d690b5935be5d48a351add2b4e70287ad15a537665d48ad71c2a395441185a30f2e37642d28b171e162eb428b85150b42023c0d98c31162639b25d6cba91caa37647858797162e) (ReplayFast.packedGroup 2 0x72a8e1515ae169469f85ae9cab16bc2d285ad1caa32644a84e559caa3c7c5d48c270f2e377c6678cd11cd62f544688823146a25042d688911b1e3b9c76d8cdb1da62adc6848ec313da27f255bcf1f1752363c5ea88d1104625042d68ed3156e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x49000809000000040000000000004000000084024000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x49000809000000040000000000004000000084024000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x49000809000000040000000000004000000084024000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 74, 77, 86, 91, 122, 174, 204, 207, 215, 228, 231, 234] 0x49000809000000040000000000004000000084024000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
