import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21c434867) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f63cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe0dba372)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1dc39857) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x18620c21803)) (.fork (leaf 0x1b22e44c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfbdf025c)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca31452865)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb5563234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a626c49883) (leaf 0x148860))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xecdd2254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43a85d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd4da2246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x106e06262)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 17 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3ac668cb)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d638c5586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xcd593242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1308b0)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1121ef)) (.fork (leaf 0x14624c41803) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xda1ac32863)) (.fork (leaf 0x1422744c821) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x10ce12266)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432849) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de3ac578ab)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44888d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe3dc024e)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x120890)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfedf625e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de3a473867)) (.fork (leaf 0x1de1bc2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb956b236)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf05d9256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23bc758af)) (.fork (leaf 0x2022043f87d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xd85a9248)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x109e0c264)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d639c718c3)) (.fork (leaf 0xe21b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb155b2b4)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1298a2)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd159b244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda19416825)) (.fork (leaf 0x14227c4b81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x103e00260)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61cc29833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x11e88c)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf85e925a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc79873)) (.fork (leaf 0x1922a444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdedb624c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15629c51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134838)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21c434865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17e2dc578a7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2744688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe2dbe24e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63bc768eb)) (.fork (leaf 0xee1cc2b837) (leaf 0x13065927a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc758730c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x19222424809)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfcdf23e2)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11b806)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16a2744a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xee5d53a8)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xd65a5348)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x20230440841)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d6394718a3)) (.fork (leaf 0xda1ac3284d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1de3ac738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1a224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcf597242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150870))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe260)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc39863) (leaf 0x128649276))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6d05a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10c15d) (leaf 0x12d82a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3d479873)) (.fork (leaf 0x15224444809) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e821) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023846c8d1)) (.fork (leaf 0x1d61bc35863) (leaf 0x115623444))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e2444788b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x128820)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1021e43b859) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xcb58f240)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x10f19b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c43786d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xbc5712e0)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x2022043c861) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x12581a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10ae0e264)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x138840))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16625449883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x102159) (leaf 0xeadce252)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x105603262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738a9)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x12c651278))) (.fork (.fork (leaf 0x107145) (leaf 0xc3d802fe)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12e8ac)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19623c45883) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdfdb836e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x110619430)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x17a2d4568a5)) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2444688b) (leaf 0x146685508))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12789e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1111e9)) (.fork (leaf 0xee1cc33857) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc6d8623e)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1322240c809)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfc5f13e0)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xde1ac2782f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2644a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xeddd4254)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021f42e83d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xd5da4246)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10760740c)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b43582d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xce595242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1025fd260)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x10215d) (leaf 0xf55e3258)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0x18628c41803) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10d613266)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2744680d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe45c124e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xca58d240)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xff5f725e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239c638a7)) (.fork (leaf 0x108a0f) (leaf 0x13a844))) (.fork (.fork (leaf 0x10b13f) (leaf 0xba56d236)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf15db256)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1de3ac738af)) (.fork (leaf 0x2022043f861) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xd95ab248)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f899) (leaf 0x15587a))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0xda1942682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb255d2b8)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe9dcc252)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd1d9c336)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xde19c17827)) (.fork (leaf 0x1be27c4d897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x131832)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23a473869)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x103145) (leaf 0xc357f23c)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf95eb25a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdf5b736c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x10fe18268)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a432829) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744888d) (leaf 0x148689510))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf24e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0xfe1dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc8589310)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12f8ae)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1de1bc3384f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb8569236)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12b826)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021fc3783f) (leaf 0x141852))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124898)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x154878))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10960b264)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63cc758e3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe7dc838e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x122894)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4d897) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff260)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e61cc31853) (leaf 0x12964b276))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x73066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf75e725a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15226444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10e615266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da394668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c658ab)) (.fork (leaf 0x1021e43a859) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x121812)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744d895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1005f93f0)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021c437831) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbd5732e4)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12c8a8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c5786f)) (.fork (leaf 0x14622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xdb5af24a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1822844e899) (leaf 0x185703604))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x133836)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0xfe1bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xb4561234)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x112a23)) (.fork (leaf 0x13625c49883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x12a824)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x104a07) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x123896)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x105e04406)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0xf21dc39857) (leaf 0x12d653278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc4d82302)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12620c09803)) (.fork (leaf 0x1722844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfb5ef25c)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19626c45883) (leaf 0x145683504))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x110e1a432)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21e434867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x14227c4e89b)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1e638c69873)) (.fork (leaf 0x13a2444688b) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12781e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0xfe1dc39837) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12222408809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5d64234)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xed5d3254)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1021f43685d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xd55a3246)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x107607262)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718a3)) (.fork (leaf 0xe21b435865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe6dc6250)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63ac658ab)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcdd94242)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x101dfc260)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11d88a)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x5a034)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf4de2258)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x18624c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x10ce12422)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432829) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63ac5d8ab)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe3dc037e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc9d8c240)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfedf63ea)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xb9d6c236)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2022043f879) (leaf 0x13de74282))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba16c2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb1d5c2b6)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe95cb252)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd1d9c244)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x15a29416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x151872))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x103e003fe)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc2d7e23c)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf8dea25a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x11e23445883) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdf5b724c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a432849) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x148689288))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe37a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12f82e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xb7d68236)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1aa2744a893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3785f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x124818)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x108e0a264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x13783e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3cc738e3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14224446889) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x122814)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x102dfe3fa)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc0d7a2f2)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x72064)) (.fork (leaf 0x16e27c4b817) (leaf 0x14b866))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12d8aa)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63d479873)) (.fork (leaf 0x19224444809) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10de14426)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846c8a1)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13683c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba354668c5)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2444788b) (leaf 0x1458da))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1288a0)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1021e43a869) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcbd9031e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1422744d895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xffdf83ee)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c437869) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbcd722e2)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x87)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac5786f)) (.fork (leaf 0x12622c41803) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12589a)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c2c857)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe21bc2782f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11a804)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a625449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x109159) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x102a03) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x123816)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e25c4781f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd219422825) (leaf 0x105e04262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23a473869)) (.fork (leaf 0x102175) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc4581300)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfadee25c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63cc71873)) (.fork (leaf 0x15626c45883) (leaf 0x145683286))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe05b924c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x110e1a268)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23746a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3945a8a5)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744688b) (leaf 0x144858))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1de3b4758e3)) (.fork (leaf 0xee1cc33837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfcdf225c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1de1bc3584f) (leaf 0x139842))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb6d66234)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xee5d5254)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd5da4346)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x132834)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b435865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x16224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f63ac5586b)) (.fork (leaf 0xfe1ec3983b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xced96242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1e61d439833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10615d) (leaf 0xf5de4258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4748d1)) (.fork (leaf 0x13224444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023c440871)) (.fork (leaf 0x14227448821) (leaf 0x15787e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10d613424)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe45c1380)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de3ac7186b)) (.fork (leaf 0x106a0b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcad8e240)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x13a2540e815)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce19431823) (leaf 0xff5f73ec)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee39c53867)) (.fork (leaf 0x10c16f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbbd702de)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x85)) (.fork (leaf 0x16a2744a815) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf1ddc256)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x2022043f841) (leaf 0x13e675282))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xd9dac248)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10a60d418)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3584f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0x1478de))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xea5cd252)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd259d338)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x13e26c4b81f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1318b2)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x105145) (leaf 0xc357f2fc)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12e82c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13623c45883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0x17a2d44e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x110619268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21e434865) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1622bc568ab)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe35bf37c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63b47586b)) (.fork (leaf 0xee19c2b837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x120810)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xda1341680d)) (.fork (leaf 0x1762744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de3a4738c7)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb8d6a236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12b8a6)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1418d2))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd7da8248)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f89d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb0d5a2b2)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x129822)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd0d9a244)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4b88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1035ff3fc)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xca13424845) (leaf 0x11e80c)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x110197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf7de825a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19226444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12681c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 0 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1d61bc3582b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3946a8c5)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e434859) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x121892)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x130830)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021c428831) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xbdd742e6)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e899) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10c611266)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d2394628a5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4d62234)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x1a625c49883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12a8a4)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xd45a1246)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x106605262)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d239c54869)) (.fork (leaf 0xf21dc33857) (leaf 0x12de54278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11f80e)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x14620c11803)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63cc69873)) (.fork (leaf 0x1962ac45883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe0dba24c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11161b268)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ac0738660853716142a142998bfa046a14bc8af145a22b214acd7b07fa35f2149cdcd028a373a148c73705150a3642c80fd10c10a2e49a86150de109fe4a2895284ef24c44bc42738d821afc08b426f8c6e22d20d6c1ad12c1099e37d8a190de5032e06580e7023509962d08a030b3d098e4af8663141e1982130c10b0235097e3ae891910850926124896681eb03d408b425d92ca096c4e682e284b70b9c4b2425985520a8c08a425782421adc2fb85f284ab04842fb863b0be5069e0d3896084a720d441b8116848b1fb41224251861a0c3c08a424982061f3c122c7f10235090618583090229040e4b387cb02061f3a11ec2ed05de046211dcdef1bfd06660cc8c52846b066462842338332313a118c199189908ae0cc8c4a829305245b3422782922d92112c14916c508860a48b60843f05245af414f829e2d6210ec14f16ad086e0a78b548427053c5a9420f829e2d420a9c153167508360a98b388413054c59b420582a62cd2101c153166508060058b2a83ff05fc56a41fb82fe2b4a0f5c17f15a107960bf8ace83c70214559416582ca2a8a0f0c165154105b60b68a94831f05b45494151950a063c0a88a7683bf063c539409592b2025202bc95900ad07461ae8968839f24742aa86d8839b0c1408a41c78c161a1a0e0c965087e06fe14482de83531a342fd866883471cdc4b0419f98ca319c0cdc28b12c9066662380011891065e59e8603167d063637f87010e061c1408d87a10f4a25e20bdc1a312c105ae46a896100a225920b0c8391076045a0aecaab155a155c4b14153965e0484598414f969a2d3c0a0c61712c2050430c896c829b2cf44d98b3e82972da45b5816b02ea257c31c896082932d6c0978b5c81bf2c6c58c89ad15dd021e58180df1609002e0058b1516062c14070800b02aa05fc58a8087158a2b54573800b02fe021458a8087162e2bec57e8aef15c62b4c0cb8ac281c326a456d4087960a2c0c55d899d1579002e0cc808702fe2b5c0aa8ac902f62ae40b28aa901c2052c0a6814f02a605240058dfd1bf628e2005c00b148d05260a48a5482a7057452f414f82a629b20a6c14f14f9052e0a58a8c81c3058454d408782fe0554042816502da2bac5768adb15aa2b145638abb157a2ad45518a9501c205440a68a7514ee29c4532808714c503865428a7f150203840c6419982fe05540428aff16022bbc0c98ae715aa2b1c0cbcab31556265c556419395de269456d418f831e298408e8a62831f0534532418d8b6625720bfcacb02462b320aac08502f62ada042c17f031a05540a8814d150e2a245408a7514ee29c4532808514c506360b68a9682ff0594552417b82f605b40b08a9882f70594553416d951e000c5484165953a047c54f416182960554545414b829e052c53d414f82a6053c535415382ba054c52e415d82ba05846fd8df9146d05860058a4482bb052452941558296054453c414b829e052c534414f82a6053c52d415382a605546fc8df7146905560058a4282a70524528415182960534533414b829e052c52c414f829e05446fb8df5146505460058a40829f0524527414d8296295c0a6814f1be637c4517414f801628f20a6c1491495052e0a5814d1bea37cc518414d801628fa0a5ca4d02932564524400b92aa28ea004c00913da002a0a3c00913d6002a0a2c00913d2002a0a1c00913ce002a09bc00913ba002a003c0091392002a002c0051312001a097c005130e001a091c005130a001a001c0051306001a000c0011302000a090c00112fe000a08fc00112fa000a08ec00112f6000a08dc95b12ae25d208cc95912aa25ca08bc95712b625c208ac95512b225ba089c9510015044649f800a821f239c005410d9032002a085c777000d04263ba8006820f1dcc00341058ee2001a081c76f000d03fe3b6800681fb1dac00340fb8ed2001a07cc767000d03de3a4800281eb1d1c00140f38e8a000a078c743000503be316800681db18ac00340eb8c52001a074c627000d039e312800681cb188400340db8c3e001a06cc61d000d035e30d800681ab17c400140d38bde000a068c5ed0005033e2c08006819b15fc00340cb8afa001a05fc579000d02ee2bb8006817315d400340b58ae6001a059c571000d02c629f8002815314ec00140a78a6e000a052c535000d028e2978006814314b4003409f8a56001a04ec527000d026e29280068117148c003408789ea000a042c4f30005020e00384f10009020600384ef000901fe00384ed000901f600384eb000901ee00384e9000901e600384e7000901de00184e5000101d600184e3000101ce00184e1000101c600184df000101be00184dd000101b6264800880d71314004406989860022033c4c10011019624e800880c70e2400440618542001202fc29d0009017614d800480b70a64002404d85220012025c1550009011e0a88004808b053c00240438292001201fc123000100e608f8000806f027c002403580ee0002019c073000100c60388000805f01ac002402d80ce0012015c065000900a60308004804f017c002402580b60012011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x258434683b0828f051c4a1894e85ff25b424282fe876f22c42268964871700041db412582420e5c09481248713047c1c4433d823e16141c4433b823a0e2a17ec8d512da236c17e83f084ff219c434833d067509a6000826d072a09a20b7c12102de04ec0924009801209fa269c11f053507760eb81dc89a30a0c4b241a98352257a267cb1b0ba62c62266c31f139e0c82265c5a313f216a2264c9630dae27ec36a4157825e0fec09a81b10256055a263c68312c10f9e1f3896c898b1b4c4b144c38da2258a260c68512c112fe3438960895700043a544a9908a25aa253c85b12d91286431896c893f21744b64145828a250224ec85912d9126e430896c86a30d444b444998246160a24bc7d112cd12563e68966812b024c04a4493800209a2246c7cf12cd0f161e2896a88f7048409243c9879225aa1f4c3e912d911e61f8896c87df0fbc4b643ed87da25b20d2c1a512c1062e0c5895e830b06144af41818302257a0c3c18712bd06260c4895e88db04842f942e185c22592235c84712d511a6424896a88cf19a44af44658cc6257a231c84b12d511860a3894e85d30ba44b242df85be259222fc6cf12c511762e2895c88b7047c2a1440f8b92257215dc5bf12b908262e3895c83d7170c4ae416d8012133a070c70104cd0106020851712bd02be10480af1646037c58c8b1b164a174c4ae8b0516122bcc0b680c315b502be20781eb160a2c0c07081eb1606103c057816d15ea2b740f283c302ba07840c783e103be29bc4c68a7081c32bbc57980e102d902be0578ada8307060c4af42b385660aec08a4459926a1af41af445792da123c4b6813f029d114e38e85550b49111e5cf86951741097e12f896a887b0e7408a4433801212a426741c792c21a340e344318fee1ffc4bc442d91aa109e4588a2111510f861f08a8283d707ac58642f785ee370a20bc2f71b81103e0f58b0e82bb057455743c387862afa206c68112c1102e4b187030da510266cf8da1081211344b644099b3e235c6d042f1996e0bc465c44018246154c401858287ff2fc43838bf287f3341c3f98d08800b1a840e5811b000a04621f5cc2d03c630aa1f2cbff17e2271c5f943e38ff225e21adc96913460d4217fc28907e106ae0d5896084971fbc3f58978840311140af842083f718ec31f811683c7092c39d895c8327076c0ec811482ff258430a831482ab1934327811682a70fac4b6414f88960d6a0a6c11d0a0105263248643022d03764b186d7140e1b4a043c60d0e021bd2042ccb705fe32e2005c14d07c605240a781651696054c0fd81e3001602140aa817f16562c645968193010e2b6c58d859b1559021e5598ac7010e2b6c58d8b1915762af406e85ad12b9021e56a8ac315a62ba457d80871621078e0f18ae30402037c57b41fb8402037c0fd8afb1626002c59643e382962dd20a6cb89170e0f8c5bb814d16f10f8e0b28b47043a089c106c14b16e5059610683e303d62c4c0b281fb15f90f8e59481eb161a2c0c5828b27163626bc58c41eb82ca2be457b819302db054456f416582a2078c572415183d60f8c1f2816502da0f840a843e582ba2ac21f1c3c315810f864b283e307c22574540852114fd0f8e4b08a8100aa29fa1f0ca7f00a62a02003cc39000e30ea1edcc73000a31d21ebc965190225a415c8c8287ab34d41578d36879f36544648d96879b377c0a38de083ff379c0048de883f7078c57481ff0786055456241e383f60f340ae81e2879b0f0c56143cb92c6246c30086ce878f04d40d881aa87872aec0498abc87832c6458d85e70bc2046a1ddc12302310ee648d86ad121d0ede14182b304d10ec630586848557000415583b08767042408d43b184da09a21d7c54f0db10eb636a8962871f22bc47d88ac871b259c2a9880306dd0e2e2c385070a010e263da854b0a850e1e2c28587022d0e1645f88ae8707154408f87b50ab60a6a1c0c963123a1b421bfcd7b080235f21bcc0fb01f20dba1b8c96301b6035c368436f92ce0dac51287d086db25ac4238a1f10910dae3e4896686d31b344b140d992c20c5406c868286cf022408c43619a0e3424400896686bf241c512890e839b0c040e6435d91562844459435b85120f9a1abc8271052045a1a9c66512bd02d64ae85c3016a0d3e2e6811a83a30d6c0e885a6869b0fe41fd811886970ebc1d68114869310942168976868f1e7c3d4811a868b24641a0434392ce1f3c50f87d0816b25742e180b50b7d0d063e58966867f210c4b5433d8bc617944bc433b90da21a4433886b023617742ef8978863735ec4378d7c862f1ff4401811a862b19fc4b0431392d60fec09583ca861f19640c389bb03010bf6144896485f725b414083f905f30fc44da83ea80a7014c4b242f79b7a36fc48f896685e721c443b897885df20cc418811685db1de43c842e7974a2eea154c5cf0ba20aa2172c7d312cd0a3639b85630d820a2a129c253051909de495827685c725840d689b5034d0a7614e895e85bb36a40a18daa84c302ec13042db9af635f443e887f02350b6608d87570fa50b5e1c9896a8127024c2b5895c85ab336c67741379a8204dc6a142d19b920b42149c2931ba50b461498dd0859b21a44338978855f0dfc4b242a9925a24a44bc41dd83ba258c38086fa854325b414f885910f224b44bc429f92da216c515885e853b)) (q (ReplayFast.packedGroup 6 0x177e0b085de8c372584305849b01da12fa1f7c96d02a627341f746199abe35c205fc96312ce02fc2a983808c2f024c3784605841a089a04ec96102fe185404e45f1892212142f3431797922f42067c8390be102ee68383171a1102ce05d80b3091902fe06780bf0919036e37b80db0de117f646388aa8be725ac412875d117e16ea070c60901c117c63a884aa856f0adc15881148bdf074c0ea81148bdb17dc08b45eb973e1a6c5d045e992da35b414a852b1ae6360c2e343f798aa1d7c62b43f587ee0fd22f3c90d145a242a04ec09d097d172629184e70a4a348429382330b91177637f85dc8bcb17944b645778e0215da2f2c28705f1178e07483ac8bbf045c2fa846c8bbb1c144bc45db99fe344a2ecc4650142119a2ebc8bb118a25e22eac1fb115517262958d550b8e358c6b98d828b8f0f841ea829309d60834168822687eb0fd44bb45c58e06046a2e1c2b70562064a2e0c7030ded16fe2fd845e8b7b000408b45bb867e03a423145b98c1216d638086f881cb03bc07286f88b6722fc3ae80a38f22028c3cc42d992ce0924122855305b116c628785cd0b4d125e122811b0eae125a2d7c96b117e207c2bd45ad885608022cec9670eba24941a0459b8a26232c3c84437886e10822ccc80b0a2616122cbc5cd019516162aa87270b41077630481dc8b07050424e4581924e259a2bfc45f017e0eb22bec5cb0a9e16922bdc96b0a7a15922bcc4850922241a2bbc60d0df115d641c816102aa05322b9c3e7063205040498266851f0a3c3f283188ae322e4459456f92be06144d8818a82f305dc0bc81cc8adb14240a6456b872e0e5408a45678aa2172c2d2456592d6118c23487590ac317fc08d455988d2041419f45578bfe130a2a3c63d0e31150e4b38553098a033c24645418aba1c0c29fc6fb141a1bda29ec86b10da046a29dc91b121110f61cd843c8a7324d44b64537850e124a29ac13908f50eae1d583a9022906060c089b9030514ce0d881b502310be617c896c89e32464412890889d3164422d40f781ee03cc24e44e79a2a33ec272ccdd19cd138e6ae8d6e84633544696823089c3342c68e44df99c633f226ecce319ed136e65e8cd289b3001c65344d79926329a1ebcc93195908ae11583d6897b2fdc60544bb97ee304222ac29b17c10fae5e68be087b72f345f3421f843e2eea0a5c14b172d0f3e5be8b96879b052c5c8421396fa2e420f0c1e109d234320f0c1e109ce33e20f0c1e109ca33920f0c19f09c633520cfc19f07d632fa0cfc00707b632a2003c19f03c2084c0038c5c833f067c64a41e1879a07842708c22879b0f3426f8c0c879b0d9426e8bf886cb0a6c26d8be285370a6c26c8bce8537087c26b8bbc843f083c10f8ba6841f052c1078b928297080c0a58b7e800b1a6c0e18004823f1eec2a4811f0d72159414d427988aa09e202cc4bd00b10ce625d836485ef12ec19c415182a213c20c7c1511612063c1e78b208407054410183cd16150b7616e82f689db0b7427643e187c213b2298cd791b1114be6bb8d888a5b35e46c3452b9aee361a294cd571ad1149e6ab8d668a4b349411a45239a0a346228dcd031a3114666828d168a2f340c68b451199b633c2285ccb31991141665a8cc88a0332d466544ff844a327a0cccc17033113f660c819889f72fbc60144f997da300a27bcbef180913d65e28bda8017002c5d944f380162ec2278cb0904050546278815115c113c656e8af483ff375c0ff42279baa07fa10ecdd71bb508366ea8dda815f02bc5cd41df815e2e62005c0af00162e720b2c1df170102be278820d044e08740578165169113c60ef8b8489df077c5c141ff9bb207fa149cdcb05250bde6dd82f689db36e417b44179b6e105a275cdb5082d0b766c982dc87c3364416e43d59b1e0f821e1cd8d078508d66998234846734c411941379a5e04dc1ea8d3a826f04dc6a344e999ea139e67084e599a2138e65d83eb994a0f6e0cf8c90844b318c112422198c2088210dcc5f04350f5e62d8212833f001c1eb83db18b2067c63443db87b631da1ebc3d7190906666148198840b309c10241e5984a0792115cc2103c1001e270822b000e307c1f58c2e800f001c61e44e19812137e5fa84dd97be136e5e584d99772135e5d1821f971e083e0a58b7a84072c7c0c7414b879e052c10f820f16822c74101414b82962db21e7cb07079b2b74578415d94e2057211dca6f02b907fe11d81ff079a37920ffc1ff1bd908ee11d83cf079a378a1e7c1ff1bd50b7616e8da7079e367216ec2dd1b610f861f08da5079e366a1f0c2dd1b5d0f0e1e18da3079e36621e1c2dd1b5908d611a83d51a7d08d609b8d4a846708cc1ea8d3c846704dc6a4423184620f5469c4231826e3512112c2250462067c638423187b631fa112c3d7191908861108225033e31ba112c3db18f908861eb8c8a8437086c110819f18d908861ed8c7a84370f5c64442138426086c0cf8c6a84370f6c63c421387ae321a0ccc19904260fac61b4213800e3112102c235040a0fac61a4205800e310a0f2c23303ca0fac61941e5800e31020f0c23103c20fac61841e1800e30fa0efc1df044a02bc5a2821a83bf052c5b8418f831e088410982051685063e0a58b6e82bb07941e1815d03c2063c0ef83e089ab18144b143e39a0e34241b083e287e3047c2a385428763) (ReplayFast.packedGroup 6 0x15362ab8962819f1de4067428f89220a3a274c6b30a9a13a2201c77b0da1095603b82548677147c19d437f9af635f41bf8402891b12344b342ab872a0c0414382aa84e31bcc4aa8270879f13bc1e742cd859a09fc39185a481ff231c07f47af8eba22fc3c847a7874a0e9c08a47a58d6a24223d1c5550eba24943ea47a18bee117a1e5c9630aaa1c9c1e547979a4208ca06cc96111aa03623c9c1170292183c35487848f1f0eac320465d8f5a2474356865c8f0f031c08a47858bf211b2337c82f0cdd1b4628f86d08f0303f408d477d8a96134a243c1d7090d1d2e48e86ad0e951dde1cf83a102291d9e4b1876708bd0956039806f0d5209522cdc75d0b35149e29285268eeb0c6c4b64521841e087c17381b91715015602a852112c11c2e68781378e16347c09b47738b4a27bc2d347718e661c62076c0ed0235040658d8b190202174c4ae46978d2e0f523b7c29505b625b2255c3570eaa12aa270c4e1046112ce25989688edb257c0c5898f031116062c089628ed7058c0b381148ed323540a488a88ecf28541b442b98572259239ec05f02311b365ee83ff17ca2fea232c95f0a2611921e3c3c712c1002639e800887cb30041f28bdd17c918d64b688210a7a126a201c40312ed0cee31a833a8c072fc43668bf28393257c1168184838b07140e48976820f041c301895e8ec31c246b1475f8aa2046a202c40510de25b23a6c6bd0e9724dc489431d863e272c18e474992da1284505849e87e3259c05983f08e8f1c742aa85a08e8b1ad448e89128e871af449a89128e83000c19781188e7f04ec1f3473b8ffa046a39cc76509551cbe48d891289ab09340bd4187904224cc489412d92be061c083c12d09aa25aa051c7990146041a394c75d117e1e642d98107820e046a211c423086d1c9640589668e432e7c5d081c3039604621a7c5cb069d1c5e0c180470309054e0a0861502a519ce030811880ab01544b246718b16169231ccd6d0a560f8414985e91ae6360c1ea84eb05a22524338462d896213c22e3c12f023512564b3891d0c890b964b382e5092908ee2e3823b0c59171e4b5823b1aea14c434b85c6881308ec3398409198e3364660863882cb065c5c6896112be2de40dc8165172a2ea22e4c23b0ce610242e445e9847617a238ac23b0b8d14963398524846310243398230878708ec1e141378ce604da277c19709dd08ae1fb822a800f065c1fb815d000e32b210dc3f7043508861fb822089ff0fdc27f4713832e05920a5c15d032e052a057c197015d13660ae819707ee136222ac19702ba11521b2c19702ba0d920cfc15d032e0fdc0cf8cd2879b05740cb83cc843f065c0ae821e841f065c0ae820e8407065c0ae820281bf065c0ae80de8537065c0ae829b17cd13d600584f487c308ec1f042dd84760b72276c23b09d90f5611d83d48a53102429445278812149a119c673046508d63398d2704691c2e2048d528e1310246aa446190221182379c75f12cd1bbe2c6858f02c11bb609e847a8dd704540e686e9850e0c62365c71d0d951b5e0c1802b03111b5611189aa8da7259c08b86330ea20d02368c5870c9215b2367c8b7117a25e205ac95d00fa147405a46cd8e161c2408d46cb8e6a191c38c448d892a286c24646338f661ed408b4331926a2464319432986520cc44bb46c58d7a15e2358c9350c2a1be22e9cb1b0ba62c62357c58b15b51a8e410853d08d11a6611f82228d2f360c6c2831b1ada35c2232c72708c91a560ae8197041e0b9c10f844717191a3e6518965198a331c346c2f119561a266478c968d0f330466182f1191e135a342c29309d60b4433846838de6285437841518e661aec0a846818d5e258a33fc8c70ba919de381855d0de919be25c84b106bd101e437840712d913ce45f88b283bf25ac48c8755067d002e0cb84f303be2e2c33a866f0015077e0ef800a8ceb06e45bb44099a9a20f46a74197967a102459e8b3f0cea065c4b14675825a257a204c96b09aa2cfa11dc40912c905760ae851504750fde1fb89668ce734ac4098d288ce337740ff466f82ca02ba24bc49712cd19b60b4866b887e1082334c44716f1199e4b3855310060daa0a7c14f12d919966518caa8cc724d441789128cc31d343b084aa81fb03f424d456585120dcc1914255822e0bbc30982548137117404d82ba821325ac08d85650eb204243cc465d926e179a32dc5cd0a1e16c432cc9f70b4517062ae85c08caf173c2e889788c8b259c3af855506810b964fc82e48aaf19144fb85568ca7110421046518ac6134a325c7270a2609922abc9630e02155a322c9630e0217fc1d6426f918e09ba131c95f1196180413146078b9e1c8c2d440ff8f2603fc3c8417192c2013c4b0844b027e05c40bd45df822e052430385de81cf117c07384c48b7f258c39385be8c830a1424945b592c60dc42da40fd81fa127223ec47d08ea11ca31fc969056a18ee1b9835a8c73335c2e4cced19fe1722319c821121518be49a857685eb0bd408c4487890e11ca316cd750a62171c315cd831b0a0a546b58d708c53158c0a441bd973e06f45d043f587ea0be2313cce719f6343a0c7c9630986281426241518ac61bc206fc15101be063a312cb9f0d462e82311c5fb0c431c9c0e7461f914e228448441b9973e06e45d0461d9a0e0cd46844325891e0a2418c89db0649))) (q (q (ReplayFast.packedGroup 6 0x1a7c1958121063a1f3c36943838c0a244c36988a70706186c08d47cf81260cf235cc8f70c0a18ca35bc6b70d721b4a302c96d02421844302869e8ecb1eb43b280ce846f10fc4b24229845208dc111479f820e0622384c9250a991aae11482390445181624e819b09251486355865082bb33740ae44eb85260b4430244e38142103223ac24107150fde4b68d6b1ae2138a1e2c4eb05a108ee23a847712ed08c625587cb12c607e411887b70e3a105420f841b03c218fc4b242318e3a1ad420a84190aaa0f1448e845f101608c411680ca84631c7420a8969083e02dc0f0c5550b32227c0c14035892600d408a419790ee08ea061c79f018614820aec7cf01861e7c384823107ee05740cb81e11a3918e643b863888131f3c43b84088d2b1e7c06186948b9321dc2e445e990ee17a238ac8770e29136e3e784da800f1e7c0618709000d14463e7851085ab1f3c16a414b8186052a26cc0c30f3e136222ac0c30f3e11521b2c0c30f3e0d920cfc0c30f9e1e7c0cf43cd81860f3210fc0c30f3e087a107c0c3041d037e06180de85cf1e7c173429b8f3e030c14d400b8f3e002c5e18bda852721dc14942d190ee0b4245cc7cf19ad22d63cf8bc0914b1e7c5df48a18f9e336244fc80b0a2a16822cec80b0b390f1606e83c490e3040c438473592c21cd428f83148197040c065489d84521ec22e2c7010b891326094847a878b1314264858107891a163cf87cf0186328c0cf44ed90ee13b4342489b907a20bc329896c912f02dc4b4488997fa2f241f547878bf21e1a216c82f085912ee25d81e4910f04a40154885905e1162441c91b0f4921f64af8129086a060a43dc8bf104a22aa1bdc37b02d904c641284f2824f04c4093847a90ef21dc4b68dc51276371a43bcdc50922371a27ac79f178213d21f2cbeb07c921d643885a88d93251c417890e8b5316944f885a88bc703bc2f140cb8d92114c2d0809f019517b628385ec90e3117c06584c48a6b04a429a486f92ce1d5c42c479f976a1a045db40fb996e1e7c65c40f981f203ec40587d490d312e4258891090c71d846b948618c8e10b242fc96b10d6118a3a4c4bd04550c86190899f064503ee07d810b0e9121761b989648d5f030c4ae8b030ba6083a101c20301872b6c35780c312b903e607c81050e91216e3968cae90b3259c405855506d5215e3bc877b022d214e08a884b811e0c62424c96b117e118a101c20301be174c582484792d20d444d5473f92da0eac144873e8eff1dfc3c185a08f630d543d845c7865e1ff42e3484583ca2fec607482d905a241a421c61510c91efe20587be906f259c2aa8834827b04f409241e58e120792115c70904550816384820489fb1c2427e41998e12066226cc70909b1067e384819e8f7325b449a87b8906b259c48e8340905b285c48845c78b8e0462415c6470e6a131a40ec7010e06046a40dc43d0852108240cc943128a195a11dcd6b12da08946b9823b0a62357c38a8d5b0636360a3d0c9630aaa1e820e4c96d05120bfc02283e6807700ec0e581c890231cdc30a855d0d05202625488058ab203bc08d43f3827e0fca01ac031006a0c6201bc323006e0c62400c4850922243a3ffc91d0f5a242a352ccb10d1d17662c4871d0e31101e4148784862f2ffc1f283ff062d101620284070231119e5cf86a5174103b62ec80ed08cd1fde39b86150df9138e6bf8d810636356c27142f5996e32e404282f4830f24640c343c5878a041e08389628ebf1d7c4b347f3808a11e23afc75f04910b964b387ed05c91f9e35b86b9022d0d1e65b834719711f964b2844b00a20b7a3efc61308d9198e35686628fb70504307861312c225b422583e68faf112c4b247d38f2627bc2b3409181220dd418c4709983a165460d40af8e1202bc3e88b94815f02bc5d647d1973e2e845c689c117151f3e66787b71999114622889648f9b258c48d845e8f97258c35a891d0aaa041c38e845e8f8b1cdc3e24027804e00940c547c9904a25aa254c96b0952287423447c7836e06cc4bb47c5818225723e1c96d029e112c14489df07d11e864b1891d0e4e1adc3d047c196f20f3c4af8ba9175606e45c582128f7f039c08d4425884a10da3ddc9350d5a15dc2e286f8862b25840a483148def078c11f86f68a8f251c39985890a8d0fe64a381550e66162438c40559a1e34441fc8cf309b9014e02a805312b91ee64b6861511aa12720b5c16b02f51ede183896885cb1d6c17247b186b225da03ac63300e91e8e060840312b91e4e2a885cb0b4d0e961d283a70d3d1e3e4d382228bab24642c844fb9182175227bc4fb09ee2fc45f98be9138e2f723c3c96b12360cfa2c9c963123615fa007c00f002a07341418373063116464848a19122114a62c8859302c114964ae8b030d5e037a015c96b079206240c1802b069908d62928528843708d429441e583ca086a384c0af175d14a63848528844b1c246b2422184420fdc1128ca08e97088464e472d8442326a119cd2304651a7e06287868d3b259c05d869f0d3a0f8a228c44d12da235422889608b17030c2c5895c889b11344b245958e5a258a255c0c30b2a25721abc3570f25004e009878e80eb01d425546a38d4625aa365c5890d95186e30d896c8a87150c4b146d186e625a2359c80b0f4518b63d6874a801323640044557897218b205ac07b0169) (ReplayFast.packedGroup 6 0x172c2ae870308020c8240ec96112da1854491881c924f24742384923926a03f240ec9610e6e25b430a880b0cb61eea359c9630a8e25b22dec4b90a8d15ee4b285c3122109fe2aa880b12d61d7449286b308c6219c13f85a90b4e1c8c28784310b3904be09782f48823202c32d855512d61674492857b0a8103364b5859d019a1aca1ddcd7b1afa0b6c2098411077516ae2de869e83431654338419592c62e345c581a1032a1b542d58595103a1734338492195de2de44af895d1606174c06145618ac20db2483c16302ce241c3b546278c4e04da48fc2251ae52456060896889d722e4676805519fe04dc29184e71abe149c3cb8d710a5613aa488c1db03b2064c3bb89068ecf16543b345bf8d5216fa483c2410c9121ce4398656813f027c2d048f58b2a1b52476c525040602ac57748e796f2257c4b08b8d0372235a472ccab11b1238e15c863b12c91f5e4a38451104a109c32387d6917b0dd445e43339a0e3424195833312ed06865c681a1171509ce201883904e619440b043fb82c20f4e0a4842687a30f4c1e883fb0ce5238660982048b8f059c0b18852866b0cd42e347d78fae2582374c485022a0904374473d806e00bc39e48df9752229246ec1630279214e0e688528bab20942ea48db84b2004a425c289039a19044294005800a2e82185c30b1095004e12080130229236666088b891af084c17348cd92d20c0c31dc63b12d10ae615c8968838b341c684885f06660cac0e248bd811a0c6235dc6bb0ca122ce4578a13116513ae3b08d7f1ae60f0c6c183d509d522de1738bd2913f257458185d30535224e17383ea91230dcc4b248899a0e342430e85c690ef105c168485d8d3e0adc32442cb8596323a2e3c8030b8d21261f587488f9b330445c8ce68f4b003c34f479f8d0e22e2302c9190c0902ce4ae85cb0166103a3c0c75d10911a6e04e861a82472e7c5d0872102461a6a276cbd317ba1b345f2888886cf33cc67684ec863f33ec385427d86460c7c13e83668e8b303c0f2474185ce2f4c5f24673864600dc339473985060c6235fcaef12ba2c0c2e9845489db33fc29184e70a4e1e5c29587611ae6360c1ea84ec8d231e5c10d819680af014c02b46498506124a0f0c71d03c1186e30d878080ab33a467d8cdd00a916fe30987848b57131426185950f3d16764b589250b5d11d623a81148a8f2474331454392d61d7445f8925067d136626c868509b614361788c8e88db20bc4a389330e89107e26b84da883b1d4439c441b8fe2123220ac75b10990fc648e87a481b303642c5426f8a86046a06cc80b01b2257c137872712c509be4b4854712ca143420f841b0832107420a866b12da20bc236859d12c624742aa80d912be18dc22883f104de223c18e851310e216aa2a3c95d0181143606c895f0f4211b43da86330a1a0cea1f8c0d912be16744b1891d0aaa16fc23686371122143418e83f10a8d167635689628a1b03644af87a110ad132e28685cd0995151e081811a88db25842228964880f1af42a3438b8d7e183c23643698eba0daa1a9c6010ecd0c764af86910a1a0d4a06cc0d912d1061e5c5818712c1027e04f85a48463190c3078406830f0f343a040eb8aaa167206cc0eb01b21edc1b4823112d60c0c19840eb92da10fc4b240d981d603644b6843f12c903ae060895c81b31064228823112d60da44b18925113e031c46680eb01b217bc1c5896481d725844128291126a1f1430a855d0c92027431a40d9846225ac4b1892501b201f404085ae81b30da444f80c7119a08c406c834f12c602dc20f80eb0b2a155420a896b104a061c0838876830f162c18e40eb92d620944b189250aaa162c20c841d083e11443e685a9020e17342e5834f0a7a1d7c44788bd116e061c15484a109360d7c42e819b0282122423d803481b325844b58963124a155420f841b08a2182c35185ff01ce224c1c0871d01b203ac4fa84be919b10fc4b2489f888a2592324c8a70c92190c319891290ef22fc12f44eb85ba105c275485f8c3a0464683832f1a11061e3d681868e830b9c33480c28d0f328c4b28c9919561a1a350cd071a1218743a080ba8ca3152c32846058eba0d021b4c0c1016e1a842c58963046225b44ae896b1232155430240d992c625842ff860b01b213040f180eb06d2088a3e7c59504451a8e4b5807b00fe17fc351475f92d61d6c42f475585ca1d7a361c75506811ae60a087348d4310fc4b243698b2a0da234dc69b0d42046a05ac34f016a14744ff840e8c0b202c2bdc96b103e22fc3ae85b1067e15ec361857c89a30d3c2d24231846225a21c1c123023508c64b282310f6e03044ae8419082a107420d82010716258434f8121080618ca118c231070625b2118c23112c62474238c6ad126a179a212c80b0da50e0e21f8964863b202c11bc7730b4e14540c1423192d208c423881d90832107434f84d1092508c6181823712da20bc228858b016e03044ae89631016196c1188935063a18543e280fd0f750c764b0844512c908c6228841b083e107420c8231046e25b441789630aaa247440580c112ba162c05b865b08fa1224114847308ee0c742228964863b25843d186b70d72040c43a85950446078c1c18451046e25b4405891d0aaa25843d186b7083a106441786b9091a122420f841b1266259440580c112ba1094221838b12ee)) (q (ReplayFast.packedGroup 6 0xeea055c2e707b501b601d806d12d20302036c45112c2258c4ae840312da1d944178933123a155408f81170c2212743ee848c80831d846af8d731ae2360c6bf83d5047500ee07c803b0896259201dc45112c603e40368969019602b413f87d712d600ec182830100822574055404192c2258c4af822d0ed60e0429486471076251c4af885702c222b408e851f119204542ba81290082060a01dc0f90076112c4b2403b81f200ec1448964807725944b1806d015a1ad407c891d0be225a406587d712d600ec22889610c8e251c47188ad029a25741ba8037117a232413f883d12be25ac116863b056e058c443414d91c625944b189610d6a09fc294895f10722324323891d0bce20bc41e85f108a20dcc01b8319012613a40b087350a3e09bc0a6882b069a01040e5830f020e1b7c2aa84c2807703e401d828912c900ee065803b12ba02aa01dc06d01f202b44b180cb12d2085c4a389610d6a09fc41c883b0c8e24743eb896b107a17c44af84510702215c0b088ad0e6a147c46481531056259401d837307a102b6065896906ce2574056438f8b2a15ba1b3c0f906ce112c4b2436792c601b44b480cb06ce0fbc2aa8451071d0c961b98324871f258418188e312c60e044a3838f084e0584294851f029a1e343c4883488231f0445243ef80da191c07c8961089625921b3c4b112d109ce66188b884df114422586b907dd032e4b1806d0d6a258c036880b0e3a155448e845f098a032c25541e5854a18ea0eac16104fd059e1ff8bfa80db01b40b381d303aa258c07c8969018e03ac4b5856b03ca25920b3c96902ce0dcc4b2416792be03e4036826f12c625a44b2816302ce123c14481e50b8e03ac1ca896a84df25a44b1826f027a03ac4b5426f818e03144b180eb12d615ac0f289648457258c08186b701ce09ba0f2c48f05120dcc0f2884a8387202c2aa891d03850796158885283871b4c35b877c82cb25845c681b90d09024639e832280db259407c809100da05944b582951ab6258c5e3844b12c22e2c48e86ad038a179c49889271b66301c6c581e5123a1ab44b485e71262249c6d98c071b1609cc48489430386149406041e583862c1406f41c59286230c39584608387346c6798cdd08210596075896280db03e404889630d5a25a42ab896b1ab6128c25c811300da2f1c60383ff17ba249c6d98165114a2f443668c0f03ca346c66e8b790e2602bc45a8bd517d22ffc60982050e960a5427a84f7033208846b68cf312be362c4b28ca3089632bc4b08b8b0a021a3c13982d511422c141b38ceb01be22e467f82130d0e148c1158527097a18e41f5876105ce1e5c5cf8ba11a26070c0e241658f82059406f82731609105e1a783870b4d0386292820301562bba048c0f912c6257c4b480e101220e4c075896a81232594144809081c325a407c896506061214228828908960dcc2b283190872024c4b18417051212142aa852112c2100c4058737123a12341a0810301c21b4c401875102361f6c28e8314887325740604417872603ac4b5441199462de438980af09ea22d45ea84f703320ffc5ee8be917fe304c10282211ada1f0410988a517a21b3460781e50e9632bc280868f05aa22842e48ceb117233fc34385230456149c25e85e907d61d841738797174217ac34e8d1285a32094279423b85ba0f0c1498417043a0b440ff4091890a0c0c048895d09622474243844b087211241b9856512c20c2c18c80930962075c2aa880b01d6100c246896b0d6e0cac269823b0da608a4090841089d7041c2344411856e241a096c185025a1d9a1f8c1590a690e062b184e881f325a407c80b686e3160443842618b8a1b7436d80fc81f325b441780f912c609844b6427f928e0fc2130c91d128e1d0a07cc0f90b1506562a08577023503e64b6882f12d203e44ae80c0822712e4258891d121103a64b1891d06e2126c07480ef070103e64b1896d12d21acc49380f903ae044c4b1896d124e031c2bd408793fa021a089c96b117e202c32d85550822033408985a90e5609fa07cc95f08a225a4359826102b6258c4b689270b7a202c32d855501f208fc11188eb0b2a16a4356887081f3257c2288969180e1acc130815b12c61554290896d0b7a202c32d8bc715de080c3e088a517a233cc5ee86cd181e079435689350dae06544b1880b0cb625b44af815b0d5a24d436b8b790e2602bc45a8bc717aa2bbc10187c1114a2f441f28c07182608143668c0f03ca1d2c5ee81b907fe174c27a84f709fa08842aa84eb123a25b433d867901f21eea275cb8d11ce0fac25e822b19321a9465888a10a02144427541958c36215c45788c912da24d44b186ad123a2de438980af116a2f1c5ea8aef04061f044528bd107ca301c60982050e96257c0ad81b907fe174c27a84f709fa08842aa880b018224841f584bd045632643528cb11142140428884eb171a03e40ca44eb8182258c1ff8bc716062bbc4b68d1b1ad6362c16d86611ab613aa36bc57d0aba1c0c2ca86f7044513ae4b28ca30d0e1364275466192c6155440586048c3725b435487df0c2617d407e8677023510062ca86d684c3258439b896d0c2a258c405865b080225b44b0861512c61554290880b0cb6228c0a487510cc2171448e86ad126a0e043ea87f7093603a413044019122207448e89350f7211c430d819b0606) (q (ReplayFast.packedGroup 6 0x25b44ae8b030ba61a1402a81371abe35c431583d505ba083443b83c31afe0fdc065815c842f25a406041cb92be05fc01d896900da0c444b2843b089e25a415284b102b60dcc42380c7018a0b5c3bb86ab08fa1ec20cfc6bf032f1d241ff8962810b35ac042896c807705fc4b489630d5a00ec27a896d0896259201dc40902fe00ec0cb844b12c9065e603895f03722de438987b30f6a05245c68b9511be2f740578bd717d20c5c4708963178e2f4436687450e960384473837519321a9400584f7044232c4280833f104a1eb46798db312da24d41dc88a71b16065c4b183ff178e346c4b48c0712be06e45bc8915016e25745818aef0ba6259465184ff09b20c3c02a81cb19fe04dc68a85230d21065e603895f03722de43898b8d172a237c5ee80af17ae2fa418b88e112c62f1c5e886cd0e8a1d2c07088e706ea3264352800b09ee08846588501067e1ab43d68cf30f6e289468d8969191e2594139830f19fe148c27387970436065c09b80551946135c26d8cb7197203ec10b87a915de03042a68b03033d10260bf803b0812112c4b244099ab625ac603895f03722de438987b30f6a05245c68b9511be2f740578bd717d20c5c4708963178e2f4436687450e961ab400584f704421eb467987b71b66346c4b4896d1ad624d4417866f06be229c6c58965194632bc280868f067e07946478c97071e2bbc10188e706ea021613984d7061e33fc29184e70a4e1e5c0cb8761026e35cc02a853109b6021438a438f92d202da0f2cc0717ba2de438980af17ae2fa418b88e112c62f1c5e886cd0e8a1d2c657896906e635ac4b68d5b12d633cc68d895f02b624540f282f1054a257449088470b160dd44098c991956196c1c78408807700ec4b1406d81b201b201dc65d0d5a247430f803a88ab258c22a83ff0e910eee0d8876c871f257c1dd82db036a00f41c785668a4b12d44b445218eba1e42288c96d105e039216bc1d903b60964488409d92c225b430a809d01731bc405c86f883870ac4324417f8a22070c4b482d70f6a258c228817e84a71cdc4b6861501ee094a145c969016d094e31486f081cb25b449a89610c2a0a2c358809d017302e4072417f92da24d44b086150f8a03040bf809d0f76257428f82528a23070c3d987b50292258216bc2d70d5a258a226c7b50f66240c47f83d288731ff443743d997a21b3216bc44d0386258421c896b05ae20f44f283d90f6a1ecc0a489690f5a109c1c288ef0242183c4b2869f0f8a185c00742d7887225ac0e187b30f6a11344b080d902920b5a21cc439072a25a41cb869e89eb24d43374439838625a43d987b70f6a258406287a3022e048442e896485af20944b487b70f6a22fc1c282970242259415c86490d3d070e0e180d900d9070e27a81c305ae19744b142d788720b5a0e1c96109ea14444b1896912ca01d406087a30d3e257409085690385144627a865d12c513fe4b28ca305e223921c2c857070901d6158807489fb152c48c875d10160d02072c49b01fa039408d44f581b200ea1bacbdd06e913ae4058836843b157437d41ff843a07fa274c489048211ca26fc9630e021aa42fa84c2897b162c2ca85a889770ffc25d44a383361f74191441b8aa6106a24cc0c112d101f603d807c881b215420644978e9632ba097c12f068d11d61a58474892715443f887d4844f185407e420d841a089a185c489061512462a5834088db1b343a24461901614243a3443981d6258a203c0df04250fbe662830487a3056c34c43818d4e17621bac963178e0ffc4244367991e09ca186c66511b109ce1eb82731946135a002c005173d01d61868640801b0044006873e80e301c403b807486b71c7c203422189fa08820ccc19904410a4e0cc84fe843b0a4c10e420d8526083219fc8a10a210c3e4508cec860b228467540af815e22d2102cc1504090b9e5d588a485a7124449d896c859f285c35b427f8fce177a0f2c1e512d109ee302896684df208c2df42318d5208c2130c5490a4103ae0758966819f1ecc067405580aa259a122c13d09d61bb211dc15510ae22b210bc2cf05a60d6a056c27b0925021665b8cb9010a02b46c1419f8782180c0cf40f98e621a9c38c406d80da25b401d846d12c502d640386ce80fb257403e80b480db01b405b8968819b25ac45f875d067d01b64b6803b01f2162c01d806d019a114410b80c112d1085e0eb823f1016257c0ad896d12ba25a436a89630b2a155432d85a9042e20bc4b1855512da24cc35680e8842f15544058245069e1d5c48e87d481f324cc41789630d5a1ffa066c03b042e25b401d806d12d2033407c80c0842f19744b140f992be20f44b18555106220cc405815b12ba0e1c290865b05de0474284896504ca1e4c2ca80f912ba15542b489391016078c341860d092d03e636a81d90326170c1288648819b25a44af806d02b600ec22889630182162c2aa895d0a4215a44b689391016196c10b81e304c209bc07c811d0a12259413285a70b2a033436a85c31221085e405895d0cb61554290856912da24e434182170c26183440b881510ae03e420e850904ca181c20b872b047509be30986a90de908ee3b182f30941085e4ae856912721a0c22e860d069e09143b187e8839733a466e84de82a71b9437080dc829b157c24c40f990ae107408b40cb996e32e404280ad8f52) (ReplayFast.packedGroup 6 0x251c3e585c911ee00bc327864d0d7616aa0a8c9630e3a0544039807707f105462bd8963042a08440e58129099205040a8802f0bba25b20e5c89712d2258c353869f0002072c08b87b50ca1177638e894707f21ecc2a3402f82de00ba2bdc89712be15ec4b145d986e60d420c5c9690182257406382110f96202c0c58969018225742af8962831725840c5869f0002251c442896d039a14dc2ec82d10e3a258a2ecc49512c5097628487ae8317251c0b7888512d900be2af8960804f009c12e802f031516262aa867089f70e8c2c4447983360a243dc440592ba1572113c22712d90bee24786ea850325b408c82fb050225ac23c8919104a101425d43cb8eee0454120838f84da19221c1c75d07060ea2064c0b7019216621c1c3830f661ed4412838f09f623f41e5438f8f660f2c3bd87e6870715744ae83770a4a1edc31f896486ef1664393855514060e3a131c95f0a26098a121c24308860dda134c83104d106b64b081ab132a06b20ddc625070606ea2e4c6bd0ee1171e0c984728b7f18dc41788d511610f660eb8963178e0f620a2c9250e0a1fec44081448b5b258c48e85550989168e0ec84c88b1310bc153866a8acf0ab4188449392d61804460855881db159c30080ed0925160641283b88af716242cc4577891e214a2adc5770f311516244827c88b715142ad845a886f160421b41878406061a061c6950186257a1b1c967101a0d8a27ec7b509f90b4635e82d0837b06f44b142539422094a1fcc6bd07f1087e15a85a282cf087c0b34535843e14d22afc6b50b5913ae03b857a8927157c4b5425f8856097a20ec2b509250dd62258374840b0a9c102441b8836259a1d4c4eb12cd0e06399838084d31eac20e41c5854609a203ac9170389006e1d48074802f006c00b81ba803b008400e81ba8ae3233c2b842378b4a165411b4557918e18dc14b435d904a0d72014c2e900520b7a0c0c18112bd0d16379834512cd061e0c38556847b08f412d457992da15e40a7425b92ca096c4ca82e88533230414c45ad928e1b2a0c5c02d031510f621e85ac8af7257c0fd88c70af516f64fb84328b4712d41d2866a8b431ad448d890e8b3705cc25a83a50ca5164e4b1891b0a99160615a89648817102c4b1457f8092069a1f6c14107d915ee2fb846487e70e4425a82b507e515de4f887948817153c20541a5937206922bac71d0b461694287854f0a790ebe4b2844b00a20ebc3f2456792c61ad44b186010e36164a2afc601123611a2134c28504d110de4b2837303810d2631e85fc845305a41148977069210da2aec0c112d10d7645f835c8aaf2e2c4b0895f16ee111c46b45538fe60f9a2a5c4ad12d114d60b38744808314ac02045318d6a1cba294c14102a10a6e4b681b1036a14cc140829a8a0b15fc2f1811a875f2744170418d875e1e6c0c6422d8b2a08b42d0424f92c2056c12744db97a22fac18b435392c61c9c1a941899192231c0c4408d92ca0a241b987e5011a0ada26cc37309af0a2401b44bb8f0225aa249c2b910f5120e339834d0f92200214dc67305f1059e10184ef172a237c5e9829b02ce258a12fc8c904bd12064ae80c088c3202c24941bd86ca12ea0ddcb9f17421c844af844712c206f40dd444d92da15ac17c443b926a157437e443392c6246c2614409885e19b21f9c42b0cd90ebe2ee879d03190e3e40585130b3d013e1b98049009e0734339437786ee120c21941c38602070a127c7c7035508ce127823285b3247416c43859016166a14cc96b0a7a11a43af829886eb123c14483f2862305cc25a8420837706ec08c42d7823208f402482ea84f309e413841c992da12140e4423389020dea10bc05300a20aea102c42f040100364b6848500190106679805509ce04dc119804082ff20943a6408597f60812036c703075d00ee228803b010a01b410b817e85a31ed41fc41cb8b1e11820bfc7b50f6605540e5406d82fe01b42258964842f05fc2228964810b114401d817f12c62474042896d08962592042c6bd126a1b2201dc17f0076112c4b2403b82fe021401d806d12ca11140e541e5920623fc45441cb920623fc213415d94462162042c96912da258c35684f512c601b43da896d007605fc0ae896302fe01b43da896d1b6600ec417808502fe11144b24085810a09bc1c240859b16301c4b183ff17ba2de438980af178e2f545f48bff11c2257c0dc80e1079e237c5e886cd0e8a1d2c00584f904421eb467987b71a3625a46ad8965071e02144b1895f17ba2de438980af178e2f541ff8be917fe002c27c8c0711c208840dc80e1079e237c5e886cd0e8a1d2c1788cdd0a0a0b5465181e4810b323c64b86a51962140419f8ca3010a0dd449080c082bb25ac410826f070a11144b240d5998a0cfa01dc17f0076112c4b240cb8b2a1efa01dc0cb007601b40bf8965088a25ac4b1892512da207c06680d30f6a23fc42b82d0819725a401d806d12be05fc0dc88ed1a36072c64789651946111410b8b0312ba362c6038b79079e237c5ee8713015e2f5c5f4831711c2258c5e38bd10d9a1d143a58c970d4a002c27b82211962140419f83ff1ad625b42588905126a1eb43da88ff089a33cc5c688e7016e0dd4577827310160c3c67f852309ce1e5c10d85d30d0a015409b82251ae614c40658d5b05a2215c2c580d50cb619dc31a40cb9ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x11240b6423392da2354288416f92c20144225816e843f11e418c4217835e215a104c9670f5a1252045c1e10116082210ac8ab057205fa109c6c10ca1081e15684ad0841012e1538173009504f62f7813d022907ae427840c83c319642d341c18b9e1c8c2c441bf8c1e095a0ddcd070ff234220c3cca312ca06ac285850d0e59057e4b3815f01b105fe4b28373037d057e37983408267057c44d842b104a25aa098c26d068a25aa067c9611716111c0b54071900a0db2017c8bf0ea60bb2011c969005e25ac4b38919016e03044ae802312da207c25588bf101617cc3af834f08a6258a029c18707d5010e28e84e2807b257c02183ba807304cc4b04027807a257a011c94700a6008c34f89688047004401382af0262008c103821502fe25842258039005e08444b4821f00e2033a098c121005e25ac01c813110ae13f44b3413192d62084098885103f2259a067c96b1042257c31e80ce82ff05fc2af896282ff25740608968807300e44b480c112ba157c4b14039807200bc4b58961104a05fc0a7813b0d3e25a20bfc02f12d60b4c24285a112c5014e4b480c112ba05fc017896b004e085410382b10602014c2af896280a7014c16984850b02258a029c289055e00dc02983228133112c22b8553012a0b5c13c8098835f1e1c4b541ab8a02328c65741a78126171429f41858ac60bba0bec11504821ce20bdc203042505be4b0813f09a9016e60383d90e890136026805b064505ae5ca88de82a308f44b540ff83ae0f42076c4a50465035e49987ad122502c626386e70981029e4b6849f1452129a048c51301fd00364b6844b0019017e153816e808b2fa45ff4039807203044b4403992da00e4022895d0abe258a022c9610896259201cc03912d1008e4b283a70f4e0acc01181c0807325b40bf89650512257401382af005e25ac10a8207018a0d6c0d5895f007225742af8962807300e44b680c7018a0eac4a3883d005e25ac16985a112c500e61918037008a014c1f48039056d014e4b2828912c2096c225805f005204641e3835b12bd009e4b480c112ba009c2af8962804f014c013802f095625a4060896312ba251c49a896b104214c41c080f30121026e23381ba812325ac48d895d0e220554058809b014e1172029c96912c225b4029844102fe009c017896b042a084410384ab018e031406083a512ba1af43998965086e0dcc10f835b042e20944a381ab12be024c038828f0dd20542038c17d12c1014e01389690182257402980f312ce0b4438e896280a7014c013819b12c205fc4b68947005e25ac41286c505f225a4060895d042a081c0d5835b12be2594022c96106e6112c022818b0ce5014e4a3883d02fe25b4013802f12d612ac4b487d7018e031406083ab12ba1af40d5873301da21ec326864f00a6045c079888312c5014e4ae85630712259a013c0910956081c10a802f12d605fc013805312da035c4b480c1074a031c06283ab00e102464ae80c112d101c61ad895f0356251c39986bd107a1f5c076813110f6193432783c712c22594144837300e20aec10b82e3034e0b841ee809080e3158c08b807112cd03b64b082b912ca0a241b982df042e024c0f0831881af035c060896881af25742af896281a3235442140a78b9616ba029c053005e25ac435886d095625a405b80c112ba1c941a7857512c5014e4b48027107a014c05383df126a127a053c02700a603b44b08215040e029c17180c1035d029e41e893510c9014e0768947004e00bc4b58215040e12ac0b581eb12d20304029891b12c5014e4ae896b117e050441e846908c6035c06887590ea60d3c0c2805302f6106411d842711660d24388877f014e11720fcc96b123212ea0f5c0b712d105ae0a08961042a081c0b582e3035f12ac4ae87330576158c4b185dd12cd06164ae873303d503b64b480c112ba157c4b14027804e25844b480c112ba157c4b14027804e25a2067c96b12c6246c4af88c109261c6c076402792ce00bc4b58965104a05fc060895d030a08540fc8919019e0334083802705a21c744b140278d7a20944a381ab06e61aec3a1891302aa25b42bc82d3083a112c013813509b20a020d5c303060e259c4a385d480c3018416b4133826606c40d6418581820d6c4ae4181820e06020bec13b035605f423d4049809206d40d7403d807a06d40c2417f805e25ac1fc896702fe24944b143f98f5a259a0bfc94702fd0efe2848264829b15440a643498e1a1c3c21342e380a6114433e817a847b118c503846a82d711440b5402f92d2031c01780c50eee251c2b5896d107a11644b3421992ca0a9411e41e185a605461af8966808f233c250402f842200bc4b480c112ba011c0628965056e0ad415c8947105e0d244af886112c208540a889670bba258a0e5c8cb0c021192017c02f12c500964b081b5004900be4b3896901822574108896d018a011c3e5802f056e2592012c56f004a0b8a0b7c4290cd5054626483f102de14a2025c429088a1082023c15112cd010e02380430359011602580450359062e4b081b50afd05be094816f0a7105460a8895d018225a20a8c18b112e086410a8211095607e42bd8969018e05444b1855f12c20fc434f855f12c20fc43e584e903c20efc0e18964815b09ac056414d8b961fc40a6415192d2062c10884ab12c61c740a8893512da) (ReplayFast.packedGroup 6 0x141212cc96b103e0a62042c3ff0109080615a82008483259c3d6824081f723643cf80fb04b1090e24b8242831f325c0c7402d92da123c01642598782115212bc2b50879063e07081f882cf2594144837d075d03764b1892501ba063c0b384c28167040c059811a84a70d7c0098912849b2e2c4b08b0315de174c1e681aa84870fbc34680fe84830b644b3423d80522f2426d423b90260d02119c7cf081508a606d88930202001210cc4c508be165c2d44215901609ea0d5c95d1606133c0d54207885e081a109ccf300a9082e24284d684070bd44b240ed83e603b2067c0cd019e2de20fcc0ff03e7328c65541e58a1204f20dfc9670f6a12420dec2b5088a0c420d5c8b70cd2034a0c0c4af07321082066c0cd11be0b9c3e8817a82df258c1ff884482cf16540c0415d823614f420a415992ba2c0c2e983cc82ab224c33a80da829b14cc193832d0f8d052e3938262828b258c2aa892506a500b6016896c827b10944b3409d813a237c17387d1080d04960928966825b034c45b8b79088e08ec5bb41258eba24940ae80ea806300c40a540ff998e0c1207accc7061d03b6663833e81cb1d2c0d540e18e9632c206fc72d035502be0578bd6801702bc00540c381860f6a06dc0c307d5034e0618bd2819b080c1e740a7840613ba04ec0df079d026634d896c812f0edc10a40958ed604f2039c23312c100f601e8960804b00944af406f84b20f2a035c167037901a607a896680cf18c40df4065889e03b2031c2a3071d01761d085a280b3056409240578f6a084a027c77904d1013603984ea808b18cc0894041897225a2018c0df09dd00b609f87c280532f741ff8044804f1c0c0a64013880a258c3da88ff00261ecc0aa8380802700b44b18029004e004c0908969096205bc47b89050f5a28943db896506e62334423858b0d3e204c2aa82830cb600c407f83210b2a10e443a40318aaa184c26f8677023621bc1bc87fd02160c8c24280a6805b08f40b7802712c61eb40148013024228943db855512ca25a434f896d018a031c1d58537090a179402e82870932056c1b9844b09b21e940e4804f01320a0414d82eb076a00b4096402992d2004c09080c5056e2592013c16f006205a44b08013024225a425888f7120624143d687b712ca0dcc2ae82b5018a031c34f8847069611d4141802712ca0ad41b981690962121421b84fb087e0fcc026827100520102013c96d11aa009c15a83730962075c121832109d2018c03280670451009e013809d01a6097a020c27500b2015a018c961002625a448288ff0f5a28943da87b30f6e0524018848500d200c40208961029210b2020c48512c20484037896905720fec22880c5018e1a7c4b283ab050e0dcc26c804105f901a60f2896509b201a44b2828906e61144242812107260bf41a6802905621a7a034c35d12d501062a98029090500c64b08149085a25b2013c9610e6e0392009c8f712062414120801312da01043da8857047a05bc12087ad0f661ed451288ff120a240c47b8633019a004c018896d0ed22e34013404192c2094c39b88d501c9009e4b484b101c210445ee8b790e2602bc5eb8be9062e002c27b8c0711c208840ad828b122a248427687450e9606ac0dc819f19321a9419f83871ad625b46c58d1b19e6202c284879312c6155403a865b045a167416d84ff086a0c3c0138cff1112148c2738797043614ac034880b070e258c0f085550ae215342798041082d01a66ad87611ae6360c1ea82dd041a21dc1e18d7f1ae2357c09b8d0f19f63374673404191a6051432b403192d203842088bdd16f21c4c0578bd717d20c5c00584f7180e238411081b91ad625b46c58d1b19e6323c42b872d0ed206ac5c688e709da1d1464b86a5067e00c44b480b680630e1c40585090f5e1e4c6ad80c11606067c139830f19fe148c29385d315de258c5e383ff0cb61a1416d804080271eb4120863312d208f40b788f7120a1ed43db896500260ae42e182b1054a202c28484030f5e25844b5815b024a1a7a009c96912ca0dcc24282890632024c2b284d9023a12c424c88cd108e162c01880630756025404b82f7067201a40ad820b02c6258423980130a3e1cdc032804d081e036c0fc833680d304741d5881312ca0a241b984b100d2100c4b0825b0432112c15f82c103e60f1a034c485023a0d8c28488570806019c03580690f5e11cc2e3896b062624440fe826b004a0462092c13b024907e63fe834e83e707cc38b40cd8c6625a4258816f120628943da87b702d209341d1896506e60ad427d83f30cd6211c42b80cd03f225ac46488130a1220fc3c8424d92ca05bc0b482410c6604744b484b111ee240c48287b50f6e0dcc15a8847018a204c1a5809d085e2324215896b0a12215c290422d90161424116409d840210844b0845104a61cdc04e424182de25a412081d70c6612c412684030c6509364b083d10b2a258c2aa880b077d09064b480b6847b240c47f87b50f6608f415c89690cfe0ad44b2423d92ca25a42588905144a1ed43d987b706e62334423858b102606920cbc365032d05be0b7895e834b258c39385550b0a17b422f416f8f661ed447f890312ca0694202816f06ee258a0d2c67f0f42215a0b7c9690606152c31f405192c2112c09f816f049a01440d240f5924a0da2054c0a901e908ee0dc896082db)) (q (ReplayFast.packedGroup 6 0x258c4b380c8817f035c006890111fe23ac2598963046610ac0b489670aaa202c120896707521d5c40585550b160d3c1118237020e02fa120c95d0f1e162c2ca809f02bd08ce4b1804f12d5035e4b180d7001a25a4060895d11fe23ac2c5822b8836088a06bc241001a078c48088ff0966258c115896512d20dcc4b3880b012a0ea44b38751101603044ae80d712c2162c111845b0f262354119424192ce257c4b48963019108ce0a4822d8f061e2414b422b92d6013c4b141e392d203040f1895f12c625741bb896683c7078c4b480c083c700344b488f1120223fc4b1895d03c6056c4b087c50b721704111858a83e707cc4b6422392ce0ea42aa880b0eae0cca0f1c963001a12cc475890111e2257447f822b12ce0ea42aa880b0eae162c2d8815f0236088c0f185b4845717040f18232842f153c18b41fb818a0d2a048c5130e4e02440fd40ff92ba2f7407f826919be067c1bb8b78834725ac2de825a8343259c405824082bf16544b385551016004c48e822d0455035e4b385551016004c48e83770206257c1a781a107a1021e3568935010e18ba055c5cb0a9e15040f184bd0445013e4b3855504290036006896480772f1c055400d84e2258c00689670076257a006c969042e068c4b38963123a004c006880b0aaa013c2158169056a057c0c0404f8182257408f84b10aaa094c027830501ae25842c3827a84a703044ae891d002615541d4848d0ea224743f0802d12c2100c17087e704a509ee11683d0842f068c4b3896912c6004c060895d023e04264b5875d104a22fc10b8108834725a4006896712c6004c0d1896b10161b442a38095802625b41c98289092a0c2c0e18095018d068e009880b0aaa09ea084c80b12d624943ae88bf0b660d342308108801b09c44b38963001a257c01dc5990b1500364b18967007618b44b4891d0026198c41e880b0412070c0d1800d0d3d068e4b082e112ba126201dc96700261b444b1891d0cc625b41448485123a004c405855512d20c0c25885650b16032406280c701820eac4ae84730cb603ac0818495091a25ac2e2803b065611dc2b981a312da0a240ad86ab06020fd2091c169085603640c040fb91b2020c57780fb11b2007c09142998c2a1cdc14c402f92be00bc0e5414b8296257a0fdc11b0a9e09920e5c1cb12bd00be289864b005e15240fd435b862635621a9c80b0eba22fc2d983b30ab508564b3801304290d3640588271052045c12ec85704b906fe4b383850eba202c48c81bf10ad0bb61a78879069905565778b03025e055205dc0bb0a2e356c4b5876f068e0bb21a6c873069d0b5e6ad82d712d5094613981b4838b031c34f825103890c460208310866716c408d42f592d20302140c4cb0235012e257839900950046140801106650a061b982ab050105e607a817789ca0bd202fc39100be05dc0bc80630d3d0d260a185da868b235414688570aad0c160278304866f00ec174432d95de0cda0accaef12ba2c0c196412f95de0562080cb1b163204042f0812e85db0fbc176434192c218dc2ab88570716183c32a84be867f035407682f10d110ce606280c7066508a6449866904510cde4ae8b030ba6014a082c10506d50c9e679826305a20baa16fcd5f05be0c9c15d820d0d2e0ac2199c2ab012908a6577822911250cb62e98684845317ac06d822901020f02194cd6105bd0b9e11282e6864f0b64297831b1ad90c5e2e585a886270a543ba43119a360baa16bc5190e16149c16b40cf814e033a187c82105b90c1e49b87fe860b052421642e1823e100c0b042dd923a1ab449a8252851f25b418381cd0be20a3a004c92f001106de6af820d05be18ac17041b5992e063c13182ea8367357c16f862b07aa0b720d8c91f04360b8a010c1b5036206dc0d9802082bb1804460815c8603113c123837a82870ccc0a183e282d705ac06642ef9b160f5206bc91d105e1f9c06b42e785760bba0b5c67502d5027604e867500610b8e29782e685af357c11282d70c560aec17142dd85620b7217ec2b104190b7610682dd05f314bc16c82951ad50bde6af82d685eb0b4467d8527058214ac3cb82bb10c60bbe0ff8d8305c10bb62ed82eb8a4e1e5c295886305cf0aec6c182e3841a0b861ea82b0844b089429642df844a35d216cc7610a590b5e3b08d7485a333fc28d42c199fe3452005c00b09f10afe00584f6857736cc1f042b19b660f1210ac21512cd017e1c8805e849b09344ae40c381a6030a02ec16300b9090e121896481a7033406941378722110409b40b792d202da018c03111bd0abe5bc8454821316ec08442a383a60e5c1f8429b83b2016213cc6c7071504de214856680ab35ac4b68cf300aa137409b8d5f1ae218ac1ea82dd041a21dc1e18d7f07ee35ec6be827909c10a662e2843a851f04ec0a7428b917a0452143c96b124a1d7c29e856085030a242bb426399e6098a0a6c1ad036a053213ec34d06e905360a6827c84c7139c07a8cfe831f33cc28d8cff19ba063a0f9c8d5044d03d60f980f481f72f743cf88d901f6115403f826284f321fc20986a084eb0c0c18384f0804b009408c427192ca008a136c303060e1642135cc9909fd00862a283290299007e010801f0405020e0408083068d09a6647836707ae03d2109c213026d098e080812e84bf165443e421d8e06087212dc4a90ab2) (q (ReplayFast.packedGroup 6 0x25740548b7906ee259a054c15f006e00344b483f31b1603044ae8295180e323c57780a70ba62c0c04e80af057e0a4c01488e101be0ffc5ee802f1ab6346c10780d308da325c07080ed036a0d9c3a48bc7045102166c58c8f15de029c05782bf052600a447080df17ba257409788b708da325c07080ed036a0d9c0cf8b7906ee259a01bc00d006e1ab41838966806f25a401b89aa807725742e98c07191e2bbc0538961171a05ac05782bf052600a447080df160604bc096846d192e038407689670d5a2f744b484b51b1601046798d1b180e323c1bb84f516f225b46b6819f052a09cc1348176806f00bc055803712be02a44ae837712cd00de4b08aef014e2e340b580af12d2057c00681b901820f444ae8b03025e2f1c2ca822f018e03142e9812d007600c426d8085006e362c12b8964806f162c4b480c712ca323c6038aef014e25845c6816b015e0afc14980df192e0384076821712d22f1c0dc815b1ab6346c01680371ad6259c6478c9701c2174c577855510160ddc2d88b7905b6065c12840ab805e2594046c08d12c225a40af80ab1b1610ac100839d07361a7a055cc0712d203040068d5b1a36057c5e3804c811b0234054c969018102364af895d06ee259a041c96719ba155440585b10175013657780a712c22e340b580af005223840dc812f116e11b464782bf0526037c64b80e101da063c293895d0ba62c0c1ff8bdd02aa1d2413982630f2e06cc01cc5d307fe2f746478aef12ce084c1bb8b7902c900be092802f008225a425a804d06ba1dec1188038809b00bc0af804d12ca2584020802d061e259a026c04d001a00bc02083b9126a0b4c4b4891b04da12d44b6815f12c201640dc800d00d22592026c95f009a06fa034cd6d12da301c6478aef014e25845c6816b015e0afc149802911c2037c5ee8d8b0626346c4b4837305121f0c26c8319026a080c6518481011a216c2e98b03025e0354096846d192e063c6478cab11b2098c3cb821b0a560aec0ff82b107aa360c48f896704260e0c157841e8073259c31980ea805f25a40af8965010603044ae802f0e4a162c06380c50cb602ac4b08403015100be3928969010603044ae8965005e100c01c87790b16196c034403992d203044ae802f007102a64b380eb0f6601a645f83731236259c07585550eba1edc31987b500d204842fc827f0d3e2134141810b06420e3408d40a392da1ee4079847080730d744a28403117e01d44b380eb0aaa07043d987b500d209fc0a48729115e2344218402f92d2020c060895d005e2594006815f12c2035c1e8802d0b16031c2ca822f0cb615f401b80390ef61de43f3891b0b2624d4238811b0b02228c44c826f01fa02a40a9403992d2020c060895d005e25841e8858b0b2a15f432d80a2806f258411f803906e60a8c2478289027e073418080370299028e45f891b0d5a164c08d8759014621ba041c96512d2057c04187250b16030406380c512ba196c055896102961f141f9809a8107020c4ae8969018102ae15a843d005d020e041823101fe02444b3409b8d5a25b449a81f303290246201891b0aaa04f2041c10d001a301c0af8961171a25a4060895d1606323c57780a702d604bc2e9812d08da325c057802911c225945ee83ff00160a4c06f8ca310b60cfc0c78083012225a4060895d12360ae43bd87791146026c4b480c5018e1ab402c8289089615ac0e680ff0d3e045c320826f0f0a0ef41f6409b92da11c4137863312cd0246048880b12cd02464b08b8d001a301c0af80d712d203044ae8b03191e2bbc053816b025e174c096846d192e02bc01488e112ca2f741ff800b0526037c651885b067e063c2c5865b037232ac6c586ad0626346c0488aef001a301c4b08969018225742e98b03014e2e340b5812f025a11b40af8c8f192e02bc01488e112ca2f741ff800b0526037c651885b067e063c0418945117e03fc05585090f22210404d40ab92d225840af805912ca2e340068c07018225745818c8f15de029c0b5812f0ba604b42368c97015e00a44708bdd07fe002c14980df1946216c19f818f0106251404d85f9022e000434f409192da35ac04380ab01220d1c5bc88d9033e098c20f8797042606c2086c95f009a06fa07fc05712cd026e45f80750d5a246c4b385550eba01a42ad884d021a04440c6810f12f21c8c36c4083994632ac6478aef014e05ac057802911c2216c2e98d8b17ba259448d83131a3625a41dc826d05a624d43e1896d1ada04d426c820311b2098c3cb821b05c6247c4b3821310160e0c20f802f16f206e422a401f991e325c6518cab19e62f7457780a707fe002c14980df01c203b428b8b03036a0bac46c80fb0bb6007c0418b79013603fa0afc96b104a01ea06bc17502b6072a018c031116e301c0b7853516ee00ee0dc803a8103020405fc6ad05310256405859100ae01fe12e863280f725ac48d896701d6155440585430f6a17e442b81e50f5d003603d8947001901ee05f800d120223ac4b181a3017e01ec4b1800d096623ac48088fb03c625a4060895d00fe23c447f89670752162c2aa880b0ea2123404a815f07a102564b0840304fe047c269809312ca0c0c2448373064a0c6404a819b11aa035a0d1c95f0e4e144c2fd88c7053a0eb206bc60b093901fe03f807b12d617fc45f8809034502fe4b480bf12be) (ReplayFast.packedGroup 6 0x41c0c8819d0312025a005c96312ce006c0128d5b00f60fcc0608c07191e2f7457780a712c60ffc005829312ce0ddc5bc80cd015e08f447080df0036346c6c5807b052a2c0c03986af08da325c07080ed036a09cc3a48bc7045100765c5817b003e01040898045100209b43d981210c1e0c6426c83d3043a00cc0028451056e22dc0bf846d01c6007200fc0010d02258c4b3801b004a301c6478bdd15de029c1ff800b05260ddc5bc80cd015e08f447080df00ae100c0b08d1b0e6e01ec1f98d8b123a33cc2aa880b003e337436982d5194601dc321860f0716216c13f821d010602ec2db850f04ce1b1c132401f92c6259c03d801b004a356c6038c8f17ba2bbc05383ff00160a4c1bb8b79019a02bc11e88e101be346c1f98d8b052a2c0c039846d192e038407681b5178e007a012c0570462024200dc96712c6000434089610036075c48e80250f5a179c169893312da0124028844b027e0a144ae83e7023e0e54084402580360004007c1d312d2079c0f4800f0d3d006e4b48039004a00dc000896312ce00e401281d91016082400d869e806f25b44b1855d12ba021c2ae895d12ce004c4b1891d0b1608aa012cd1b000200e42e18c0712c22bbc0538b8d02d602bc11e88e100b6323c64b80e1057e0a4c06f80ed178e07640ed89c50112258c1ff8bdd010a362c0ad81b912ce063c1b9830309322574581803703fa03240fa80c70d3e174c3a48b790eee1a141b380ad19ba084c1318797043600ec4b0844b04160f1c012403b9ad6247c2978055009e356a01cc96901820004340896312ce021401d803912da247423880691ab612e40448d1b0cba301c6c58bc7009901a6516891d0aaa1d7445f807f0bf209bc42688a310da0d4c3818432807300ec25c896312ce02140448d1b0cba301c6c580c100d200044b38963007603044ae8a2d123a1a043ae88bf007235b41988935010e01fc2fc861304de213433b88a306a500e60608c0712c22bbc0538b8d02d602bc11e88e1010a259c4b1865d03720e0c5bc817b116e11b46478c9701c20afc14980df01da063c04482951a362f746c5895d1606067c1b38263001a2f1c01c40699ab62f1c026403b92ce258c046800112c6259c04280890cba25840dc8681012a13d401d896712c6197448e80010d0220942788275100201fc09080688077356c01d80c0812b00044b189670112258404a865d05120dcc48e86810eba22fc41284f1061e09d4400807f063217e4019884d07fa031c22640958182356c68d808512ce258c32e8089180e362c5e3804c811b25b441782dc807700ec4b1408992c601ee4b5882500f501fe40587b500fd02164b08001010a10ac4b481bd007e0e6c34f408592d202144b18961096e0ad4099807a810b2584222815b12ce258c000808503b60764159808912c6259c042804f12d502262158180810b2584042808907e625a2044c96d105e0b72042c96912d61d7448e82b5096a04cc45f81af018202544ae407395de033435781aa80531cdc014809a80a707a40f3821e8093270c0b885ee806f2e344b0895d0ba60552017c48f03ce0c62000c2710002258a006c7970436247c171804105cd0006000800c80531ab4201816104c2158c47986f0801b25a44ae80c080030004006840302c2015c4b3400d92ca0034014865d12cd00a64b0800112d220bc412883d08ae02344d54001800225a44d5401d9a36323c6038bdd15de029c1ff800b0526037c64b80e1067e063c2938295160625a425a8d8b008235b429582bb03fe0ac41ea8d8310c61e5c1318c8f192e301c4b3837719462de465580fa80032594000800d0d5a0c1c4b340018002257c4b489670191005e0f681ef06310006006815f006e005c000804912d203044ae8967123a25b44b487c50c2a24d402b81f311aa028c18a81490a3a02fc04c400192d203044ae83730512100c46e89670aaa202c48e82cf0b16031c062869f0cb607342b582fb0002070c19080930de60cf41b7866704fe1cea00bc04912d200dc00687c5002e00744ae855c803b25b414689350c2a1ab43dc807311aa026c32181490936143c28e885701ee03c40f5882d014a22343ca401792d200a4006815f006e25a41f98d8b0f8a012401785d3002e35b414688d5010e0d045bc80c1178e0072014c95d0181007e57783670e92014c080830c803b346c6ad8c0715de029c06780af005223845e8846d191e0afc14980df192e0384076818f0a4e0a541ff8bdd17162c0c196874904e6098c0558797003a0b6434282bb042606da00bc15f006e0034024802f12d20fcc6c58295180e2bbc05380cf015e00a44708b8b1ab6346c060824d010a11b400b801d10be007a024c03712d2057c0ad80c112ba02a411f83d10b16031c062859501a60dcc2258059027e0bec2b580490111034e06b802c815325a4060895d006e1f1407989690182257401b815f07e602a46b680d316f2019c1a240d382be00dc4b487c5001a1ab40548d6d0d621c1c0ab80c112ba021c1f98d8b180e323c57780a70ba62c0c04e80af057e0a4c01488e101be0ffc5ee802f041e034c2368c9701c203b405583670e922f1c11440f381361c9432d858a81af23543568615126a03f44b38555123a0862044c08904f902ae14a8cf31a36098c07a879712ce1a8416b8cfb19ba339a054c9690182)))) (q (q (ReplayFast.packedGroup 6 0x126002891512ba01444b189670aaa24744b6896b0726004c000896112ca0124013805512be016c4b387ed0919016e026858a80ab0004002896d00a225ac14d81c480a7171408d86090df901464b38005002603ac4b1404d8e4e006c1404049860625b422583730512121417f81c908960a942b284d900c1001e03581971932001a022c079010100fe053816b019d00f66c282ee8077360c17740399932038201bcd8b057500d616a82d0805f22dc1f24029805225a2016c0c112d100ae38489628013205c004402592ce2494361401f822a04c446d401d82d2081a00dc6ad0e02188a00bc9670aaa06a418e8248801b1e9c00d400592c6001432e8966800b25a400280c112be258c4b3837712b900164b68001004a25ac155896712c6247400686ad000a251c323871d0abe03e44ae858d0b1e1bbc0ea863304da2004090801712c9001600280c08007046401580030195005e14480bd05150016603802512c60ffc006801f12ce25b44b582951ab6362c6798d6d00022bbc053895d1606174c01780af057e005c4b28ca319ba00144ae896306ee259a002cb7900e60f944708221030e0b545e380c3108a090c16883110bb60b046838d090c3a33ec401800519ce09ac3a4819701b62e2c0168bdc802f25744b38057001a259401a80170806058200bc96506e60004152896d051200944b186ad001a25ac1558967123a09b4400890f0632211c00e8053002e1b8c04785ad0ed623d200ec001003a0b0c19b403586e60004152896700ae258c356800d123a155431b8035107a20e441d8161070e0474283851f0676161430388951026201c40788470f6e0a3c48680b10d2609da01ac057123a164413680670f66211c08b8387102600c62838584804b25a401280c0805f0274067402592c6259c006802512b900a63b580c4803f25a4060896312d2007c4b58965096a25b402f8000803f25944ae8967001a25b43568001123a20941188969096a017c1d2801b12be1c9c30088c1039e01b4014401b854e1022006c27112c625844b6800102ce25846038aef014e2e340b580af057e2574581812f0ba604b41f288e1033200344ae837712cd00364af8b79001606e45e3801f01ca326407080ed12ca25844b68001001a25ac00d804112d204dc6c58d1b052a356c6038b8d1ada2bbc178802d17ba33741ff81f9000e2364193401f92c22e34018400d92ce25a44b0896d000205144af800d003e356415580590d3d007e66e8c0715de029c4b08b8d02d602bc00d8967028a2de40bd895f037222dc1f288e1057e06641ff804102b625a400680c1113e211407282d500162574355896519e6337464c80e103f20b444b08969008225b400082a506e6007c6c58033005e1edc075402f80820d440174033848e122c0b6402f92d225144a18cf31ada25b4000835506b2204c1bf81c106920c42006c96112da00040b3896519ba25844b6801b12ce05144af83ff12d21ab448d80410002112c1528373018e2f1c006803f02760a3c0a78351091611fc1aa835903fa093a006c00112da25844af801f1b1625a4063837308960a241788c0715de029c5c6816b015e2de40bd81b9116e0f9447082bf0332227c42280e505aa33cc0058c9901c207e4168895d0ba62c0c0ad8d1b1ada07340fe81f5005e062c01e8bdd10be001c2ed88d90c4e003200fc969054a007a014c1df00e20e1c265401f885e166a00dc01b12c900764b3880b00020b1c15e84950f6e211a00dc6ad00020bc46038aef014e25845c6816b015e0afc6b6896d1946059c4ae8b03025e174c09683e511c206640c3801f1b16006c4b58d5b052a00b4236849701aa259c1bb800b0f3e326468d801c803725844b6844b05120004412853b0f6e25a4152837300360ba200fc96d0002258400f8001054e25844b688250a761edc4b4852506e60d44164859a803f25ac09b896880370b0c423400180022592006c79704360b7c1ad800c8017257c4b081b9171a25742e98b0316f2301c5778bc7032d0006000896312ce257c2cc858a8003002c000821080170004005896712c6075c48e868100361eb449b85e680370004007800b8036258c00589670aaa202c2d8858a803712644ae400b803e258c000800b12ce197400d85690e6e07740d0401f89322572005c001003e07640ed801b001625b430a896312ce1554405868111aa25a418183730b16030406387a30f8a1a7c4ae82830b6200a416988e902fa0c8c21c81a6805302e40c28682803f259c4b1891d00021a04005896d126a20bc48587b30f6a25a400d8149003e25b449a861511aa126c4b182dd128a07cc03a891d0aaa202c000868108061cdc01482ed0da61ac428782790b3d007e4ae80c0801725a40058001090a0a244b3880b12c62474009846f06e60c0c2e181d90c8a031c01a400b92d20dcc4b38963123a006c03d83f3001611c400f87b30f6a05243db8935105e23544b1855510160004340840305221cdc31980930d620e2c26686c704ca143c11681950ffa0dba00fc95d0181007667981788017002c4ae80c0801735b4000868112c6259c03d83f306e62474144801b180e2bbc053840306ee1cdc02b816116f20334057823d11c200946ad801d12ce015c00d840302c235b4000868112c601ec1f9891d02b6002c0fb8041008a2004321838b0f86) (ReplayFast.packedGroup 6 0x1c4b2858b000212b400a8813122a004c4b3800312ba1f4c4b088d50c6e005c4b1891900062084002815c802700044b48007095a257c4b2801512ce204c06280c70696007406c8963124a004c3224007800e258a00ac9690606009a003c00700462592007c003000a003a008c39f0612018a007c96b124a0962004c7010e0a1bfc3818024800f25940078967000e197400c895d12ce001c004896112be2594001882f0c5a25144a1896912ce1eb448e8003105e24cc4348001018e155448a8303004e162c0628813091a07043f587ef0fba092c467801112d61b3c3518014803325a4060401180de00a402c858300b9001e0038965001f000400182550e4e259c2aa882f123a006c16e804105ea257400584710f661edc31983870062009a005c9690002259c1818013004e162c4098048800f0ffc6798d1b15de029c0048b8d007e02bc4b089670aaa337460380030002257c5bc81b902b605ec01788e1001e2f743a08845002220bc48e82dd128a250c23880410f6e24544ae8b030016174c043803912ca0bc401383ef0b16204c0e080070032176c01687970f9a0c7c68d896112be06e45778b8d007e029c0578b7902f600bc15f8c0711c208843a0884501ca25a4005803900020bc41f78035046a03141ac80c706e6056c001803d1ab60c6c1128037041a0ac401d891f065235ac155844b0066045400f896102b61a840a18239078d007e02c84e103ea2f1c26e887d05960562003ccdd001225844af81b915de2e3401f80a7015e2de40bd802f057e301c47082210e822114072803907de00d44b38003105e15544b58d590a4e007c6038aef12be06e45bc8bc7000d007e3e68cfb05821e5c00f870b1a120d840dd87bd0d9e0082016cc0715de2e344b0895f03722de45e380068033000421a804d00321a82010c2cd02a1007e4b58d590636007a008c96912ca12c4000800f122a0c0c01388130b1625744b385550006247400980870476040c1a7878b03a1003e004896112be056c4b489670aaa000c000823f105e2594063800f0daa16541178021123a0b7449a86ad08e201044a289430816131407387b7005a1bfc38280270b16204c04f85a50f7e00942e8881906f20bcc008804680430dcc4b0823f02b60c0c2448065018a00840d681f1027205f2016c95d005900c64098030801300244ae8914805307640ed806e8013259c1bb896700122474001882f11aa1554000895f0c2a11c439b82dd00ae24d435680450f661edc4b484b902922594013858b102600a402780510f76046c19c80e880a324d4417837901a2042c082404f8292000c4b5828706ae222c28f856c809b222442f85cd025608da01ec2f705f200dc106803d0561012608184d0803f0b6417b803700760bf2004c009003e259c00980030092162c043826112d20c0c258800304aa259c00080050236013408b89650e9e009c4098836809b0004018880d004e259200fc01f0026259a012c9670aaa000c4b5881f050e02d44b3896b124a207c08d82870eb61b3c3fa836a803f002400f80870005007e00f84b112d1007e2c589690606000448a895f12ce15544b2802710260314063801f04c21cdc001861511aa259c2aa8925046200940a481170052147c059401f92d61ddc037806302c6007c1a7891d0205012649a8810807b00ec01e82951ad61862013c02712d1002600484b112d100a62e6851d03c202843454017876227d40e3401592ce155417283430eaa0d3c3ec87e3011500264b48015002e00242c58003105e0c0c4b38001002600a4406802712c900a64b3891d0e4e18dc00188d50aaa1dcc0188835020617442e7834f0bf6182c0d488c511760aa4150849b01e203bc3f38620802f25a4001882f0606162c4b380150012000400b880d12ca009e15285d8802f259c48e80130e4e000c46a85550b0a1dcc081865f069e16fc0a3860b128a23c4176849a802b162c4b48017000620bc244800911aa259400a89670aaa085200ac01512ce15542e68028802b0dcc00082a512be10d41818967123a004c2aa8003108e03140638813091a01bc3bb84950206005402e812902c605041e4801f069e21fc14f849b094623e4013402986e60004152830312be211c06280c710260744037809f0a2a058c12f402786e60004152895f086a0c0c4b38847003e1a7c409848d10e204a42008334803f0dcc00082a5086a0c0c423869f102604a411b401792ce25ac2aa8214801300a4013801f0002259c4b48965054a247400980090e4e18dc2aa830306e6211c409848d002e07043f587ef0bad009e014895f003f00244b2896712d20dcc00082a5060624740098003105e075c2aa8847018a031c19c8813091a0eac00f896b03821fac3f78163004e1b3c43382448053162c4b385550002004c014890112d20c0c0248727000a259414482a506e60c2c42380c710260eac3b98371090d01264b4800112be0ce4027896a8053259c001882f05b9009e48d89790d9e1cac0a340058e4e132a001c969122a259c4ae89630092000c01389370ad21cdc0028555123a1ab4009858b00fa014c3f6848c800700044b282a5000a24544ae805112c6259c2aa891d0d5a25b44b5839300261214181858b06e60aac26c8565108e031c34f8813091a064c24a8103065e200c026895f086a00a409381290005)) (q (ReplayFast.packedGroup 3 0x18cc20b85150a06002406e400b92ba258c00589610e6e000c30a8963000a0114356893512ca25a41b98001000e0a9c25a88d5105e259c48e855512161edc423858b018e0314409800d044e03a41a7811b00860782005c96706ee257a002c969000e12b4000891512ba00140058965009600544b388130b161f4c0078962801700140038969095a00044af8965040a031c0fd4005922a25744b48007095a000c4b0896311aa00143938637002e25944b38555123a002a002c007000a25ac1cc8001085225a418182ad095a257c0b4801d12ca005400889670846110c063869f0246064c09482c508fa22740c1400592d2) (q (ReplayFast.packedGroup 1 0xdcc0058445096a05cc4b3882f123a155449a86ad00ae0b7448587b70f66211c2c580c7018a204c40d81a512d6257c015842f114e2514447826f0ebe) (ReplayFast.packedGroup 0 0xb7000225a4060400192c62574000800712ca0a9c002800312d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080004006000008000002000000000000000009000000810000008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080004006000008000002000000000000000009000000810000008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080004006000008000002000000000000000009000000810000008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 52, 59, 84, 87, 157, 183, 205, 206, 218, 235, 243] 0x8080004006000008000002000000000000000009000000810000008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
