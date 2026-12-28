import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x117e2826c)) (leaf 0x1d62b45582b)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0x720c414827) (leaf 0x1e234464851)) (.fork (leaf 0x14a23444885) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x14d69328a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d21e438869) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d2394718a5)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x13d84a)) (leaf 0x1171b3)) (.fork (leaf 0x1be1842f81f) (leaf 0x2023e478881))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a626c4b893) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1528f4)) (leaf 0x1d2344648c7)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1c237c6e8db))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1181ed)) (.fork (leaf 0x1c62cc51883) (leaf 0x1035ff260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13a8c4)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1962ac4788b) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b8e6)) (leaf 0x202304588a1)) (.fork (leaf 0xfe1c43782f) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1f23a454869)) (.fork (leaf 0x1822844f89d) (leaf 0xf85e93d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x13a66d280)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1c61ac31823) (leaf 0x11221404805))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x116a2b)) (.fork (leaf 0x16e25c49817) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2b9)) (leaf 0x1ba3346588d)) (.fork (leaf 0x10117b) (leaf 0xb85692d0))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ce2dc53827) (leaf 0x10ce12266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 29 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 28] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 44 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 36 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 100 [99, 104, 116] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 39 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(start h 4 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x11e635270)) (leaf 0x15a2944682d)) (.fork (leaf 0xf21642b849) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35469895)) (.fork (leaf 0x13222442809) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1488e0)) (leaf 0x1fe3045f8af)) (.fork (leaf 0xe21b43584d) (leaf 0xc216428849))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ba2744681d) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x133e6027c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742c851) (leaf 0x70060))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746685d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1568fc)) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x1f21e43b859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10714b) (leaf 0x1e23a458871)) (.fork (leaf 0x16a2b452825) (leaf 0x108609264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x12964b494)) (leaf 0x3603c0600b115c2b048030)) (.fork (leaf 0xc21742681d) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c23644c859)) (.fork (leaf 0x10f18d) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x16bed029c)) (leaf 0x1aa33462885)) (.fork (leaf 0x1e21c436831) (leaf 0x1722d4548a5))) (.fork (.fork (leaf 0xce12423807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c230450891) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1438d6)) (leaf 0x1f22e45a839)) (.fork (leaf 0xde19c31827) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1c234450861)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xe8dca252)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c6588f)) (.fork (leaf 0x1021fc3c841) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xe218428849) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622a444829) (leaf 0x1358ba)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(inc h 31 4 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 37 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(filled h 47 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 34 5 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 53 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11b62f26e)) (leaf 0x1622b4558a5)) (.fork (leaf 0xbe15c29847) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x1521a41c829) (leaf 0x1b635469853)) (.fork (leaf 0x12e23c43883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1478de)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xda1ac3184b) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ba2844e895) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x130e5a4b2)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0x10aa13) (leaf 0x5a034))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x16a25449885) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1816fb2a8)) (leaf 0x1d2364688c9)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x119802))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x105e04406)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x126e4648a)) (leaf 0x1622b454831)) (.fork (leaf 0xbe16c2981b) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x13a2344280d) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x165ec4298)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc34851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1822844e891) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13f6774ec)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xea19431845) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746c861)) (.fork (leaf 0x1b22844c897) (leaf 0xe65c5388)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3344684d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbb56f238))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x1348b8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 30 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [28, 52, 84] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 36 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(conC h 4 (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 59 6 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 33 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(inc h 51 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 40 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x139842)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xf21642a819) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1be35c698c7)) (.fork (leaf 0x3103204c09011221842008) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15aeae55a)) (leaf 0x1171bf)) (.fork (leaf 0x1da1c43682d) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4b88f) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x13666527e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xf21041c829) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13225c49817) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x18c711620)) (leaf 0x1b63346584b)) (.fork (leaf 0xf21a42c839) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x10a60d418)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x12c651278)) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1706d95b0)) (leaf 0x1ce32463847)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c629c528a3) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x148e8a288)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xd219c24829) (leaf 0xc216410819))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ce39471863)) (.fork (leaf 0x13a26c4581b) (leaf 0xec5d1254)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1a233464891)) (.fork (leaf 0x1021c430841) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1f23a46c879)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x114e2226a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 48 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 38 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 62 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [52, 44, 28] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 35 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 54 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 43 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1378be)) (leaf 0x1762ac4582b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xd20e414825) (leaf 0x10e1d1)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x14fe9828c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1d21a424829) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ba2844e89b) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x12fe584ae)) (leaf 0x1ea2d452895)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x4c018))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a62cc49883) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1538f6)) (leaf 0x1b232462889)) (.fork (leaf 0x10c175) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x104e02262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x125643274)) (leaf 0x1e2304588af)) (.fork (leaf 0xf61742d853) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14c868)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x108a0f) (leaf 0x19a31446885))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1422744c891) (leaf 0xf95eb3d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13be704de)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xd219431825) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1422644b895) (leaf 0xe55c3250)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x63e)) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1ec3783f) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1622a4538a5) (leaf 0x10de14266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 52] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(inc h 45 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(prev h 36 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 33 4 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 39 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(finish h)⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x11f637270)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xf21842c855) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x15226444809) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xb20e410819) (leaf 0x1576a754c)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xe21b43284d) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x18220420839) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x134e6227c)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1c21842c851) (leaf 0x7f07e))) (.fork (.fork (leaf 0x720dc14819) (leaf 0x1181dd)) (.fork (leaf 0x1aa2d44a885) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15787e)) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43a839) (leaf 0xb4561234))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x10960b414)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x12a64d498)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1ba1742681d) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23644c859)) (.fork (leaf 0x19e23c4380f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14f8ee)) (leaf 0x19e32463847)) (.fork (leaf 0x1e220438831) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x28c3183305609c11c21006) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x10e1a1) (leaf 0xfddf425e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x146685286)) (leaf 0x1f22e454899)) (.fork (leaf 0xe21a433849) (leaf 0x720dc0c817))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x400708de1b836050060)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021fc30841) (leaf 0xbed7623a))) (.fork (.fork (leaf 0xe218428811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x113e2026a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(inc h 31 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 44] (by decide)),(prev h 47 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 37 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 12] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [58, 28, 124] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(prev h 34 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 35 [33, 39, 43, 51, 3, 99] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 42 7 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [11, 12, 27, 28] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1388c0)) (leaf 0x1622b45282d)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1121fb))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b634c49853)) (.fork (leaf 0x19226444887) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x153ea053e)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xde1ac3182b) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0x820f41c831) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x13e8cc)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc217c2c851) (leaf 0x43))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13a2644a815) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1558fa)) (leaf 0x1d232444849)) (.fork (leaf 0x101177) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1e23b4688b1)) (.fork (leaf 0x16a2a452825) (leaf 0x106e0640a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x128649490)) (leaf 0x1822c454891)) (.fork (leaf 0xc21742d81d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c236464899)) (.fork (leaf 0x15a2744680d) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x168eca29a)) (leaf 0x19a32462885)) (.fork (leaf 0xe21b434851) (leaf 0x1822e450899))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d638c658ab)) (.fork (leaf 0x1822844c891) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x141e7c284)) (leaf 0x1722d454899)) (.fork (leaf 0xde1a433863) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1c237450861)) (.fork (leaf 0x1b22644a889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xbc571238))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x112a23)) (.fork (leaf 0x1622a452829) (leaf 0x110e1a268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 46 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 24] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 100 [116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 34 3 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(inc h 52 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 41 5 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12263d272)) (leaf 0x1de2c45788f)) (.fork (leaf 0xf21842c819) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ae34c63897)) (.fork (leaf 0x15623c4688b) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15deb4294)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1de1c43786b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23c4748a9)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf75e73cc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x13866927e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1c61ac32863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1ae2644b887) (leaf 0xe1dbc24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x18ff1862e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11b886))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1fa3d45a875)) (.fork (leaf 0x1ce2a453887) (leaf 0x1338b6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12d653278)) (leaf 0x16e2cc51893)) (.fork (leaf 0xfe1842f84f) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x151872)) (leaf 0x1ce35c63847)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0x19214424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c62ac538a3) (leaf 0x1015fb260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1458da)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xf21a432829) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ce38c51863)) (.fork (leaf 0x17627c4d81b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e234466851)) (.fork (leaf 0x14621441803) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1368bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 32 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(inc h 38 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 63 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 35 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118e2a26c)) (leaf 0x1762ac5182b)) (.fork (leaf 0xea15429845) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xd20e414827) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0x3105209411822042804) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1468dc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1d21c434849) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da394718c5)) (.fork (leaf 0x1422744d895) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x12f65727a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be1fc2f857) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1a62cc4b893) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17aeee2a4)) (leaf 0x1d232463889)) (.fork (leaf 0x108175) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x131832)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x124e42274)) (leaf 0x1822c4578ad)) (.fork (leaf 0x109159) (leaf 0x1fe3ec6f87f))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x13a23445885) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x161ebc296)) (leaf 0x20230458841)) (.fork (leaf 0x1de1c43784f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1101e9)) (.fork (leaf 0x1c22844f899) (leaf 0xf8dea3d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x13b66f280)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xea1a432863) (leaf 0x5a09406805))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x16e25c43817) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x2bd)) (leaf 0x1da344668c5)) (.fork (leaf 0x104a07) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10d1a7) (leaf 0x10d613266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 52] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 36 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 57 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 33 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(up h 127 [125, 111, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 50 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 39 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(start h 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x11ee36270)) (leaf 0x1da2b44682d)) (.fork (leaf 0xf21642b819) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea35469895)) (.fork (leaf 0x15222442809) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x156ea6290)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xda1ac2682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x1821041c831) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x13466127c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0x1c21842e851) (leaf 0xf3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3b83806e8da1a83304e05c)) (.fork (leaf 0x13a25442815) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x188f0a2ac)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1f21e43a869) (leaf 0x11a884))) (.fork (.fork (leaf 0xda14426845) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1ca2d452885) (leaf 0x108e0a412)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x129e4c496)) (leaf 0x1121b1)) (.fork (leaf 0x1ba1842e81d) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f236464859)) (.fork (leaf 0x13e23c4580f) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x16ced229c)) (leaf 0x19a31442845)) (.fork (leaf 0x1e21c434851) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x145683286)) (leaf 0x1f23045c8a9)) (.fork (leaf 0xce18c23827) (leaf 0x1322540c815))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc38841) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x11361f26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 31 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 47 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 37 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 61 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 34 6 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 53 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 42 5 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x11c63126e)) (leaf 0x1622b45288d)) (.fork (leaf 0xae14c23817) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b635c69853)) (.fork (leaf 0x18e29c47887) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x15369f28e)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xf61bc35863) (leaf 0x1021c420831))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ba2844e88d) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13165b4b4)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xc217c2e851) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1fa3846e89d)) (.fork (leaf 0x16a2744c895) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x181efc5f6)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb0559232))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x16a2a452885) (leaf 0x106605408)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x13b8c6)) (leaf 0x1e2304588ad)) (.fork (leaf 0xf616c2981b) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2344280d) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14d8ea)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1e21c437851) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844e821) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1428d4)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xca18c22825) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1c2374688a1)) (.fork (leaf 0x1422644a889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xbbd70238))) (.fork (.fork (leaf 0xa213424811) (leaf 0x10d1f7)) (.fork (leaf 0x1622a452889) (leaf 0x10fe18268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(inc h 30 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(prev h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 59 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x12163b272)) (leaf 0x1622bc5388f)) (.fork (leaf 0xc216424819) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1be35c69897)) (.fork (leaf 0x115189) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x14a864)) (leaf 0x1822fc588a1)) (.fork (leaf 0xfe1c43786b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d2394648a9)) (.fork (leaf 0x1be2844f88f) (leaf 0xf6de625a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x13766727e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x1721041c819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x158900)) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e434839) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x10ae0e41a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12ce52278)) (leaf 0x1762d459833)) (.fork (leaf 0xfe1842f857) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1a22844888f) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1736df2a0)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1c62cc528a3) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x149e8c288)) (leaf 0x17e2ec5589b)) (.fork (leaf 0xe21a432849) (leaf 0xf21641c819))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ca38c51863)) (.fork (leaf 0x1762744d81b) (leaf 0xecdd23a2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1e2384688cd)) (.fork (leaf 0x14622c42883) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x15a2ac5188b) (leaf 0x11562326a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 32 3 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 38 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 92] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [52, 28, 124] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 35 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 55 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 43 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [12, 28, 44, 60] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x11a62d26e)) (leaf 0x3543a85d0ae1562884502a)) (.fork (leaf 0xb215c29847) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xd20e418829) (leaf 0x1181d1)) (.fork (leaf 0x14e23c44887) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x150e9a28c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10c169) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ba2744d895) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1306594b0)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0x10415f) (leaf 0x54028))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x17e6f52a6)) (leaf 0x1d232462849)) (.fork (leaf 0xfe1e43b857) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x114a27)) (.fork (leaf 0x16a2b4548a5) (leaf 0x105603404)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x126645274)) (leaf 0x1622b454891)) (.fork (leaf 0xbe16c2984b) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f23846c8d5)) (.fork (leaf 0x15a27446885) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x164ec2298)) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21bc36851) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x13e6754e8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xda19431845) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1c237c68861)) (.fork (leaf 0x1b22644b895) (leaf 0xe5dc4386)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3346288d)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x11c888))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1622a453889) (leaf 0x10e615266)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 52] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 45 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 51 0 5 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 36 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 1 (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 58 7 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 33 6 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 51 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 40 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x11fe38270)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xf21642a849) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1922a444809) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x157ea854e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21b42682d) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1f23c4748e5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13f84e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x380400610bc16028020) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3846f8db)) (.fork (leaf 0x10f195) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x18bf102ae)) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f22043c859) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15229c51827) (leaf 0x109e0c416)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x13c8c8)) (leaf 0x16e2d459893)) (.fork (leaf 0x10315d) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1141d9)) (.fork (leaf 0x1622444788d) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x16fed85ae)) (leaf 0x1ae32463887)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x1f23d45c8b5))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1141a1) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1448d8)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf21a433849) (leaf 0x16e25c1b817))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x400708de1b836068060)) (.fork (leaf 0x1762744d893) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0x1021e438841) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1f23d45c879)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11462126a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(inc h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(prev h 47 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 62 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(prev h 54 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x11de34270)) (leaf 0x1da2c45682d)) (.fork (leaf 0xf21842c857) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235469895)) (.fork (leaf 0x15226444885) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c817) (leaf 0x1546a1540)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xd618c2582b) (leaf 0xa213424845))) (.fork (.fork (leaf 0x1821041e839) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13365f27c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xc217c28821) (leaf 0x64048))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2644a885) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1857032aa)) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21dc3a839) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x10314b) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16a2b452885) (leaf 0x10760740c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x128e4a492)) (leaf 0x1822c454831)) (.fork (leaf 0xc21742a84d) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23846c899)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14e86c)) (leaf 0x1ca32462845)) (.fork (leaf 0x1e22043886d) (leaf 0x1f23645c899))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1c230450899) (leaf 0xfc5f125c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x142e7e284)) (leaf 0x1f22e45a899)) (.fork (leaf 0xee1bc33863) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x202384688a1)) (.fork (leaf 0x1b22844c819) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1021fc3c871) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1181f7)) (.fork (leaf 0x1d22a452829) (leaf 0x111e1c268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 76] (by decide)),(prev h 46 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 37 4 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 60 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 28] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 34 4 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 84 [82, 116, 20] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x12363f272)) (leaf 0x17e2bc5588f)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623c45883) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb6294)) (leaf 0x2023045f841)) (.fork (leaf 0x1de1c437867) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf7de83ce))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1408d0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1c61ac33863) (leaf 0x5209404805))) (.fork (.fork (leaf 0x108139) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x16e2644b817) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2b5)) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x16e29c51827) (leaf 0x10c611266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x12de54278)) (leaf 0x10f1b3)) (.fork (leaf 0xfe1842f81f) (leaf 0x2023e4788e1))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a625449883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1776e72a2)) (leaf 0x1d2324638c5)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1c629c51883) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x14c69128a)) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21c434849) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1da3a4728e3)) (.fork (leaf 0x17626c4581b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1c234464891)) (.fork (leaf 0x111183) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1d62b45588b) (leaf 0x116e2626c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 32 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(start h 2 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 35 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 56 7 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 44 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(bitC h 0 1 2 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11862926c)) (leaf 0x1762bc5582b)) (.fork (leaf 0xba15429815) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x720a413809) (leaf 0x1e238468851)) (.fork (leaf 0x18a25444885) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x14685c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xe21a424829) (leaf 0x720dc14827))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x11519b) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x13d8ca)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a6ed2a4)) (leaf 0x1b232463889)) (.fork (leaf 0x102175) (leaf 0x2023f4708dd))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x103e00260)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x124641274)) (leaf 0x1622bc568a9)) (.fork (leaf 0x104159) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c23646b899)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1616bb296)) (leaf 0x1822c450841)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0x1822844f899) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x13ae6e280)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xda1a432863) (leaf 0x3a05406805))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x16e27c4b817) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2bb)) (leaf 0x1da3346588d)) (.fork (leaf 0x102a03) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x10ce12422)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 29 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 57 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 33 2 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(bitC h 43 0 1 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 39 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(start h 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0x11e635468)) (leaf 0x1da2b45282d)) (.fork (leaf 0xb215c24819) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1922a444885) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0x1566a5290)) (leaf 0x1fe3045f89f)) (.fork (leaf 0xe21b43582d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x820e418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xf45e13c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x133e604be)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0xc21742c821) (leaf 0x73))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3744e85d)) (.fork (leaf 0x16a2744a885) (leaf 0xdedb636a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1887092ac)) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1f21e43b839) (leaf 0x11a804))) (.fork (.fork (leaf 0x10c14b) (leaf 0x2023c458871)) (.fork (leaf 0x15a29442825) (leaf 0x108e0a264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x129e4c276)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f236464899)) (.fork (leaf 0x11718d) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x16c6d129c)) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a428831) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c230450821) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x144e82286)) (leaf 0x1822e454899)) (.fork (leaf 0xee19c31827) (leaf 0x420740c815))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0x1021fc38861) (leaf 0x11d80a))) (.fork (.fork (leaf 0xc214424811) (leaf 0x2023e47b879)) (.fork (leaf 0x1d22c454829) (leaf 0x112e1e26a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(prev h 31 4 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 47 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 37 5 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 61 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 28, 124] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 34 6 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 53 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 42 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x11be3026e)) (leaf 0x15a2ac5288d)) (.fork (leaf 0xbe15c29817) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1aa34c49853)) (.fork (leaf 0x14e25c47887) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b815) (leaf 0x152e9e28e)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744a81d) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13165b27a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0x10c15f) (leaf 0x5b036))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2644a885) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x181efc2a8)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc2b837) (leaf 0x119882))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4748d1)) (.fork (leaf 0x15a2a452825) (leaf 0x106605262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13b846)) (leaf 0x1822c456891)) (.fork (leaf 0xb614c2581b) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235464899)) (.fork (leaf 0x19a2b446885) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x14d86a)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xe21bc28831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x103145) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1c23045089d) (leaf 0xfadee3da))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x142854)) (leaf 0x1822e45a899)) (.fork (leaf 0xea19431825) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023846e8d1)) (.fork (leaf 0x1422644b819) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1da3344684d)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xbb56f2dc))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1d22a453829) (leaf 0x10f617268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 30 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 28] (by decide)),(inc h 46 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 36 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 59 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 52 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 3 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x120e3a272)) (leaf 0x1622bc5588f)) (.fork (leaf 0xf21842c849) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x113189) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15b6af55c)) (leaf 0x118a2f)) (.fork (leaf 0xda1942682d) (leaf 0x1021e430859))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x136e6627e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0xf21041c819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16e27c4c897) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x158880)) (leaf 0x1d63346588b)) (.fork (leaf 0x1f21e434859) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f23d45a875)) (.fork (leaf 0x16e2a453887) (leaf 0x10ae0e264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x12c6514a0)) (leaf 0x1762d459893)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1622844888f) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1508f0)) (leaf 0x19231c43847)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1005f925e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x14968b288)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xf21c434865) (leaf 0x14226410819))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1a233464851)) (.fork (leaf 0x14621c42883) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x114e22442)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 32 2 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 48 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(inc h 38 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 28 [32, 12, 60] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 35 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 43 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119e2c26e)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xbe1642b853) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x1520e414825) (leaf 0x1101d1)) (.fork (leaf 0x12e23c44887) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x15069928c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0xf21a41c829))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x13065927a)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0x2bc3783005f0b41582701e) (leaf 0x4e01c))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1fa3746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x17def42a6)) (leaf 0x1d232462889)) (.fork (leaf 0xfe1e43b867) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16a29451885) (leaf 0x105603262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x125e44274)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14c8e8)) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21bc36869) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1822844e899) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13de744e6)) (leaf 0x1722dc54899)) (.fork (leaf 0xea1b432863) (leaf 0x720a40c809))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x11c808))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a4538a5) (leaf 0x10de14426)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 30 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 20 [18, 28, 84] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(inc h 45 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 36 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 15, 111] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 58 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 33 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 40 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [4, 12, 20, 28] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x11f63746c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xc21642a819) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c698c7)) (.fork (leaf 0x19226444809) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x157ea8290)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21b43282d) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1d239c648a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xf55e33c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x134e624c2)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x380400610b816028020) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1578fe)) (leaf 0x19e3346584b)) (.fork (leaf 0x1f22043c869) (leaf 0xb45612c0))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x15229c51887) (leaf 0x109e0c264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x13c848)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x2023fc788e1))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x19e2bc4780f) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x16fed829e)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e21c428831) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1101a1) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x144858)) (leaf 0x1f22e44c839)) (.fork (leaf 0xe21a433829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e438861) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x2023e47a879)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x113e2043e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(prev h 31 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(inc h 47 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(inc h 54 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x11d633270)) (leaf 0x1da2c45688d)) (.fork (leaf 0xc21642b849) (leaf 0x1141fb))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1922a444887) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c817) (leaf 0x1546a128e)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf61ac3184b) (leaf 0x1021e420839))) (.fork (.fork (leaf 0x820f41c821) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xf35df258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x132e5e27c)) (leaf 0x17e2dc59897)) (.fork (leaf 0xc217c2c821) (leaf 0xc3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2644a885) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x184f022aa)) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x106a0b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2941a82d04e09812c2100a) (leaf 0x1e23b458871)) (.fork (leaf 0x1ca2a452885) (leaf 0x107607262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x128e4a276)) (leaf 0x1e2304588a9)) (.fork (leaf 0xba16c2681d) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c236464859)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1696cb29a)) (leaf 0x19a32462845)) (.fork (leaf 0x1021c436851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844c891) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x14267d284)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xd219c31847) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c236450861)) (.fork (leaf 0x1b22844c889) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f7)) (.fork (leaf 0x1d22a452889) (leaf 0x11161b268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 31 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 28, 44] (by decide)),(inc h 46 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 37 3 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 60 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 5] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(inc h 34 4 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 52 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 41 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x122e3e272)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b21842c819) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1ee35c69897)) (.fork (leaf 0x19623c4688b) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x15e6b5294)) (leaf 0x1822fc50841)) (.fork (leaf 0xfe1c437867) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x140850)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1c619431823) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x2b3)) (leaf 0x1ba344668cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xb7567236))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1ce2a453827) (leaf 0x10be10266)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x12d6534a4)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0x1be1842f84f) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0xe21041882f) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a626c4a893) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x176ee62a2)) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21d432855) (leaf 0x1c2374688cd))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1c62cc538a3) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x14be9028a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd219424829) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1d638c51863)) (.fork (leaf 0x17626c4981b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1e2384688c9)) (.fork (leaf 0x3043085109211421842083) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762b45582b) (leaf 0x11662526c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 32 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 49 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(start h 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(prev h 35 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 56] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 56 6 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 44 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x13783e)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xaa14c22815) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x720c414825) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x3105208c11021441004) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x14f69728c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21a424829) (leaf 0x820e418829))) (.fork (.fork (leaf 0x820fc1e839) (leaf 0x1da394718a5)) (.fork (leaf 0x1422744d88d) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x12fe5827a)) (leaf 0x1ea2d459895)) (.fork (leaf 0x1be1fc2f81f) (leaf 0x42004))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x153876)) (leaf 0x1d2344648c5)) (.fork (leaf 0x10a175) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15229451885) (leaf 0x1318b2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x124e42482)) (leaf 0x1822c4578a9)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1b235c64899)) (.fork (leaf 0x15a2744688b) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1626bd296)) (leaf 0x20230450841)) (.fork (leaf 0x1de1c43782f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1161e9)) (.fork (leaf 0x1c23045089f) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x13be70280)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431845) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2bf)) (leaf 0x1ba3446688d)) (.fork (leaf 0x1fe2043f83f) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1131a7) (leaf 0x10d613424)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 28] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 45 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 36 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 47 [63, 15, 111] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 33 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 50 7 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 39 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(start h 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11ee3646a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xc21642a849) (leaf 0x1fa3ec768dd))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1922a44c889) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1576a7290)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1da1b43584d) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xf4de23c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1346614c0)) (leaf 0x1ee2dc59837)) (.fork (leaf 0x1021842e821) (leaf 0x7e07c))) (.fork (.fork (leaf 0xf21041c837) (leaf 0x10f1dd)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x188f0a612)) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21d42c839) (leaf 0xb3d60234))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x10960b264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x12a64d276)) (leaf 0x1131b1)) (.fork (leaf 0xba1542681d) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b23244c859)) (.fork (leaf 0x19e23c4580f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x14f86e)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1021c428831) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x145e84286)) (leaf 0x1f23045c899)) (.fork (leaf 0xf21c434867) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3605009912c25044018) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x2022043f871) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1f23dc6c879)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x11361f43c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 31 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 47 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 37 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 61 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 60] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 61 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 60 [58, 44, 28] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 42 6 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x138840)) (leaf 0x1da2c4568a5)) (.fork (leaf 0xee15c29817) (leaf 0x110a1f))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae34c49853)) (.fork (leaf 0x15222443885) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x720840c817) (leaf 0x153ea028e)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xde1ac3184b) (leaf 0x820fc1c837))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1422744681d) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x13e84c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842f85d) (leaf 0x60040))) (.fork (.fork (leaf 0x102131) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1aa2744c895) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x15587a)) (leaf 0x1d234464849)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1e23b474871)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x106e06262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x128649276)) (leaf 0x1822c456831)) (.fork (leaf 0xc21742d84d) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1686c929a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e21c437831) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x107145) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1c22844e821) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x14167b284)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1c237468861)) (.fork (leaf 0x1b22844c895) (leaf 0xe75c738c)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1101f7)) (.fork (leaf 0x1d22c4548a5) (leaf 0x110619268)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 28] (by decide)),(inc h 46 6 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 52 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 41 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x121e3c272)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1b21842c849) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x10612b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13623c4688b) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x14a8e4)) (leaf 0x1822fc58841)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x17e27c4d88f) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x137e6827e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1201c02803))) (.fork (.fork (leaf 0xf20e414819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16e2644b887) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x18ff182b0)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e42c839) (leaf 0x11b806))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a453827) (leaf 0x133836)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12ce524a2)) (leaf 0x16a2cc51893)) (.fork (leaf 0x1be1842f857) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a22c44888f) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x173ee02a0)) (leaf 0x1ce35c63887)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1c2364688c9))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1da394668ad)) (.fork (leaf 0x1c629451883) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x14585a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21a432829) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62744d81b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c234466851)) (.fork (leaf 0x12621441803) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15a2ac5182b) (leaf 0x115623444)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 32 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(bitC h 20 0 2 (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 38 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 28 [20, 12, 60] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 63 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 35 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 55 7 (by decide))⟩,(up h 99 [107, 115, 67] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x11ae2e26e)) (leaf 0x1131ab)) (.fork (leaf 0xee1642b853) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x1520e418829) (leaf 0x1ae35469853)) (.fork (leaf 0x18e23c44887) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x14785e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xde1b435863) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1422744a88d) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x130e5a27a)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0x10815f) (leaf 0x5602c))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x154878)) (leaf 0x19231444849)) (.fork (leaf 0xfe1e43b837) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1e23bc768d1)) (.fork (leaf 0x15a2a452885) (leaf 0x105e04262)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x126e46274)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xf617c2d853) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1c23646a899)) (.fork (leaf 0x19a27446885) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1656c3298)) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21bc36831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1422744c821) (leaf 0xfa5ed25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13ee764ea)) (leaf 0x1f22e45b899)) (.fork (leaf 0xda19431825) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746c8a1)) (.fork (leaf 0x1422644b889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1da3346288d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xbad6e238))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c4548a7) (leaf 0x10e615428)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 30 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 20 [24, 28, 84] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 36 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 51 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [55, 54, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 40 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11fe3846e)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xb215424819) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1b235c69897)) (.fork (leaf 0x3103205409011221842008) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x15a6ad558)) (leaf 0x1101bf)) (.fork (leaf 0x1da1c43684d) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1e23a4728a9)) (.fork (leaf 0x14227c4d88f) (leaf 0xf5de43c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x13f8ce)) (leaf 0x1ee2dc53897)) (.fork (leaf 0x380400610bc17028020) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0x820e414819) (leaf 0x1c237c6d85f)) (.fork (leaf 0x16e2644b893) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x18c7112ae)) (leaf 0x1b63346588b)) (.fork (leaf 0x1f22043c839) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x10a60d264)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x12be50278)) (leaf 0x16e2d459833)) (.fork (leaf 0x10915d) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22444788d) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1706d929e)) (leaf 0x1ae32463847)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x104147) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1171a1) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x148689288)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21a433829) (leaf 0x820e410819))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13a26c4981b) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0x1021e430841) (leaf 0xc057923a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e45c879)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x114621440)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 31 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 48 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 12] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 62 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 60 [64, 28, 124] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 35 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 54 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 43 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x11de34466)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc21642b819) (leaf 0x1181fb))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ba354698c5)) (.fork (leaf 0x19226444885) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x720840c815) (leaf 0x148860)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2744a81d) (leaf 0xf3de03be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x13365f4bc)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1c21842f821) (leaf 0x6604c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746689d)) (.fork (leaf 0x13225442815) (leaf 0xde5b524c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x15687c)) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xf21dc34839) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x10614b) (leaf 0x1e23a468871)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x132834)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x12964b276)) (leaf 0x1e230458831)) (.fork (leaf 0xc21742a81d) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23846c859)) (.fork (leaf 0x10e18d) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14e8ec)) (leaf 0x19231442845)) (.fork (leaf 0x1e21c436851) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844c821) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x143856)) (leaf 0x1722d44c839)) (.fork (leaf 0xde19c31847) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20238468861)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1021fc3c861) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1d22c454889) (leaf 0x13583a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(prev h 31 3 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(bitC h 60 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 28] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 37 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 60 [59, 52, 28] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x13a844)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15626c4788b) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14b866)) (leaf 0x1822e4588a1)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021e438869))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23a464869)) (.fork (leaf 0x14227c4e899) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x139e6c280)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1c619c31823) (leaf 0x9211404805))) (.fork (.fork (leaf 0x10b139) (leaf 0x10d1df)) (.fork (leaf 0x1ae2644b817) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x2b7)) (leaf 0x1da334658c5)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x10c611420)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12de544a6)) (leaf 0x1111b3)) (.fork (leaf 0x1be1fc3085f) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a62cc4a893) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x152874)) (leaf 0x19231c62889)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19216428849) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1c62cc558a3) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x14ce9228a)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xf21c434829) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x10113f) (leaf 0x1d2394718c5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1c234464851)) (.fork (leaf 0x12a23444885) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xba15429845) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x15a2ac4582b) (leaf 0x11762726c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [52, 56, 60, 64] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 39 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(start h 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 35 7 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 44 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 85 [86, 69, 21] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a0c115ce8104573b1c115cec5045737d4115cdf70457055c115c7071915009e0f68027804e3b0a0f6ceb503db07b475b4027804e08ae10c822b807608ae758822b9d6608ae74d822b9d3a08ae11582359c8208d67308235845e08d674982339d0208ce67c8e82845f39a473c422b9d3a08ae74d822b9c6e08ae6738e388077086401dc03b1c8d086610c822b846238c210cc219045708b471042198222086610c8e10804f040c0134111820604460888dfe8207040c115c1e71bd5040e081822b805208ae10b822b9baa08ae6eb822b9b9608ae6e6822b9b7a08ae6d4822b9b4608ae6608da4804f009c115c11104570864115c03b045708c4115c22d04573a64115ce69045739e4115ce9704573a0c115ce81045737fc115ce1104573884115ce310457391c115ce6104573904115ce43045738dc115ce39045738bc115ce1f0457383c115cdfd045737d4115cdf70457056c115c70b191500ee01d822b846238ca01dc03b045708b4711403b843200ee01d8e128433044410cc2331c050446088821983ce37b2088c103022308bc6ed41038052040e1158dbe805336dc014c1e31b71009e01380299cfa39a2013c027005308cc014c03b005308c4014c22d0053079c014c22b0053398c014ce6500533934014ce4f0053040c014cded0053380c014ce130053388c014ce3300533914014ce47005338dc014ce3100533884014ce11005337fc014cdeb005300a4088cdbf02233754088cdcb0223044464440299b6e00a60148db8820708bc081c22b02073764081cddb02073734081cdbf0207040c6dc40278432009e1188027845a009e01d80278466009e0f38027845e009e1158027842e009e72480279c96009e71b80279c66009e71180279c26009e70080279c06009e6fa80279bda009e6ec80279bb6009e6e580279b82009e01382359b4636a2119c1e7046708cc6f741e79bc6079e0f38de4843308c410cc2191c6908c67138231800638a210cc22d04330864712422d9c2e08b60f58e18843300ec10cc2191c2900ee11b803b846600ee702803b9c0e00ee6fa803b9bde00ee6f1803b8076379210cc219045b08dc7044219845a086610c8df2845b08c4116c22d1bc108c611a82318462372211ac239046b08d46da4239a38e08e68e28da0846f086411bc2331be1086611682198432377a116c231045b08b46e34231846a08c61188db2846b471411ad1c31b3d08ce10c8233845e377210cc22d043308646e2422d846208b61168db08463470c118d1c11b3908be10c822f8456370a10cc22d043308646d7422da38208b68df8d9a84570864115c2171b5908668df8219a37a366210bd1bd042f46ec6cb4211842245f210ad17b0423328c8bc400b801640f2107c00b2075083600590388417002c81b4203801640d2100d0330017326481840098012002e69e800a83ff00240ffcd3b0015001e00480079a72002a002c005000f34c400341fd800a07f6697800683f700140fdcd2d000d07d600481f59a02002a001c0050007338400340018002000e66e800283e700040f9ccdb000507b600081ed99b2000a0f5c00103d7335c00141e78002079e667800283c700040f1ccc90005077e65281df993632d20eecca303bb326465941d5993607566528cb0839732640e5cca3195d071e5ab800a838b2d3c00541c39696002a0e0cb49001506fe58d800a837b2c6400541bb962e002a0dccb15001506de589800a836b2c4400541a9961e002a0d2cb0d0015068e583800a83332c0c00541979602002a0cacafd0015064e005819395f600220c8c00b03232be4004418f8016063e57b8008831b002c0c6caf50011062e005818b95e600220c4c00b03132bc4004418794fe001a0c2ca7d000d060e53a800682ef29cc003416f9476001a0b4ca35000d059e517800682cb28b400341639456001a0b0ca29000d057e512800682bb28840034159943a001a0a9ca1b000d053e003814f943200120a6c007029b2854002413f800e04fe5098004827b001c09eca11000904de0038137941e001209ac839000504ce3bd800a82631ddc005412d8eea002a095c773001504a63b8800a824f1cec00141238d0e001a090c685000d047633f8006823719f400341198cf6001a08bc679000d044e33980028213000c084c66b0001041631e80028207182c00141018a320022074c5170011039e288800881a7139400440d189be0022067c4d90011033626880088197132c00440c989920022063c4510009031622780048187113400240bf8892001205ec415000902ee20980048173104400240b7880a001205ac401000902ce1ff800481630fec00240af800a02be1fb80068133001404cc3f5000d0226002808987e6001a043c005010f0fc40034085800a02161f7800681070014041c3ed000d02061e1800080ff0eec000407d84e6000203dc1c7001101e60dc800880e3064c000406f83220002035c18d000101a6067800480bf0334002405d8196001202cc0c9000901460638004809b0004026c0bb0005012e000804b8172000a024c001009302dc00140478002011e0588002808b0004022c0af0005010e04280008083020c000403f8102000201ec07f000100ee03e8000805b01ec000402b809a0002014c04b00010096024800080470114000401980820002009c03b0001) (q (ReplayFast.packedGroup 6 0xf2e5c581de864f1ea419343c787a615b21c1c1d307071e646464209839208261048383873e15d219dcc9306770cec45b437f86fe0e0e1c1856c878b29941e2c43f19390f0e64383c3998e00ce0198c868783329c1e0cbab077f2a7c1b4424f993e093e64e824f92b6093a1dac3b521c90ece1d99144877b0ed487343bb876a43a21dbc3b3228d0ed686f83b583fa43821d9d13f076707fc8a043238ff20c8a1d8c2e90763324c1d8c2e907630b941d8c2ed076332541d8c86911690db61b690fc875f0db487f43a586da44021d1d10f074711fc88843a1a2ce0e862a19168871b0c3c1c6cbbf071b0e3465441b3836604ba1cfc53b073f14d40ee439b922a253a1ccc90919290e5e34783978d4e07521cacb3d072b2cfc1cacc8d072b0a0410943919546329a1c6c1fd0719052637a8149829232521c7c1fd071f164c1c6c47508310ad615a838d992e0e3646b8c9087170e2c64e43859222253a1c0c43519390df6215837d883e072a1bdcc9706f731a41bcc91d129d090e63a824286ef299409743759056323a0fbc7b703ef07dc649436da1ee0db600290f886d72ee464842d9900a0b621b4cb7918590d96544836595360752141c28306cb2174646436197520d8654c8a2686471fcc0ef431b82ea0c360508c86812b2fdc04acd8d17e5022e04a808b811632aa171c2e505c70b8c186c2e7061b0c6c186c30d06450d665288359948a0752032c06506b31894643432383160c8e654832398ba0c8e5d5832399260c8e5df832386463222186c31b061b0b9c186c2e3061b0b94186c30d06b30acc644435599420d561f083558ada0d56616835196f60d462978c9e837732a40ddcc930377059c0ddc161037722c40ddc1bb18a10d36258834d9a4e08621a5c11703a90c36186834b99520d2e62e834b97560d2e649834b977e0d2e5fc834b97f60d2e1a6834b86960d461458351991a0d461428351991e1e321a5c34b06a332341a8c2af19110d2e654834b98ba0d2e649834b977e0d2e62b834b9af20d2e64e834b96820d2e1a5835199420d465c1835197120d461f0856e869f324c1a7c86b069f1ef445b434d99260d365df834d97560d3662e834d98020d361918c8886970b341a5cb2903bd0cee16683278f6a077a191c2af06470acc191cc8d06472fec191c2cd06432ca418fcb3303bd0c6e46a831b91860c6e64b831b85c6324a18cc2e306330bc41244317850215b2188c3eb19410c3e5e4830f97820c3e649830f8b2a32a20d9c1b319410c263cf83098f12077a183cca7060f2eac61a4303986a329a0edcc8f03b7076c12e4265991e09961328301843a0c0611181dc85ff32a417fcca705ff300417fcc6305ff315c17fc1c118690bf664a82fd981a0bf637f890885f702ac64f42f38bb232a216cc80b05b3087c16cc1df05b307fc0ee42d18bae32a2166cc93059b1ea4166c86b116d06ae0d381ab83560b2e4a48c96859346e48e442c7a36e4722117c22f21710b1611790b6858708bc85a42c1845e42ca115c22b1ee50aee1158f70856308ac7b742ab84563db2151c22b1ed50a861158f68804f009c77e410f821e3ba214fc10f1dcd0a6e0878ee48533043c7714297821e3b820f6c1ed1d810a560f68ebe852307b475e428d83da3aea13ec1ed1d7100ee01d8eae84f700ec756411182223a4213cc1111d1d040e0818e5884eb040c72b40e381c638f2139c0e31c7508c61188e2c84e308c4715422d845a3872137c22d1c3502b60568e0c815302a46fd426d815237e20f3c1e71bd109ae0f38de6805300a46de4269805236ea10bc2171b55096e10b8da884b346ec6ca4257994615fa12acc990735094e64c836a84a332641b4424f99320d42126cc990699007e64c801e8497321c125c02f049732dc0184249929e325a01cc039190d091e46a824597562fea121cbab17e5090664a82418de609066068904847f1eb411fc7bb03bd08ee64e823b866e08ee1e8838684730cdc1c342378a7208de29e81dc845f42b4117c001215d08ae7b2822b83e63d9a10cc4ad194100ee088803b9d2a00ee01d822e82ab03f40aac0ff02ab324c0aac1cb02ab1b1c0aac1fb03a90446081811182aa044201dc155007700ec730410381c6040e0818e3e82ab040c0aac2191c85038e71b80e39c72037e06f80e39916038e35280e39912038e0718c8681bf037c64441119cba044673a8e688207040c088c2311c5d040e0818111845a387a081c0ad0207044470740ad815202b60818dfc815337d4054cdf7014b0294054cc8b01531944054c6590153321c054c0a9191d029605280ad815a055664381558caa323a013c10f004f009c775410f9dba043e0fa8ede804f009c087c03b021f0864087ced9021f3b14087ce69021f0554087ce79021f397c087ce61021f3934087ce41021f38dc087c10f191105560f68155804e055608181558222055611681558432055611881559db2055673481559db605567608155846a055675681559d26055611581559bfa0556707815582aa08de70f82379c5e390a11acec7046b3b1411ace9b046b33fc74e4155820605560888155845a055611881559d8e055676281559d26055674a81559d02055674181559cea055672e8155845605566fe81559c1e055670f81559c5e055671f81559c6e055671c815582aa08d63828c8a8457) (ReplayFast.packedGroup 6 0x14a62ea8ca88a4f174465445258bb632a20f5cc2f194d03060f580c084c7098c647426784ce323a12ec25d191d12d625a8ca08a431f9c646451d8e4e322a28dc723191505e60bc8c8a825f04bc644417b82f6322a0bec17d191512ae2558ca0881307ec20444b38966328201bc037190d00be0178c868a33267464e45179342327228ac99b19390b6611482d88a27323c289c2850a2714ac12e40c9991e032613080c984ba032611180c9843a032606481dc8a230f642b6407580ea3222287cbaf0a1b2cb45fd450b93aa327a07dcb3501f72cac0ef40ed81da03ee07d81ca8a1307ec513423987a608e603182388a0b0f6425540298052374a280c0291ba10a3e1478f7889f70a3c7bd44f9851e3df2233c4671fa913c62338fd689df119c7e944ed9ff23ff2272cff91ffd138e7fc8ffa85cf0b9c80644e185ce403a26fc2e72015118e23190d888b7116c884445588aa44ea229c453229d114622891588897112c8c144498892462a226c44d233513761478f7e89b70a3c7c044d988ce3f6226bc4671fb513562338fdc89a73fe480044d19ff2400a267cff920091336173901089970b9c80944c988c6436a263c46321b9131622d910a8987116c88644c188aa44f225fc45322a112f6228915a89770a3c7c144b985ce405225bc44d233900ee01d8efa8963112c8c244af88924632013c0271e2912b642a84ad90ae15b2254c80109531fdc0ef408f991e023e110808f811e0a1a17dcc8f05f72db417dcb6905f70bec12e42d585a60b5224dcc5d093512963ca84a58f1a129664384a5991e129605081da89471e54643449f9952127e0b0849f82ca315224ec7a5093b1e2c0ef443b8876328224dc2b309370a9424dc2af0937324424dcc930937323424dcbbf0489125664684958fce04a221dc43b1911124e5df8bfa892321a4248c2e31929123e5fd848f977e32a2245c0a5091702ac391448799221e52130c261191d121659c8485968215b2241cb69193d11fe650847f835e12aa237c79508df1e34237c79908df321c237cc8f08df028412f446d8de60e62235c78d192111a608e839885d70cdc64f427b8dda09ee37981d484b70bac12dc92b192508d65d58c90842f12bc65041ed990e07b601781ed997200d20f3cca103cf12cc0f3cd2b096104560a281ca821f0b5c65440a99cd239c2013c0270077043c01dcc89007707b401dc1030077038c01dc231007708b401dc0ad007702a401dc1e7007700a401dcdd10077372c01dc03b022b3b5408acec5022b09d408ac1151c9907b60f682178222085e7348e7083db00ec0f6ced703db0a540f6ced503db08d47544029805207b610b81ed84b207b66c981ed9b2207b612d81ed9b4607b665d8da4807707b401dc03b04f709e413dce8304f73a0413dc27b08d33a6c234ccf91d390a3e234828f991a0a3e7ba828f851e3dda234c46908d7323c235cf7708d721447ba44699eea11a61418f7688cf3224233c2b51fa10b9e23382e7992a0b9e23482e7992e0b9e80482e785ce401a233c46708d732a4235d00908d724a48034469a01211a6178900688cf4024233c2ed200d118e869846383f6435222dcca108b7116c231cc8b08c74414231c4652205116e882845b8722440a22ad13508ab001c89b4453a296114e211914888a3454c228c00922a91136653844da32e11368cc844d889a113e6078c94889b4664226c405232d112e8bf844ba302112e5d68ca68893461c224c30f231107c61cf82f283d307c40f4c1e91955111e81f844792b64102222cbab17f103c6078844581ea32aa221cc9108870714221c1c7060d110606b844181c20b5a21fc8b5192510de3c68c8e86630cc464b4429992a10a64888428886300140ea429d90de0a7614e8c92885f0734217c1d9073d10b68d591ae885321a41cc442785523222209cca708272a7c20941e58552324a0f0c1e503c3078465543f791220fde06f83f79a960c6a1eec3dd07ed033e2b880cf819e15b2212ceff084b1edc78044238a0a108e59f8c9c88431164210c45f0395107659c8c8c8837079c05444178bd6105e21984aa86c325841b04363a07e0d8e4b2904086b7414c1add05506b70d6c1b1c3631955105623b8415883612ca143c25f050f344c1334283850e0a0e1418c96882730c4653441198a632a2178c2f108210be66198ca685af11c416bc47503950b4e09c82d38282072a034cc9500d30b4c034c06905ad0bc617882f9922e3252176c2ed05f30be4209cc970823247c649440f994e103e602840f98ba0c1a0a3c147081f05240e5440d922a25321d6c3ad193d102e648878c83f307e40ee440781ae101e07081ca880b1014203c5bd195110166038ca68807329c201cc0108072d7461a4401967210061878bfa87ff12c465043fd887232821fdc30f07f7163c5fd417f82fe322a1fcca6507ad0fde4fc8c9e87eb2eec122428b850a0a2e14583f5991e0fd63c68c8c87e721a41f9c86f07e30b5464a43ef96f20fbe1428c8e87db21541f6c85b07db217c1f6cc8f07db32341f3c1cf04b90f9664f83e586860eb21f1cca907c731a41f1cbbf07c7247462b43df866e0eb21ebcb3717e505d60ba8c8a87ab323c1eac52d04b906460c883d583120f562a183d5879632a21e6cc93079b21a41e6c927116d091646d8244870f0e1c64e43cb9712))) (q (q (ReplayFast.packedGroup 6 0x171684785c5a11616ce26f85b389ba16ce86285b3a18616ce2d985c589de171689383a48b87208412e44179942105e1f0841681b303642e1c0e50395170683790888b7f41bc842428fa08a415a13ed04520b9082e13e820a84030a3c10044bb84fa0802228c451097516f67d184ba84e73e8c139426b84d63e2a134c2691f1516ee1358f908837106c79b45b99e3a3cda26cc41b1e7912c678e8f3c895f3bcc782428d9de63c2a118c28d046108b6116823081c71364071c0e30407080c147c28f08cf119c228c4b1089712bc135c26b0893114420dc3b5089508261048c8a876b11241dac2990835081e0e8820685330a3414c42b9856a0ae2146c103051900a601485ba815b0ed40564275876a09d2054c3b50151166e1da85ba89b30ed426c40e3876a038a101c3b504050a3e1da828e88cf0ed423344b1876a12c2257c3b5095d09ae1da826a88a30ed4228444b876a112a224c3b50891106e1da841a85330ed414c428d876a0a321dbc3b5076d040e1da81028b130ed42dc4373971a219a182c30506e51526182858886e315241b840218a9200821abc54906ad042e2cd810a873b17141ce43538b8a0d4a088cc13157d02a605481108b7702a474545b9815216ea13ac2750b710ede1db8e86815b02b474345bb876e3a322dcc0ad1d19040e056810289cb13948d344b7896e46922dbc4e5234908468b8821089e345bc10843a5874a4592173c2e709e1138e27184f08b670b9c88d422fa12a08ba270d09509c116c684984e08b5741a483e45a7a0ce41f22d0d06920fd002e005905089af002c82744c789ae413a155c4c70555131626282aa899f131c267459d898a133a2cccf9d1f65165e7cd8fb288c73e6c7da422b9e9208aa1decf4908c5009e0138f2e852b009c796427984f20a52088c1110779140613c83bc876f0edc73640ad815a39b227dd1a9235d09666d1825889f3369412c43af9b460eba276cda5075d0db61b6916285770aec27644f185764472277c2bb222d0ac6158911489db0ac488c40ad815a394a054c0ad01510ede05683b6896f465425b44e5a32612da226d191089908468bb8210842b45d410a43a5a2560e92173d0c905cd138e86382e6845f42ac11744e1a15208ba162d0a70589137e85282c48587428c16144dda1420b0a160d09f0581136e84e82c089b3136482c40e381c6411a26cc0e32085002e817800a89af40b4005420fa056083a26ad029041d0836813820c89a74094106420ba046082a268d0210415080e26882028403407410140e381c60802268c0e3203d0aae7fb82aa899f3fd415542a39fe60a8a266cff105450a867f782a089973fb415042979fd60a5a264cfe9052d0a3e264828e84fb3f9414740e381c609f2264c0e31fcd131e7e784d4898b3f3426a44c39f96135a260cfc909ad12fe7e384d8897b3f1426c44bb9f8613c225ccfc109e1119e25c846684e73ef423340e381c609ca25ccfbf01c7038c7d044b19f4a038e0718f88895f038c7c6422b9ec208aa231cf63045509c67af827088b73d74138426f9eb609ba22acf5904dd09b67ab826c88a73d54136426b88a609aa134cf5104d5038e071826888a73d4c071c0e31e69114679c80e381c63c6a225cf1f01c7038c78144499e0e038e0718ef08837038c77a429f9da60a7a14dcecf05350a6620d829884633b2c14c40e381c608c220dc0e31d990a567558294877b3aa414a42919d4e0a421ddcea505210a361dd828c845b3a8414640e3845a038a1ddcea3045b08b47424103845a3a22054c103015109d613a80a8845b39ac116c22d1ca10ede1168e54805300a420d43b58a02106a163d1b3058d0ece8da82c684b3364412c43af9b260962108c211095d085610a8448842308442584215842a112a1d2c3a509790db61b68450874b0e9425f436d86da114a1d2c3a5076d0db61b683b2874b44cc260436da2621152173c2e709850aee15d84c485630ac422d42e785ce0e9215dc2bb075d0ac6158836c85cf0b9c87a42bb857643ca158c2b121e10b9e17383ba85770aec1de42b185620ed2173d0d1098d0aee86784c8856343342314201a0360802155c4cf09710a8e26884ca8543134c266429789ca1382147c4ed05cd09f626f827d9fc6138a139cfbb09dd08ae11584ba84e30aec26d426f85621372136c2ab09f109ae15184fa84d30a3c134cf4f054108c6764829681c73a7c13e40ad815a038a116c22d04e502b60568230845b09a413840ad815a08b2134c26f04d3382c134c26d04d3373c135425984d2096612c8da6889f101422743f7975a329a164d1b105930b241fbd1ad07ef46ac1fbd1a907ef0b1c1fbd1b507ef35148d942b5856a3222104c3f71921081e1038208837705940dd42fb96d60bea20ac415194116562068c9686c307ec1b045938f2a32422c8c7951921161e1c28c96850f0a1c6474583929e325a1e1c3c30071147e004851e859f0b3c64a45818ba632a22bfc90d192915f64a68c968af3254464b45779296325a2b3c9051929097e12f8c8e87130e2464e456398a232a22b0c729191500d601a8c86806300c46434213842632322adc8b1192515664858c948aaf22e4649454f916e324a2a6c8b31925150e4488c908a7b1c946454539985a329a29bc9dd193d055607781548a6307fc58f452f933e327220cc1fd0831) (ReplayFast.packedGroup 6 0x1bdc32846599d06196637a8e808caf195432bc3d1194119561c884aa81fb393407ec0fd1c9d1946734865184ea19463288e4c8ca7420c329cd252101194673486519912194613a86518b36194672786519d0219460a483ae8c9f40fc327c95f20810e2e1c4838b9a3a0e2a126cc9f049b321c126c965049908fe780823f847e3bfa1afd05506bf0d7c829464d917e324a325c86b03bd18fe31f8ca68bf313242fcd0c30bf313442fcc4dd0bf341242fcd08d0bf3416c83843af8d82055212cc3af04b317e412c4649870619263c98c8e8c8f04040ee46179816185e60086168c8310e42554491992e12466448491855e124664b8491991212462488641835e3282248cc9109233234248cca709232eac248c64109231244323c3910c8f3224323c2f90c8f14e4323c1c30c8f3244323cc970c8f0a94323cc930c8f1814323c3210c8f126c323c2450c8f32a4323cbc50c8f182c323c627191d19163cb86458f0a077a251cc8d0947018c25146439c9a190e3608e4e844f089c6554641994e190624886418722190664b864199121906320864385d2190e176864385ca190e6498643992a190e64886439756190e43486438a72190e17c86438346190e0e1864383d2190e1578c8c83d3324c0f4cc9103d3230c0f4c33b03d318140f44641994e190624886418722190664b8641995219066488641975619061718641992a18fe60282f887230e4431fcaa10c7f322c31fcca10c7b118464f4491992e12466448491855e124231dc79d190d18e65908637978a2fea1e3c503078d0276049809d813e32aa048c091013b02746554635835e3282319c0ff039518c61e28631886a18c63108bf48c5f028c64f4491991a1246248862f99221e32315cbf90c57359c5fe462987b2327a313cb610c4f2dcc0ef4625864e18965e2854e8c432cf464e425b84b632a2218c6c7086310c40e5461d8f8218721e4cca1079332ac1e4c47b07930f2425946198c32329a090cc0302433004090c3270243153c090c55b02430484310c16703a9124615a84908c3f443c30fd1110c3f11cc30fc477039518763de81de8c372a7c64f4619980a0be2248cc9709233224248c2af0921127e654849f977a127e24f8bf88c2f32a430bc2e5192912462488617992e185e1528c88882b328420ac435082b105430bc4b30c2f11cc0e546158dee185637781d48c17182c64b431b8d220c6a309cc8d0c27351c290461196ba18465b283268c1f14b464f4339a07e0ce619c9040844b3ccc112c2251e61183667783308c170a14305c5e50661181e19b8607814e00ba248cc9309233234248cc8f0923325c248cc8909231244303c3c50c0f3284303c1af0c0f181c305c60b0c1b32a4306cbbf0c1b2fec306c44b0c1b17c4255460b992e182e644860b878a182e646860b8bd2182e23f860b8896182e5fd860b978a182e305860d99221e5a305cc970c1717a4305cc890c1706bc305cc8d0c17329c305c2850c170f64305c3310c17327c305c2e50c171814305cc950c17077c304cc0b0c132d7c181444b967a112a303cca70c0f2eac648460599221e1221fc11d087d12466468491991212466498491992e12466538491850a12462488605994218160d786058be218161988605992218165d5860585c618165f9860597f2181664a86058be618165e3860590d218161a886058412181629c8605860e18160bb8396887f045c21f4491992e12461428491992612466538491992212465d5849197f212465df8491995212462f284919756124664b849199de124619884918922150a141c85705070a0c64746039016180e40281de87070e0c648419983322fca1efcc9f07bf0f4c1ef460180ce08ea2c0cca90b030bb42c044a99e6612a62548f308bff32742ffc3d3070d0cae19582ca8bfb372c2fec0751b9917ee7c285fb853a3e1a2fbd1690bef08dc8b345eda10617b684085ed8bda17de4d58cac83df3c040f7c1ef1dfd07e6681821283ef07dc0fc45f583ea0f2a2f9cb3d0be7112c24243df993e0f7e05383de82873a0c0a1c1431d0117b684185ed936e42021efc3df193d0f8e65483e398fe0f8e5df83e387c617b65c88bfa8bc304b42f0c12b0ab104ce099855a8bb7078410945d9977e10fa2c3c5871925170e05285c28baf2fcc2ebcbf50baf2ea42eacbc703a916ee59385bb9662077a2d9c85b19191666887859985324442280d1690a030f2c8b341a997e606a60d48bf888970f8464e429995761752014c3b5005300a414cc3bb05330a6c14ccef705330a64225c28d08973c84225c4b10897114c225c50108970a7c225cef908973c34225cf27089700ec225c29508973c4c225cf29089708ac225cf430897116c225c5990897112c2d9cf3f0b6711542d9cf990b673e542d9c5bb0b673ebc2d9cfab0b673e9c2d9c4cf0b67130c2d9c4bf0b6716f42d9c4c70b6713342d9c4cb0b6713242d9c5a70b6713542d9c4d30b6713442d9d04d0b67412c2d9d0490b67418c2d9d05f0b67416c2d9d0790b6741d42d9d0710b6713842d9d0910b6742342d941e9978a077a0f0c1e103d307a40ee45d5957207522e9cc790491174664a85d185b2156223dc47b0ba3120465545c5a10617164d890808b6341942d8d0610b6316c42e245cf964217365dd8bfa8b970f842e5c5030ad9171683c85c5a0ea)) (q (ReplayFast.packedGroup 6 0x1452331c6631925149629485259a321492378c86902dd1bbe2f18ca88ce717ac33946ed8dda325a2ecd05f0bb3416c2ecd0750bb341c42ecd0910bb11bb642d86eb91a20b2a288c5eb0a21111e19c8447888e327a374c2df19290f0663a83c08dcf112c65046e5813a098a149c36b0527113c181428385060a4e1498c968dc7325c371c9110af91b8659e86e191ca2fca36fc4230dbf2cdc31646dd861e1b7622786dd987a0bb665482ed85da0b4236dc91d0af91b6664786d9814e098a293cca90a4f0b44293cd430a4d155e36c856c869705bc1a5c34b0aad12b614184ad895a1b666a185728daf10ec36bc43917e505de183817782ee14e236acca70dab2de436aca870a7118ee648863b81b618ea365c6cb191517d683585f58cba0a3a2ecd08d0bb30b142ecc6cf08d10bde65482f788fa0bde17b82d08a5f11e465545198a5e14666ba851888d31a64234c5f508d3430c1734133992604ce5df81338266176209dc11908d1045609d81148da730f45fc46d1858a1b4617386d1a1861b3e26e86cf85861b3e32490868d9b0f8410c46cb82fa1b2e67b81748d3f302c34f46c999421b2625986c99a6e12aa23bc4770d9117662ec8c928d9311cc364c2990d93000c0e546c5994e1b1631386c583be1b1660083028c03180464e46c38a5a0c5a028c05103951b0665086c187c21b0621a84aa8a9f3c842a7cf230a9f3c5c2a7c1ef095d05be2a7816f82de155a35fc37b19250fae65083eb87d612aa0a3ce83028f3a040a3c659028f051c64a41499d0605260a48e808d7b449435ec36d22d5006e643801b89f2006e00d84ec8d77393435dc0ef1c9d00060008cac8d730a6c34446ab9e661aae3fd8f3085cf4314173c2e70d5713bc35546b78d6e4152357c6b30d5f1e34648400f80a6003e00780348d5b1abc356cca10d5b1ab435cc37d0d251abe3578ca08d6f25c482946b5978a324a359cc8d0d630abc64446af88ae1abe23882168d5b3284356c1cb0d5b0df4356c45d095511164618444868f32443ce4339868e0ce619c8c868d57449c1d246a59e021a9630e8efe8d4332443ce469f99220c2234ecbc317fd17ee7c285fb9f0e17ee2fd869d90ea325234dc78d0d37129434dc2e1191d1a668b98699874213c234bcc930d2f21a42ab41f783ee3bfa34ac0a10d2b321c3ca42d385a605fa349c47504310bf664a82fd90d20bf2346c2d704310b4e22f82d28d1724746494651953e14e2316c3510ad917f659e85fd88960e1a2d2c4230b4b16945f945b1992e16c647282ca85d30bb4174c2e90af91626425858989fe3232233cca108cf11c41ff43dd87ba12aa03bc0770ca1075e2fe81d78c5a16c2014c1d7005318b4014c077005317f401442bb8c5a0aea071c1d701c701dc071420383ae080e03b82028893075c224c07708cd0ed603b83b583ae1122115c1d7045701dc1da4027804e08aa1dec027077902b603b80ac84eb01dc13a43b780ee0eda081c0770205136603b8588853f01dc14fc1d709b10a360eb828c846301dc11840a981520a7a2cdc0770b35138e31684e288a3075c228c07708a10b9e31682e6895f075c25743a58bfa0e921b6c5fd06d913be31684ee856318b4158441b80ee106e0eb841a840301dc100c1d7040109ae03b826b83ae09aa344c1d71ded19f60eb8ef8807700ec789448388c2120e241846588ca14e231eca010c7b27bc31ec63d095501d65b580758cfa0972032c06500eb01d4646431985da0c666548319923a0c6648a831999260c6618c8c948d0f236c343cc930d0f2efc1664623993a188e4ac86228d0b0194342c0610a41194e64b865391a21652327cca70c9f2eac31f460f9952183e5df85628b7f1e340ed453b855e3222284c061191113ae29d84eb89d615d20e8d08303a326d4840403f806200fe125803f807e32aa0e4c1c903a307440ee43df92aa142214ac4db052b0b0413cc6490b7d08ce30783de804f00ec013c295004f3c64013cf17004f009c119ceff0467341478040a980ee02a605482339d3a08ce74d8233846609e2324d0970c93194c84c462da1d618b621d90ec8bfb457c2fec35122b900ee01d81d78bfa075e64381d78c5a075e64681d783ae3bb22fec5fd0c93323c324c7a31dd918b677686488bfb3bb41c140779b9a01de03b85fd993a17f62fe862d991a18b63168dca80ef373403bcc8900ef01dc6e540279e22009a13cc59b04f10ce619c864f8c9e3272341c17703a919d66508675887219d21a8c351194d0d0681f83418682410216ac2d51929017602e81ca83e307c465445899cd21622340cc870cff0cdc017467d96da329a33dcca10cf70f4433dc461095519e66508679887619d233bc6751941191e06786478c8e15c233ac4610a0919ce27e867187c215b2337c5710cdf348c2ba466d9d0619b637d8e808cd718742a7425b97f6096e6bc8bf883330bb412d4195832a0662311c6230a2919a64398542878b0f1410c4491992e1246644849185661242333c52303b9199628d866582321472326cd610a850cee326833a8cc722fc331c869067519861e986618a5a15b211bc4f1046f45a411bc23722cd197e07581ca8beb42f42fac311217508de2fa82368caf2a7c32bc657193d197682a865d9a3e414a1a3d03f068f0d1c820465b9a4e0ffa328c59b0ca33a0c328ce810ca3) (ReplayFast.packedGroup 6 0xec2e4cf0d0b9319f4223c4251e310d062fd8c908673111c19ccc9d06730ce41a0c341193d0ef67a183bc8a1b31c4286cba70a1910362068c96880b150c202c71f041101e612e807984c201e603c864683b7323c0edc39103b71b640edc0a703b734340ed40a981520d8e763836383423b121a0c36306830d04643430b8c0e321a03ac07506173234185c2af1911071621181c59672198203acca700eb113c03ac40500eb327403acc9100eb0e4403ac78d00eb1e5403ac79700eb321c03ac28500eb071403ac79500eb321c03ac78d00eb0e4403acca700eb113c03ac07506171c5c185cc9f06171724185cc8b06171a6c185c35106171d9418341c5994e071615a81c59922071618581c59a2e071617181c5992607160e28761992a1c6e43485428b93329c2e4c44f0b931c342e4cc750b9331742e4cca90b932a7c2e4c1eb0b930d442e4c66f0b93172438dc3310e3733bc6444717814e1c6a386c7450e1b0be4386c1b1046501d6653807598e201d618380758e8a01d638b8074880b0ad4202cc91080b1014386cc950e1b3224386c2af0e1b33bc386c2a50e1b3234386cc930e1b21a4386cca70e1b113c386c5430e1b0e44386c78d0e1b1e54386c7970e1b323c386cc870e1b0a140e2cc8f038b32440e2cc95038b324c0e2c869038b1d840e2c709038b15640e2c399038b07a40e2c603038b0714386c2670e1b07ac386c0a10e1b1c346454405880a32223b2cc750ecb32843b2c1a70661101620287658eca1dae1428c8e8ecb0abc3b2cc8d0ecb32443c64405855e1016152840599261016646840599de10163b18405967a10162028765856a1d963b5876599221d963b287718d1e1dbe43685428ed70abc3b5cc8d0ed733bc3b5c4050ed732443b5cc8b0ed7329c3b5c2e30ed70cc43b5cc750ed70c1c3b5c3510d351d96653876585c61d96198876584861d9663a876586b21d9654582f88d331a642db476385663222314ca9f0c5318a432a476183321d8648883308ebf32443c2465d990e1e5200ec4f9003b007427644698e9611a63aa8469a11e11a626f846989c211a68308469874211a68b9846989e211a6234865d83ae197626e865da0d61976845865d8cba1d7e82d90768ebb1184365475b8f1a1d6e3a7875b8a5a323a37fc6ff19291d6622a875984de1d5e7a58757844a3cea3aad0650eab41e43aad07b0eab41ac3aac65d20bd1d4e7d584bc8ccf24f4333474f85161a6a35ec4ef0d7b0ac435ed1270d791d360a0874d85ae1d360e5874d8b1a0b423a5d0bd0e970c4485d463f85b618fe31f8c948e930fdc316431b99160c6e06f831a8e572324395439187060e461c88c8e8e8f14e43a3c1c305f11d16653874585f21d166be83028c131824653474380ca322239fcb370e7f2ce439fcc9d0e7f01cc646473da0b61cf626e873da0ee422a39dc2810e7714d42ba4537830a14da1b5c36b194d1c266498709831e1c22249cc6509250d961b283de8e73328439cc43b0e73079c39cc19f191110a664a8429922210a6434842988521cde0e3857e8e6b00e439accbf00610bae64382eb85d600ba399c1a10e6706bc1654637965218da398cb3917f50146063805181760142195c1a106570a0c195472f87a212aa396c47507fd1cae5df872b98d22fe21b4c1b106d311841b4cc9f06330da4653431386260c66141831986320922284c6a30a131424643431583420c5618a857c8e533284394c5e30d590a6e648879480173ee4005c0a900173c34005c03b00173c94005cf450017116c005cf9700173ebc005c4c100171334005c0270017165c005c59d00171354005c00b0537413414dc59b05370eec14dc6b905373c2414dcf2105373d0414dc45505373e4c14dcfab053712f414dc4cb0537134c14dd04b0537419414dc5a1053702b414dc22d053712bc14dc4b10537114c14dcf8f05373e9c14dc4b90537132414dc4d10537412414dd061053741ec14dc4e105351c9e4648727978e2fd2392cca10e4b10ec392cc890e4b067c25545198a323272349c19f0d271c94349c4210d27107c349472599421c9610b872589561c9621582d68e47323c391c0ab07a91c76653871d96d60c0a38dcc8f0e370a141ea4717814e327a335c66b19251c5683687158cba41aa387c70f192911b664a846d981a11b2387cc050e1f24541cc470b887232220d0c1a119111c265e2833a8ccf0664198436d873e0db62b7836d8cde0db6274866684230db4108403b80763caa33ec03b1e5102a6054867c8e0f3934383ce4f0e0f03f4383c3af19250e463d08c9083630e4465341a1834206c664581b18eaa06c60d88c96895b2154256400f801e321a2fec4230bf9128e03984a28b4b1e7464743f787ee16920fcc1f91919170e1c185c284b30964643470396d214e22fad0710beb41cc2fac5f520d91c068c7870197561c068d085b68dfb10e437ec43b01291be621785708def24541764689992e1a2642d868998fe160a2fccc0d06b10a6e2cd829b87760a6e14d85f98d1217e664985f99f7217e607e85f9897a17e605685f9899617e611685f989a617e614685f98a9e17e682585f99e7617e682f85f988a617e683a85f99f1e17e684885f99f4e17e626f85f9897217e62fc82e68deb05945fd4653992e194e63486528de3324c378c9110de1145628b851582c6)))) (q (q (ReplayFast.packedGroup 6 0x1a02045cc8d01170adc644408185523222016c02d01033454040cc8d01030204045cca90117178c6504081992e0206141808191aa0206644808186f602061548c92805b3224016c02d0103067c650402d805a020665480818bc63282037c62f0d9500b6646802d991200b67cf802d855200b6649802d855e00b63de802da02e00b664b802d856e00b6665802d856a00b678c802d8f8200b6389802d992600b648e802d977e00b621f802da31e00b6734802d81be00b6653802d975600b6123802d888a00b612d802d884600b60ac802d887600b6097802d805a01be2f18ca0805b1664016d06d005b3274016d19f005b329c016ce9d005b324c016cbbf005b2474016c027005b0ecc016cfb7005b45cc016c4fb005b0bfc016c5b7005b3284016d121005b0f84016c387005b0e24016c025005b02f4016c091005b327c016d097005b1dfc016c745005b3254016cfe1005b300c016c143005b1674016c1d5005b166c016c4c7005b0584016c167005b058c016c1bb005b0eec016c60f005b393c016c133005b4154016c1df005b165c016c0ad005b169c016c007005b2dc4016c0a9005b08b4016c465005b3c94016c28d005b079c016c6cb005b1dc4016cf21005b01bc016c081005b3d04016c759005b09c4016c76b005b1d84016cfb1005b3eac016c4c1005b12f4016c4cd005b132c016c4d5005b134c016c73d005b1d34016d063005b417c016d079005b41d4016c4e1005b4244016c4df005b022c016d167005b15cc016c4f1005b0b9c016c717005b1374016d08b005b4204016c0e7005b00b4061c0c301a31224068c25501a30e74246408b817a022e012808b81a2022e2a3808b84a2022e045810d86de0436182810d86a60436086824d849a0a66043810681233284048c3e101231184048c3330123079c048c299012301bc048c0510123183c048c17d01230eac048c0910ae51f0664b87c1923a1f0645e857c8a8b2efc12d40918a8a02462a380908f7f32743dfc0730bfd10c672684319c9e10c632184318d7610c23dcc22d0f711ef664b87bd98ea329a3ddcca10f77116423347b38f6612ea3dcc4bb0f6f12bc3d9c6b904e51ec632c80ac8f5f08b425747ad856e32223d5c2b719111ea660182f88f4f1e9c64b421f9e66087e10f8f308a67327c299c5330f530d141d647a798c60e6a00bc775002f418400b42c9a3460b223d1c283059513e626884f98eea13e683087a087cf323c1f3c0a107cd005e83d87a08023321c008c4ed002313e4008c011002f005c65547a184fa1e8683b87a18bea1e6e848879a803b007464342f585ea32aa3cdc22f077915e66b985788cfb19f40ea43e7991e0f9e14083e68f33136c3b946998d3210b2288c52d0a211e4e269874c8d870f6436147919e661e463018f308a5f11f429745298aa614a23c7c4530eed1e1e265878789921dee269877b89a21dee3a6877a8f0706f428b4781815a08b23bfcca70eff318c3bfcc050e89162e653858b8362162e232858b9b1e07aa2b3c57f0acf159c2c5c44f05d907c60f8858b8b1607723bec4d10ee9148e829852380563bfa130c30104c30984291c1cd050d0986180826183ba098629182608ef71dd40eb47798cfa3a023a5c4b10e97114c3a5c7770e973e9c3a5c4b90e970a843a5c4d30e971d343a5c1d70e971dd43a5c4d10e6b132439ac2970e6b3f7c39ac2730e6b089435cc5b904d10d8e39a8c8686830d441a0cb79068315d41a0cc8f068310bc1a0c0a104b90ce66538339981a0ce654381ea80171d2c005c34100170d8c005c339001517d619c85f48b2f0d8c35c42e78e960b9a014c36300530ce4014c74b0051038e1a080e386c6038e19c80e284070d04101c363040511261a0844986c611221dac363076908ae1b1822a853f0d8c14f423186c608c2116c3630459135e19c84d6851f0ce414744e38e96138a13ec33904f911461a0845186c6114220dc363083508061a0820186c60802263c339098d09ae1b1826b868209aa134c34104d1009e01385978682165a231c34108c7009c231477786823e3a3bac33920911dce3a590c0807700ec7a140a981523c3a3b8c03b1e891dae1a08f928ec30d047cb474d8672412a39ec33920991c5e3a590c28dff1d2c86246d181523c322fdd0750bf7416c2fdd0910bf519f6741867d82861bfa09ccca9027304e43a642d385a605d2330cc910cc32eac330c8c30edd0efe1df8ca683af1d2c0ebd06503af41840ebd07b03af423c0ebc4df03af08bc0ebc2e703af075c330d0c30cc31c5439e46079c9a181e6768e4e83ef07dc78045fba0e20ef63a583bc852b170414a45c9815217261b185c98682172619c85c98e96172678685c99e4a172679f85c988aa17267c985c99f56172625e85c984ea17261dd85c98d72172678485c99e42172679d85c988a617267c785c99f4e172625c85c98542172626985c9a096172664a85c99fc217260a185c98992172605685c989a2172611685c9a092172625785c9a0c217262dc85c9a0ea172613485c9a122172613985c9845e172625d85c984fa172683883bda11a1b421c5c38b1939009e01d8027877a009e2e48027992a009e01385fb8d563d322e4c03b0b930ef42e4c0270b9308947a5403b815200ee01d85c99e1a17262e485fb992617ee33e85fb83de3c5a2e4c0a90b93) (q (ReplayFast.packedGroup 6 0xc6e3b986bc85630294158c1b105631c84365425984b20ac664782b0860b23141bc42cd992e0b3645e83788563325c158cc8905633244158c40b05632354158cc8d05630dec158c2a91925005e832801789a2005e2d08016853332443ce4259995209662f18ca084ab07440eb4211815a1ee20f3cb5f03cf2dc40ef41838aee060e6b2857c8237046c0c1c69109d905f62278302805b00b464841638d9e058e14a8163889a058e38b81638ee6058e35e82148277077c09dc3210b9900b6653802d853200b616a802d991200b6016813b81be04ee46d813b975604ee09d81638e3e058e38981638d46058e17c8163990e058e65081639806058e0cf8163872e058e5de81638be2058e16a81639912058e3e081639926058e2f581638c56058e12d817c827704ec0b1c5f1194104ee653813b975604ee016813b91b604ee14c813b85aa04ee64b813b8276058e6498163977e058e48e8163859a058e65081638bd6058e2f181638c6e058e122816385fe0c7a09dcc89027704ec0b1c19f194104ee14c813b85aa04ee09d81638286058e2cd81639d3a058e1dd81638b2e058e05481639cd2058e644816381fa058e0568163845a058e14681639e4e058e3b881638a9e058e7a0816384e2058e3b0816388c6058e3ac81638ed6058e7d88163994e058e64b8163a02e058e5d58163805a058e46d8163a33e058e1d9816381be058e0c18163a2e6058e6508163a242058e2f581638bc6058e8c7816389f6058e2db8163860a058e4258163991e058e7a6816385be058e112816384aa058e79d8163993e058e84b816388a6058e3a281638efe058e3bb81639806058e60081639fc2058e7d68163899e058e2618163898e058e266816389aa058e39e81638636058e1998163967a058e59981638fc6058e1908163993a058e8368163847e058e78b8163886a058e2d58163895e058e2dc81638266058e134816380c6058e7d48163990e058e12c8163897e058e22881638d52058e26581638992058e2cc816383aa058e269816389a2058e5de81638e9a058e3ba81638c56058e8328163a0c2058e0b181e7a0f2079e83a81e7a0aa079e27081e7a122079e0f38211a0b6084637f8211a0e208468468211877a084636782118e2e08462778211a24e084610882b1a24a0ac615883538ee60d4e14a8353851e0d4e25d83539f3e1122199c24306670914199c159066705940ea431b90960c6e647831b85060c6e348831b86360cce64383338b160cce050833386a216fa182cc89060b236c182c0df060b0924182c30506673274199c435066704cc2514305994e0c165d5830591b60c1612d8305987a0c163a28305993e0c1612a8305991e1e320c1cca70307325c0c1cbab030700b40c1c8db03070a640c1c2d5030704ec0c1c0df03072ce40c1c85b030709240c1c5af0307329c0c1c245030730f40c1cca103071d140c1c71d0307327c0c1c255191d05f621d817d993a05ee031813282bb05ec0aeccd102f904ee09d815d8bd6328209dc13b02bb17c4650413b853204ee653813b805a04ee64b813b994204ee2f1813b992204ee64a813b922a04ee472813b980a04ee09d815d97560576327815d893e05760ae818383aa060e0c183058e1e220a173cc9705cf2394173c85b0f4d0b5662e8ca6853332a414cc5e319410956055875c81472da4051c6110147028c64f4251845a1eda051c61301471484051c3910147321c051c0650147028c340424d8266324a0f3c4df03cf0b140f3c64921150586031867e82673224099cce9025d007e01e801e805b00b464841198776165a086c8c90a8903fe08c80ff823a15fa028c8c90dc500b6016805199020142073c781095d034626480d19e42034625c80c39e76030e3c78fa6817b325c05ec8d50595024664b809191aa0922045ce4d0117393c045c0ff0861017602e82d480a33224028c0510117067c6504051856a0146653805197560146016805199420146241805199120146646805181be014605e805186a201465b4805196d6014664f8051991e0146055805181160146039805187a2014621a8051812201460978051896601461d6805182fa0146199805081173224045cc8d01170abc045c08b01873274061c02d0187329c061cbab01870f5c061ca45018702f4061cb690187327c061cb6b0187323c061c0ab01870d44061cc970187030c068c6a301a31c7c068c71301a30e5c068cc8701a30be4068c2cb01a33034068c6e907d9030e64b80c3805a030e65380c38116030e5d580c3993a030e12d80c3817a030e5b480c3993e030e5b580c3991e030e05580c396ba030e5b280c39942030e24180c381be030e36580c3818603462f18ca881873254061cc0501872eec061c9150187077c2f040bd994e02f604580bd975602f601680bd994202f624180bd991202f664680bd817a030e64780c3855e030e15480c3992e030e64980c3818603462f18ca88187329c061cbab018714e4061c3030187103c061cc0101872efc061cc950187143c061c24701870b7c061cb210187192c20240bd975602f665080bd890602f664480bd817a030e64e80c3886a030e15780c38552030e64b80c39926030e42a80c386f6030e65480c387c21b2205ecbab017b322405ec25b017b0aa405ecc93017b2efc377409181be0246351809183a6) (ReplayFast.packedGroup 6 0x81e23082078906081e2a38207819a081e15482079996081e103850b9926142e017850b978a1272035c06b09210fae1f383eb991a0fae648874e87cf0abc644418190d2150a035cc9100d72eac035cc8f00d70604035c2bf00d701ac1f3cc8d07cf1b841f3c43b07cf19dc1f3cc9f07cf16fc1f3c17507cf2a7c29c406b80d60f9e1578c88857f06c429c4181992206065d5818191aa060612d818180d606061a8818183020afe64682bf8dc20afe65082bf857e0f9e39283e787b20f9e64f83e787de1a6a15fcc89057f118415fcc9f057f0a9415fc605057b324c15ecbc503cd06060358181855e3222035cc9100d72eac035cc8f00d7325c035c8d500d7096c035c2bf00d701ac0c0c181057b10ec15ec58b057b1b8415ecc8d057b16bc15ecc9f057b170415ecc9f057b324415ecbab057b082415ec53904bf097c6484181992206060358181857e06065d58181991e06060c082bd991a0af633b82bd993e0af62df82bd82ea0af654f853885730c3c15ccc970573235415cc28305730c4c15cc553057315bc048418180d606066478181992e060615f8181992206065d5818191aa060612d818183020ae664f82b98b620ae664f82b999220ae65d582b984120ae60ba82b9814a0ae605082b9990e0ae61f582b992b20ae6285825f9532097e543825f849e097e649825f85523222127cbc7049f21b40ea4181991e060614085ae80d7323c035cc9700d73244035cbab00d72354035c25b00d701ac0c0c43b0303162c0c0c6e1030332340c0c5af0303327c0c0cb5f07cd01ae1a8806b991e01ae64b806b857e01ae650806b992201ae24a806b991a01ae1ff806b895601ae03f806b87c201ae1ec806b993e01ae15c806b87d201ae15e806b86ae01ae066806b894a01ae646806b991e01ae13b806b89c201ae0c0806b8b2601ae035824f8722093e01f825e819b0334127c0b7049d138664684e19922138611e846e892b324424acbab092b235424ac25b092b1254270cc9f09c32d7c1f3c3e7191112561a88495991e1256055849583a61256140825c857f324415fcbab057f325c15fc8d5057f096c15fcc8f057f06c415fc0b5057f14e415fc747057f095c15fcca1057f152415fcc89057f118415fc2bf092b327c24ac3e7092b323424ac6e1092b10ec15ccc8d05730d4415ccc9105732eac15ccc970573235415cc25b05730ae425243e786a20f9e64883e785520f9e1f38495992612566438495978a127215cc28305730a0415ccc8d05730ae424acb3d092b04cc24ac743092b148424ac49509c1170654f85388b7f324434a45b1953e14e22d7cc8f0b5f1c8c0e94597964e1e0a2c5c43b0b171b842bbc281191915be61e82f28a9f10ec2a7c4a10e91151e14085ca86d70dac2a3c44f0a8f1d142a3c2930a8f327c2a2c3d90c590c1663183048a4b2314202450f98d2043227dc2ef192913be63f83d686331e9c65442c7994e0b1e5d482c795320c62160c2c1058d10b621682c689ab13ec163436386c6135603d84d489c715bc271c56d09c714ac1cf423184e608c611886b889c306fc0f343b38dc23272163c2c707670b541d944df9e7e09c226ecf09015107ae60581ea84f3170413c43a599260e960c7862485eb393417ace4f05eb1aec319427d84fa17d2038c45100e30bcc038c07105e90b0e42d85b085831a6465442bb8da6092213cc2c304f30e9413cd12704f30aec13cc79904f309e416044db86a6085226ac39f09ab13540ee41c5967a07160e28c9c89ab13a42b7445b991e116e180828682c3058464343a589c60e92160c2c10ee509c63b88270807700ec22d44d38ee2116a054c0a91e4d12be0548f24851b1b44792422d845a0a32118c231095d082e1058774858b0b1437f42c385861c5a107c20f0e790836106874c84e309c43b0445b88b61d82137c26f0ed5115622a876a85230a442cb426184c2323a0f8c5dd03e1134616a876486cb04dc1b24405880a325a028c051192d127e3c28c90891f1bac64b448d8d263282244c1890e110f061e08ca688d706843b341838506218a02fc183192d007e02f801e82bb0574645417d85aa05f2229c2d50ccd11462928ca8862b0bc418a425786d6095a21fc2d5087f17ac21fc5e3091d10c66538431953e1c0a202c91104910d7e64e835fa0da0d7e1af85fa86df3e9c1b7cf2106dd0fb688783ed88ee44421ded079077b1d54836426d84da1dda12ac50104ab077c12ac25509e10eee26f86fe876f135439e431ba0e21e6a14ac6cf052b0a5418d41b7836e0ede64783b78d620ede2358c8c875b3a041d6c66d0cf90eae3d785b886f30edc734425999221e320dbc3ab036f0de40dbcc8f036f325c0dbc259036f212c0dbcc8d036f32240dbc3ad036f0adc0dbcc97036f324c0dbc91d036f0b540dbc02d036f1cac0dbc8c9036f2efc0dbcbfb036f32440dbc543036f1e7c0dbc817036f1e240dbc86d036f14e40dbc177036f1b140dbc153036f06dc1ddc1d50777059c2ad43ad99120eb664783ad992e0eb612c83ad90960eb61548c8c845f1384117c22f075b192484743ab994e0eae5d58c90873b190c1cec1d5073b39341cec6c71c9d0de665483798bc6328216ac5e705ab0b546544305860a325a1b7cf3b0f1d0d4e13e83538bea0d4e83b8333a11a0c7e843831f8d9e0c7e26d831b8e2e))) (q (q (ReplayFast.packedGroup 6 0x1a6048806982ea01a632e80698e2601a62a180698f0a01a644e806983ce01a66498069837e01a6342813280bb323402ec35100bb327402ecc9100bb323c02ec4a500bb324402ec67900bb327c02ecbab00bb31d402ecca100bb1d1402ec44f00bb116402ec45f00bb323402ec8d500bb0a0c02ec3ef00bb0c4c02ec28900bb09dc02ec09100bb0ae402ec6dd00bb30f402ecca900bb123402ec47900bb11f402ec47500bb000c02ec35900bb303402ecc9500bb0174034c069016b088405ac377016b32ac05ac04f0cb9028e63a80a3993a1252014c17500532a7c29c401f991e007e014801f803e028a058cc9701632eac058c33101630b8c058cd1701633254058c71b1925028e64b80a385c2124200fcc91003f2eac00fc029003f028c00fc2bf003f328400fc01f01633274058cc89016310d4058c3e10955028e01480a3803e028e64e80a39942028e64780a380fe028e64680a39922028e46a80a39756028e64480a3886a028e33d80a3993e028e5b880a396be01aa03fc35100ff324403fcbab00ff151c03fc48300ff0d4403fc54700ff2da403fcc9f00ff0f4403fcc8900ff10d4255407182f6321a035cc8900d71e14035c1df00d7128c035c637049900fe644803f991a00fe648803f91aa00fe59c803f90b600fe051803f89460932018cc9100632354018cbab0063090c018c747064100a66488029991e00a663a802998ba00a664b8029995200a61708029850a00a6305802985ca00a61f3802987d600a622980299a2e00a664a8029991a00a60658029992600a61c880298f2a00a63cb802990d200a6643802983d200a60508029981600862e88266803f324400fcbab003f323c00fc06b003f0b8400fc2df003f334400fcc97003f325400fc8d5003f096c00fc30f003f00a400fc293003f0afc00fc177003f0c1c00fc40f003f302c00fcca9003f328400fc01f00433234010c6e10043127c010c43b00430594010c72500430d64010c3ff00431eec010c003004321cc010c795004301fc010c47d004311d4010c1cb0043150c010c39100431e5c010c3e9004302dc010c397004300c4010c1df0043092c010c15d004300f4010cbc5004332ac010cc9300431504038401f9922007e5d5801f860e007e605801f9942007e644801f8a72007e15f801f91aa007e01f801f87f2007e058801f8876007e21a801f84ae007e121801f87ee007e2c2801f8b76007e361801f86ae007e010801f83ea007e438801f993e007e066801f8a86007e54f801f8722007e6a5801e807f324401fcbab007f0c1c01fcc0b007f328401fcc89007f103c01fcca9007f05dc01fc539007f0afc01fc8d5007f0ffc01fc7bb007f11d401fc03f016b0d6405ac243016b16ec05ac677016b327c05aca99016b04a405ac1d5016b0aa4378403f800600fe439803f839600fe2a1803f872200fe6a5803f816e00fe643803f80c200ba014cc9100532eac014cc8f005301ac014c2e10053325c014c8d50053096c014c2df00533f7c014cc950053405c014d19f00533344014cf9f0053463c014cf4d00530d44014c14500533234014cf1700531b84014c49f00533284014d12100533224014ce69005310ec014ca5100530594014c3ad005302d4014c4ab00530ffc014c3e100530f64014c07f005341ac014cc9f0053425c014cb6900532dc4014cb5f00531d14014c77f0053079c014c23f00530fa4014c44f00533034014cca900530b04014c6b700530ae4014c35900530e8c014c7bb005311f4014c4750053000c014c87300531e54014c7070053072c014c54300530e44014c0b700530e5c014c11b0053098c014ce9d005300a401fc03f01db086c79940b5992202d664480b5975602d637080b5887602d665080b591aa02d624f80b584b602d618780b5836202d605a80ed88c203b6076815585f20556327815584ae055664f815586ee05566068155995205562c2815583ce05561ac815586e205560ff8155837a055600181558f2a0556210815585ae05562468155990e055620c815587c205561e78155809e094a076c0b501db1184076c45901db327c076c0ed057905161a88145992205165d58145991e0516035814585c2051664b814591aa051612d8145861e051616f8145992a05166688145828a05561fc81558162055621d815584ae0556121815587ee05560d48155850205562c281558dbe05561bf815586ae05560108155994205562a781558d8605561b581558932055664f8155819a055637b815596be05563bf815583ce05562be8155995205560fa815590e2055627581558e7605562a18155839205563898155893a007e098801f82ba007e018801f8496007a0a2c351028b32440a2cbab028b323c0a2c06b028b0b840a2cc97028b23540a2c25b028b0b7c0a2cc95028b33440a2c20700a30d44028cc9100a3325c028c8d500a33254028cbab00a3323c028cc8900a30aa4028cccb00a3324c028c12f00a32f14028c91100a321a4028c40500a301440a2c391028b068c0a2c543028b0a0c0a2c263028b1c4c0a2c603028b05740a2c559028b15fc0a2c0ff028b0bf40a2c1c3028b05140aac1550a17077c285c1290d2d081e64882079756081e46a820784b6081e0d88207816a081e3a382078c9e081e12b82079952081e2c282079912081e1ab82079942) (ReplayFast.packedGroup 6 0x1e54010cc8d0043323c010c28100430d44010c543004304b4010c39100430374010c0d5004331d4010c72300430974010cc9f004305ac010c1e7004306a4010c43b00430084021cc9d0d81008612d8021994200861ff80219776043a005c00b00433224010cc8f0043010c010cc8d00433244010cc9700430b84010c8e100430fac010c285004314ac010c331004302c4010c2a500430664010c2e30043352c010c79700430e44010c8830043321c010c1e900430284010c6170041010e64b83e6806331d4018cc9100632eac018c0310a71007e38985428017007c005c00b00873224021c6c1008731d4021cc9100872eac021c1b10a7100c60d886c0803f002c00fcc89003f1b0400fc00b003f007c018cc8d006300c4021c43b00873244021cbab008731d4021c051008731d4021cc9100872354021cbab008501460d8874680873234021c06b034500c60d8803198ea00c6018804399221e1200fc00b003f323c00fc01f194100f63028320803f31d403f400b98ea002e648800b91aa002e00f800b9756002e647800b993a002e12d800b801600f6650803d88ca00f601e8043991a010e37080438876010e392804387fe010e18880438cf2010e64f80438b7e010e3cb80438052010e16f804382ee010e1838043992a010e1ac8043881e010e6058043893e010e00180439952010e0ef804385ae010e31b80438812010e649804392b6010e09980438e86165a01ec00b007b31d401ecc91007b2eac01ecc9d007b328401ec465007b235401ec25b007b0c3c01ecc89007b323c01ec051007b0b8401ec2df007b334401ec539007b05dc01ec307007b325401ec44f007b103c01ecc0b007b32a401ec281007b010c01ec03d00bb10ec02ec42b00bb107c02ec24300bb108c02ec5bb00bb1b0c02ec1f500bb21c402ecc9f00bb138c02eca9f00bb126405b403d995200f664a803d994200f6648803d975600f663a803d91aa00f612d803d991200f633b803d87fe00f63dd803d993e00f623e803d88ea00f654f803d82ba00f602e803d97e600f61ac803d800600f6439803d8df600f62a1803d872200f66a5803d822e00f601e8c8680bb2cc40514043991e010e14080439952010e64a80439942010e64880439756010e63a804391aa010e12d8043861e010e00f804389de010e1fc80438e4a010e39c80438cf2010e1ac80438f76010e2af8043879e010e1f480438aaa010e2b2804388fa010e23a8043993e010e001804390e6010e1798043953e010e0e580438a86010e1c8804385e2010e0ae80438812010e6a5804384c6010e048804381fe010e64380438086017642d805d84520176030805d8692176a01ec061007b04cc01ec12f007b00e401ec03d00bb006402ec14b00bb041c02ec10b02a10146005805198ea014664880519756014664e805199420146232805191aa014612d8051991e014614080518b5e014664f80518a72014654f80518412097a005cc9100172eac005cc7500172354005cc9d0017096c005c01f0017323c005c05d00170b7c005cc9500170144005cc8d00171b84005cb3d0017127c005cca1001710ec005c00b00d31c94034c3ff00d30c44034c3d900d3327c034c74500d31dfc034c1e700d33034034cca900d318dc034c1bd00d30d64034c7bb00d311d4034cc9300d3000c034c13300d3072c034c74300d31024034c95b0a2d002e64e800b9922002e5d5800b98ea002e028800b991a002e370800b948a002e647800b80ba002e16f800b992a002e528800b875a002e644800b8876002e890800b9942002e46a800b893e002e78b800b9fbe002e170800ba02e002e8cf800b9f3e002e12d800b861e002e835800b9cd2002e8c7800b9e9a002e0d8800b8906002e0b9800b88c2002e22f800b88b2002e3a3800b85f2002e327800b9d3a002e64f800ba12e002e17a800b889e002e606800b9952002e160800b96e2002e0f3800b86b2002e1d1800b847e002e35b800b8c6e002e001800b8f2a002e649800b801601a6246806985ae01a66438069826601a6228806985ee01a679980699e6201a61e7806987d201a602780698a82089a028cc8f00a30174028c2df00a33254028ccd100a30b84028cc9100a32eac028cc7500a32354028cc9d00a3096c028c30f00a33224028c06900a30a04028cca100a302d4028c051019710ec065c42b0197107c065c243019706a4065c42301971b7c065c6c301971264065cc9f01971d14065c77f0197079c065c6dd019721c4065c57d0197150c065c713016f04ac05bc15d016f04542b3405198ea014205acc91016b2eac05acc75016b235405ac25b016b06c405ac461016b116405ac747016b0be405acc9f016b303405acb71016b028c05ac43b016b128405ac6df0485028e64480a39922028e46a80a38552028e66580a39926028e09780a3978a028e48880a3875e142a034cc8f00d30174034c2df00d33344034c2e100d33244034cbab00d331d4034c8d500d33274034c25b00d30fe4034cca100d3120c028405d86a20176648805d9756017663a805d91aa017664e805d84b60176644805d991e0176051805d991a0176370805d8876017633c805d993e017602e8069894a01a66468069967a01a61a88069991201a663a8069992201a646a8069975601a6141806987de01a627080698596)) (q (ReplayFast.packedGroup 6 0x303405ac797016b1f5c05ac7d5016b1f2405ac1df016b0cec051c34b014706f4051c1590a3102465d58c908103105c040c1b106a901fe6048c3880bb323c02ec25d00bb14ac22d4031839a00c60ec81dc80433284010c0210063067c644402180fe0086018802180420176648805d91aa017602e808199120206040809190d202461548c928103002c040c02d01033244040cbab0a8501fe018807f804201fe005807f992201fe02e807f994201fe646807f80fe020619680818bd202066548081881e02061a8869a80ff328403fc02100ff323403fc03100ff002c03fc05d00ff0b9c03fc5e31951008615a8021804201fe42d807f991a1eaa010c05d00433284010c0310043323c010cc79004301fc010c0810043324c010c40500430b840104081855a322203fc5ef00ff177c18c405d9942017602e807f833e322202ecca100bb0ad402ecc9100bb017403fc43b00ff01fc040c24301032cdc040cc9d010310d4644407f8872322202ec05d00ff2da403fcc9f00ff19dc03fc05d00ff00c403fcc8f00ff325403fc2df00ff0e4403fc56905f50176648805d9756017602e807f994201fe018807f80fe02060058081833e322203fc2b500ff00c403fcc8f00ff325403fc2df00ff31e403fcc9100ff00b403fc17d00ff150c03fc39100ff0a7403fc07f01030cac040c31501030fc4040c1570103157412e407f806201fe647807f992a01fe16f807f80fe02066468081853602066438081814202061c880818aba020203fc2b500ff00b403fc54300fd02062b4825c80ff04b403fc05d00ff328403fc2b500ff01fc040c0810123178c654408198f202066488081810202462e7809183be0246600830281033224040c50d0103065c040c7a501032efc040c6fd0103321c040cc9301030184099407f80fe02061418081991202066488081992a020614e8081872202060be808180620206647808185be0206040809187e202460ad80918aba0972040c0db0103321c040cca101030174040c2b501030204048c5e31951020664880818b8e020604080918552324a040cc79010318e4040c3e30103300424e407f994201fe03f80818bc632a203fcc9100ff31e403fc5f100ff0b3403fc081192501ae12d8c9c80d3113c181405d80620176647805d992a017616f805d99420176644805d833e01762f5802080633244018c78d00633234018c03100bb0abc6444031992200c602e8031975600c663c8031994200c6241803190aa00c646a8031835600c6018806996d601a605e806980d601a603f806980d202460ba80918e3214e203fc3f900ff327403fc435191101a664880698f3a01a66438069814201a60db8069814a01a61ba8069994201a60d58069888601a61ee8069861201a6590806880d718ec644406997f601a60dc8ba480bb324402ec05d00d332343c6405d856e322201fc03f00bb116402ec14102f100fe050803f81b20b4a018cc91006300fc018c8d500632eac018c03100bb2dac02ec85500bb31e402ecc8900bb01ac02ec05d00d30b7c034c069192901ae646878c80bb324402ec8d500bb322402ec85500bb0174035cc9500d30aa4034c2af0b0d0176644805d8c760176648805d860e017629c805d856201761ba805d838e0176184805d964201765fd805d85521ad201fcc91007f1eb401fcc8d0f1900c642a803198f200c66488031834200c667d80bc805332343ca4021991200860058021804200a606d8029990e00a614d8029856e3232010c00b004300fc010c03100430084014cc8f00533284014c05d00533244014cbab005331e4014c48300531c94014c3d90053327c014c06900533234014c5bf005101a615b8c8880bb0bec1c8403f967200fe3d68c8c80633224018c00b00630174018c43d00631eb4018c03f00610176005805d8042017664e805d80ba01a66488069975601a663c8069991201a6647806980d201ae646806b994201ae241806b887201ae31e806b80d601fe64f807f8c4601fe643807f814200a2035c723072101a60058069856e322202ec2fb07210086644802180160086648802198f200865d580218ad60086650802189061902005cc8f00173244005c00b0043008402ecc9700bb0b8402ec8e100bb0a1402ec0df0161010e14e8c9480433244010c8d50043002c010c0df00432eac010cc8f00433224010c0db0043150c010cc8700431e54010cc8d00430084021c2df00873254021c86900870aa464940219922008646a80218016008606f802197560086644802181b6008664380218f2a00866468021991e008614080218042010e2a18043825a010e1c8804398ea010e39180438086017664f805d8d82017664e805d84b6017602e8069848601a61b080698b7601a61838069992201a66048069849e01a61548c9280bb324402ec00b00bb2eac02ecc8900bb036c02ecc8700bb1e5402ecc8d00bb31d402ec02100bb010c02ec6c100bb327402ecca100bb037402ec0d500bb1ce402ec2d700bb32a402ec50f00bb0aa4649405183f2324a021c1b10a710086648802191aa0086005802181be00865d580219912008606d8021990e00863ca8021991a00862a18021991e0086010804385be010e64a804390d2010e1548c9280433244010c8d50043002c010c0df00432eac010cc890043036c010cc870043) (ReplayFast.packedGroup 6 0x81401fc377007f405c01fcc93007f3edc01fceff007f02ec01fc10d007f2f1401fc643007f32a401fc2c1007f1a7c01fc4a9007f0e8c01fcc95007f034401fc03f1e95024664880918f1a024665080918122028e00580a3833e3222048c01f01230244051c4e7014713cc051cc8f01470b7c051cc9101470e44051c79501470c3422d40919912024604880a385661ef2048cc9501233244048c01f01233284048cc890123067c048c6750123327c048c8d10123028c048c0910197032c06ec74501bb1dfc06ec44f01bb0374072cc9301cb0acc37140dd9952037664880dd854e03762c780dd85d2037616580dd85e6037614180dd8a961292048c0a301233254048cca101233224048c19f01233244048c8d10123323c048c0cb01230ab4048cc9301232444048c09101bb0a0c06ec2850491032e5d58c908147323c051c2e101473254051cc9101473284051c8d10147007c051c42301473224051c0d50147067c051c0dd0147037c051c0a301970194065c1330197324c065c5250fa9028e06e80a3992a028e00f80a39922028e27e80a39942028e64480a3833e028e33a80a3993e028e3cb80a391a2028e21180a381ca028e3a280a38c12028e24f80a3981a028e0ef80a381da028e64980a38196028e48880a390d2028e3da80a281db0ab464440e59922222206ecc9501bb322406ecc9101bb234406ec0dd01cb150c072c86901cb0ab464940dd9756324206cc4b901b316f406ccfb901b309a406cc4250755035621d80d58872090a065cc9301972444065cc0b0cc501be36a806f858e075200fc01f00df3284037cc8900df067c037c02100df3244037cbab00df31d4037c00b00df0da4037c6c100df3274037c0d500df3c64037cc8d00df2354037c25b00df18ec037d18f00df3e7c037d19f00df4484037c78900df1e74037c79f00df321c037c0d900df324c037cfb700df0434037cbc500df2f1c037cca900df0b04037c62700df0c24037c4a900df0e8c037c53900df0c0c037c17700df302c037cc9500df3f84037c14300df166c037c06f01970754065c00301971984065c11b01971a3c065c48d01970de4065ce9d01971b2c065c3d901970a44065cc9f0197425c065c0a101970abc065cf4b0197405c065406f858e01be54e806e81b30aa464640d580160356648878c803f31d400f40d1804e03467f080d18b3a034664a80d1828603462cd80d1815a034614880d1895e034626980d19f5e034626080d1899a034626b80d1876e03462d580d1845a034679080d19e82034622a80d19f56034625e80d1899603463c980d18eaa1722066c28d019b134c066cfaf019b1304066c4cd019b0edc066c027019b0aac066c4c7019b3cfc066c455019b3eac066c4bd019b132c066c793019b4194066c5a1019b166c066c379019b0a44066cf09019b3c84066cf3b019b1e3c066cfa7019b12e4066c4c9019b1df4066d061019b075c066d07b019b1e84066c5c5019b12ec066c39d0461032e01d80cb9f5e032e26080cb899a032e25780cb9e7e032e22a80cb9f56032e25e80cb8996032e10780cb804e032e2ce80cb89ae032e3c980cba0ca032e2d080cb845a032e79080cb9e76032e3c780cb9f4e032e25c80cb8992032e3be80cba0c2032e0eb80cba0f6032e3d080cb83a2032e25d80cb8d4a094205bcc8f016f0b7c02e401f9912007e159801f9912007e00f80b7816e032e15b8c8c816f32443c6401f856a007e644801f803e02de15b8c8c81033284040c76d01031da4040c37301030444040c183010307cc040c109010304d4040c563010305a4040c47b1579007e644801f803e02066548081810202de14180b7860a02de1568c9281033284040cc890103067c040c6750103327c040c081016f034405bc745016f007c05bcca9016f300405bcc95016f323c05bc2df016f324405bc785016f1e54066401f8102007e64a801f991e007e648801f8042007e644801f81a2007e156801f9926007e00f80b7859a02de14180b6803f020400fcc89003f034400fc021003f328400fc19f003f19d400fcc9f003f1d1400fc2ad003f324c00fcc8f003f325400fc44f003f02dc00fc283003f0c4c00f40b7994202de0cf80b78cea02de64f80b78872032a00fc2cb003f344c00fc2df003f10e400fc19f003f324400fc795003f11bc00fcc87003f08f400fc223003f087400fc0db003f02dc00fc17f003f0fcc00f40cb85be032e64880cb8f2a032e25280cb990e032e1a880cb8ca2032a068cbab192103363cb80cd894a033664380cd83be033629580cd814203360ff826081970b7c065cca101970d04065c03f0197119439640b783e202de09c80b7869202de22f80b78af602de0728408816b1df405acf0901a100fe16f803f814200fa040cc910103020405acc89016b02d405bc2b7191902d6647878c8103020405ac2b7191102066488081991a020646880819942020604080b5991202d60cf80b5855a02d615980b5992602d637180b58a4a02d614180b597560246648809190d202462a180918e2602462528091841202461a8846481033244040cc8d01032344040cca101030084040c2e101033224040c19f010319d4040c2ad0103327c040cc9301032444040c86901031014040c28301030244040c49f0103150c040c74501031824040c081016b))))) (q (q (q (ReplayFast.packedGroup 6 0x32a40e8c84b03a332340e8cbab03a3143c0e8c4271925073642581cd856e32320e4c84b039332340e4cc9d0393140c0e4c2990393321c0e4cca1039310d40e4c6010393327c0e4c9430393034c0e4cc8b03930f0464841c78e0a071e214864483832eac07f41bd818a06f605f83fe8377233439841b99d0606e630a8e80835b2ea40d6ca9d0a7106ae5d481ab953a0be20d2ca9f034b2dc429c419f95161ea20cbc0a70a65060e1a1818381c200ba0bfc27502ff04640bfcf0902ff3c840bfcf3b02ff12c40bfc22502ff1ebc0bfc7b11929030e26580c38542030e7ef80c38972030e11280c28183418c060d05b018341e418d409f851a027e13a809f8232027e784809f9e42027e7a0809f84e2027e7d7809f8982027e137809f9f56027e25e809f8546027e1db809f8f1e027e7d3809f8972027e150809f826a1dea036c06d013f06b404fc27f013f027c060c3db018105f61a1817d81c210220bdcd0d04c505e683b8179a0ea05e638a905a82eb06841ff4173830e0d620b8cbb107bd05b664e816da0d605b635b85d88137166c04dc119013712bc04dcf3f0137115404dcf0901373c8404dcf3b01371e3c04dcfad013712f404dc4bf01373edc04dcfa9013709a404dc0fd013505ae5e3816b948a2fda091c4b5024733c410b41218242324a08ec11d0247048c29e416986b2175a0aecc9502bb3f840aec2250f65056e650815b87b21ca20acc4bb02b30a5c27c41579942055e1be868c82ab0fb40a5415197e605463738484829709d40a5c119029712bc0a5cf3f029711540a5cfab029712f40a5c4cb02971e4c0a5cf0902973c840a5cf3b02971e3c0a5cfa7029712e40a5c4c902971df40a5d061029700ec0a5cfaf029713040a5c4cd02970edc0a5c0270297133c0a5c4c7029741940a5c5a1029703b40a5c22f02970d7c0a5c7a10297051c108414585aa05162ef8145881a32a2073c85b01cd050e0d08143835e017a0a0c279224104e61d38139875212ca09ac4c9026b1cd409acfe1026b1ec43d74129993e04a654f851a824f061c28e41178362045e54f8117822e327a04ec47d0139046e141811b8e8a046e181811b993e046e5cd8544822f328408bc5eb0a09045600f81159916045654f8115993e044e65081138bd6044e1ec81088223329c088cb5f03d5043e27f8316821b1a94086c23f021b324c086c1ef1919027623c809c82171b946474109994204260d081098e161952083c607015903fe65380ff803e03fe64580ff98f210c2077c3cf01df14fc2b840eda0ca0ef206ec0dd1941039e63c82ca81cb32443cb40dd8872037616b80dd8bbe037632d86ac81b70fc406dcd0d059d034e05b8c9681a30ab4068c68b01a30ad4068c2b701a316cc12440cb861e2fea05dc43b017710e405dc435076502de00f8ca6815713dc055cc8f0157072413240a38af20b2a04dc0e70b71024679d80918f5e3c8a047c391011f1e540b0405b80b60302040c44f05f100fe647803f83b20982010cc9d0043019c010c3370bfd007e650801f803e008616a8021836e00862f180218be200866548021807e00866468021804202066488081903202061668081992602061548c888043007c010c1b7004300fc010cc8d00430a04010cc9100432354010cbab004300b4010c54300430e44010cc8900430084040cc9f010302ac040c3d501030b7c040cc95010321a4040c2a9192500866508021991200860cf8021992200860108081803e02062f5808197560206016808191aa02062a18081825a02061c88081836e020601f8081991a020614080818bc6020665480818be20206695808185aa02063a280818efe020660180819802020664a808180de020616f8081811e020621d80818122020664e80818a06020603980818552020610980818712020664980818056020606980818cc202065df808186f6020621f8081923a02063e08081816e02060898081832e020604d808183be020630e8081837602060d280818ab602060ea80818c1e020609380818102028e0fd80a388d6028e0b880a382da028e20a80a381de06ca048cc8d01230434048c2a9192501be46a806f975601be121806f835201be0cb81de807f102c01fcca1007f322401fc19f007f324401fc01f007f17ac01fc8d5007f2eac01fc5e3007f32a401fc5f1007f34ac01fc1b7007f0b5401fc29b007f1e1401fc797007f00fc037cc8700df04ec037cc9d00df036c037c0a100df3004037c74700df2cf4037c6e100df1d14037c30700df06c4037c0d500df2944037cc9f00df0d44037c1c100df12cc037c3e500df11dc037c41100df2454037cc9500df1b2c037c1db00df1c643d1403f975600fe3c2803f8f2a00fe3cb803f827600fe643803f98021c3200fd19f003f328400fcc91003f007c01fc423007f024401fcc8d007f3c6401fc4ff007f140c01fcc9d007f2eac01fc8d5007f31d401fc25b007f2fcc01fc165007f10ec01fcc89007f067c01fc00b007f19dc01fc369007f327c01fc3ff007f0f0401fc79f007f1d1401fc06f007f3a7401fc021007f13fc01fc503007f327401fc423007f324401fc8d5007f31d401fcbab007f2fcc01fcc89007f18ec01fcca1007f067c01fce69007f096c01fd06b007f463c01fd121007f3e7c01fc6a1007f321c01fc061007f0abc01fc2a9007f) (q (ReplayFast.packedGroup 6 0x99e0cc84d0834f323c0d3cca7034f007c0d3cc97034f0b840d3cc91034f099c0d3c4d1034f32840d3c3cd034f069c13ccbe30015099e6538267803e1242069c0d304cf3234133c2af191106de0db826785aa099e648826785c2099e2f28267994e099e39182679952099e64f8267881e099e6be864e831b0634133c193021905e60c48179831e0432082d06102f100060818001815a00062768001802200067418001820a0002068cc6d01a106ae0d58ca6833f067c653418183023242125c24b192d053609e814c84c3329c130c44f05f1097e0d8853884af0aa464440b1816232420f6c45703d901761848c90807f00fc02e40d185660342129c8c907c507ce0f98ca08393072464b41a5834a329a128c4390c6106b60d68ca68307060c64341458bde051206ac8d501a9060646a8180849f0c1464b424d8f163242125c0210735090e0c483a4847f04fc1b241b383663222104c2d5041108f61a68ca081b7036c64a412382463282051c0a3192d08c63ad8c90840b2354121414d829a0812114cc97045323541c24227855e1072111c4af0447111c26e421d842201a210bcca1042f06bc10bc3d1042f10d432a412d825a150a108c5f1194101a66488069975601a204fcc9f013f425c04fc5c5013d08163bc82058372322a0f6cc8703db0cdc0f6c0a703db11740f6c1ed039506ee0cc81bb85ca11b20a9c0a102a7029c0a9cc8b02a710c464f407f860601fe29c807f82a61a0a034c06900ff0acc6444069856a01a66388069991201a61578069854a01a66778069991a01a66488069992601a659c80698c0a01a60dd80698c7201a65f9806983ee01a60b2806980d201fe2a1807f8f1a01fe322807f801601fe645807f80fe0e5a034cc7100d33234034cb3900d32fcc034c20500d318e4034c1f700d31004034cc9100d321a4034cc9500d30b8c034c06904230bcc108c539042310ec108c1b10423155425541f796ba07da03fca8b00fd076664781d981420762104c5ad040f2fcc21d41f796ca077a048c4bd012312fc048cfb901233e9c048c425012302443c741d9991e07660ec8512802f3f8400bcc95002f089400bc03b002f3ebc00bc59b002f046400bc4af002f3cfc00bc455002f3eac00bc4c3002f133400bc3b7002f39a400bcc89002f118c00bc4cf002f131c00bcc93002f3ee400bc0fd002f07dc00bc4bd002f02b400bc4cb002f080400bc7af002f1e4c00bc4c9002f057400b4205977e06ea100c22d04030dbc06c4197832e327a073c0e7192d07ce21986cc83e31cdc1cc41c79922071e0e3818083df324c0f7cfb903df03f40f7c27303df08ac35c41eb891219120f4c6a3192105ce1fc8380824f3284093c12702e732a40b9cc9102e70b540b9c02102e717c40b9c2cd02e7324c21341278bc63282010c021024f31d465341138be2044e2f18113824e32a2010c0210227322c089c01f194d02de25d80b7840202de32c8fe080433224010c84b00433234010c2b700433244010c8d50043008405bcc89016f044c05bc84b016f323405bc2a9016f0abc05bcc93016f02dc0b9c57d02e7329c0b9cc9102e72eac0b9c44502e72f1c0b9c89d02e7150c0b9c39702e720540b9c81702e72a2c0b9412791921b6a010c2b50043212c010cc8d00433224010c2af0043034c010c021024f327c093cc91024f0f046454021992200864258021991a008609380218a060086644802188760086089802187a600861548021855e00866498021839200866548021895a00861a88021994e008600f802198ea00865d58021991600860bb8021868e00860e88020824f3274093cc89024f212c093cc8d024f0adc093c2a9024f0abc093cc93024f2914093cd79024d02d683580b5804e02d62ce80b5898e02d625780b589be02d67d780b5898202d626680b5876e02d62d580b59e7e02d622a80b59f5602d625e80b5899602d63c980b581da02d611780b583be02d608680b5816a05b2093cc91024f044c093cca7024f049c0f4cbab03d331d40f4c24703d3150c0f4c89d0af9074652281d1992207461ac81d1872e1dba0e4cc690f81049e0898127994e049e00f812798ea049e5d581279916049e1cb812782ee049e54581279036049e09382f882e7049c61c40218042321a089cc890227329c089c11302e710ec0b9c94302e7034c0b9cc8b02e707240b9c85502e732840b9c5e302e724fc0b9c94102e706840b9c84b02e732340b9c28302e732440b9cbab02e70a640b9cc8702e701840b9c17303a3037c0e8c71103a31eac0e8c13303a3324c0e8c1d103d332740f4c50306a907465d581d184b607465e281d18e8e0c220b9cc8b02e732840b9c54302e720540b9c81702e707440b9c3e102e70f640b9cc9d02e7327c0b9ca9f02e714f40b9c11d02e705cc61c41d18caa14e2089c84b02273234089c4270227250c089c0d30227322c089c1c902272154089cca10227178c089c94102270684089c2830227324c089cca702270744089c1e9022718b4089c1ad02273244089c3c102272eac089cc9f022714e4089c1770227056c089c11303d7000c0f5c5d5088907a665381e9927e07a621181e98b1207a61218c9083a3250c0e8c0d303a3322c0e8cca103a30f640e8cc9f03a30f0464841cd977a07365228bf48393329c0e4cc91039307340e4c1c903a3) (ReplayFast.packedGroup 6 0xb7e54d81a685bb002c2b042418482069a16cca9d034d0b4e54581a6859f2a7c0d342c78d4e069a15fc711034d0af63a881a685731d040d342b18d1e069a153c6a3034d0a7637981a68537002c28e41e98016146a0e7c1a7039f073c0f4c1e9190d0a661d18ca085271e3c149c26d05273d34149c6ab0b710a460d38291994e0a465d381a4843b08740d3428b87b23282143c5f1050f0f6403c4129801604a60d38129814a04a6053812882f702940bdc39102f705ec2e1427f801609fe28d85c284f306bc64442398472327212eca450e4d095615b8c88848710e40b941c18382329a0c4cc910313062c0c4c189093908de6448237948a08de03f8237992208de0a78237834e08de46a8237991a08de0e882378552324a11ac00b1d35069e645800b8016329a0cec0090939032664b80c980420922058c0210191028600b8236805b0414016c501005b0954016c4f1005b06d4016d0550181007e22a801f8eae09ba005c00b003f007c016cc97005b0a94644400b803e002e64b800b8142002e016800b9912002e0ce800b8566002e00586ae8143007c050cc9701430284058c2dd0163324c058cc9101633224058c19d0163230c058c1a701630a2c05841178c6a045a113cc93044f2334121411787fa045a0e3cbab192101ee22a807b84de01ee7a6807b8d563cea03ac23500eb007c03acc8b00eb31d403ac1c700eb089c03ac01f00eb322c03acca100eb097403ac5e900eb0c9403ac2b500eb322403ac1a100eb31d403ac2e500eb0c7403ac2a500eb0abc03acc9300eb01a403acc8d00eb02ec03ac60500eb121c03ac63700eb09e403ac62900eb321c03ac30f00eb09fc03acc8f00eb01d403dc2f300f710bc03dc07b050f327c143c1e70a7109fe648878c844f0c94113c1a1044f3224113c01f044f322c113cca1044f0974113c5e9044f0ad4113cc75044f0a94113c2af044f324c113c49b044f089c13fcc8d04ff2efc13fc0bb04f32fec13cc25b04f3108c13ccc9d04f3195c1aa4267884619c20e3cc95038f0ad40e3cc89038f14ec0e3c2a5038f32340e3cc93038f18dc0e3425d846a0976133825d9952097615a825d803e0976645825d991209760d0825d98ea0976152825d992609765df825d8a1e09765fd825d993a0976194825d844e097632b825c84cf08d4133cca904cf3224133cca104cf10d4133cc9d04cf143c133c2a5192509765df825d864a097615a825d98ea0976287825d97f6097664e825d88460d5212bc6691921092e0bd825c84633c84118cf2304633c64118c4250f5d071643981598c9a3242054c03b0153166c054c119015302b4054c22d015302a40accf3f02b311540accfb102b308ac0accf2302b33cec0acc78f02b33eb40acc4c302b313340acc3b702b3118c0acc4cf02b3131c0acc5b902b309a40accfa902b312fc0acc4cb02b31e4c0acd06502b316840acc0ed02b308040acc159038b08ac0e2c5b9038b09a40e2c273038b11240e2c4251f7106de0348ca6816f040c05bc7af016f16e405bc269016f09cc05b416184be12aa069cc8901a70494069cb3901a73234069cb2101a7108c069cca101a70584069cc9f01a7034c0dbc4311915058664e816180e6058621a81618476058664381618f1605860db849c824b1bd45f9411f86b20f5a080c11f020315f4080c6e30203324c080c101024b3234092c2a9191104061788101804204066478101995204066538101803e0406645810190b6040610e81018202049664f81259942049642d81258b26049664381258042049664781258506049603d812587b21be2080cc8f0203322c080c21d0203164c080c283020332a4080cca702033244080ca9f02031d14080c261020314e4080cc0d020323c4080c8f90203150c080c51d0203037c080c39702030e44080c7d502031f5c080c0a50203273c080c9c902030fec080c26302031454080cca102030bcc080c101024b0f84092c671024b13d41b1411f994e047e00f811f9916047e648811f8496047e2ca811f8f4e047e30c811f833e047e3bf811f991e047e0d0811f9912047e141811f8362047e388811f953a047e64f811f83b2047e2a1811f8302047e64e811f90e6047e649811f83aa047e156811f84ae047e0e6811f838a323203dc59300f7321c03dcc8f00f7029c03dc52d00f70f6403dc6d900f7097403dc07b023f343408fcc95023f047c092cca9024b3224092c0bb024b12ac092c1b10c31047e647811f8a5a047e2c9811f990e047e36c811f814e047e12e811f9a1a047e64a811f87b2047e03d811f8ada047e2c9811f990e047e053811f8a5a047e1ec811f8b6a047e0a8811f9912047e21d811f82b6047e255811f8006047e06b811f994e047e0d8811f82c2047e17c811f8bf2327203dcc8700f7322403dc12500f7047c03dc02f00f70f0c03dc34500f701ec323421d994e08761a8821d8a5a087630d8538808721d402141d99942076621a872e836f07dc0dbcc0b1871069e2f88ca081a70874069c01f192d028664880a181a602863ca80a1990e02863c680a1991e028605081a78f2e069e6b081a78722069e64981a7992a069e43481a7994e069e00f81a79756069e64b81a785c2069e11881a783b2069e14581a7850e069e64f81a785b2069e0db81a7834e099e19382679816099e30482678ab2))) (q (q (ReplayFast.packedGroup 6 0x3224065c0f101973244065c8e501970094065c05701970174065c4350197121c065c00f0197321c065c4570197129c065c4970197329c065c33701970cb4065cbab019717f4065c35d0197032c20c405f80ba017e646805f8502017e646805f8a06017a03fcc9100ff232403fcca700ff2eac03fc66100ff081403fc12d00ff049403fc63900ff07dc03f405f991a017e644805f80be06761548c9280bf017402fcc8900bf015c02fcc8d00bf324402fc8d500bf009402fc04d00bf012402fc04700bf011402fcca700bf2eac02fc1d300bf084c02fc02b00bf328402fc3d100bf10d402fc38b00bf0e4c02fc25b00bf0cdc02fc33500bf2f1402fcc8700bf06740f0405381be014e1538053839e0c2a012cc89004b0094029c2b71919009601280539942014e42d80539922014e46a80539912014e21e8053808e014e02280538096014e1e880538e66014e02f805380a607662c181d983b207ce64981f3923a07ce65481f38d9207ce2ef81f388ba07ce11e81f3868a07ce643879483b30ab46444025804a3282074c02b0711009602e80258a5a0096648802591aa009633980258656009202fc05d00bf322402fc45700bf0adc02fc00f1919014e1598c88804b3244012c4fd004b17ac012c053004b3224012c057004b10d4012c00f004b115c012c45d004b0f84012c047004b0114012c04b004b07cc012c2b3004b0ab4012cc93004b121c012cc87004b0cdc012c345004b0e4c012cca9004b009402fc35d00bf1f0402fc4070365014e63a8ca6801f003c029c05300bf32240ec40539922014e007805391ca014e16a80538bd6014e2f18053890e014e65380539952014e64380539912014e5d580538466014e19b805380a6017e21a805f8e1a017e148805f8bfa017e600805f887e017e1af813a801f0684007cc91001f0ba4007c00f00bf0b5402fc5eb00bf0cbc02fc5e300bf121c02fcc8900bf017c074cca701d332a4074cc8701d3015c074cbab01d30cdc074c70d01d317f4074cc3d0489003e648800f8342003e296800f87c2003e472800f890e003e643800f866e003e053800f8772003e191800f8656003e13c800f8dda003e067800f8cde003e338800f81d2003e27a800f801e0772191cc75194d003e018800e85d310d464442c398fe0b0a149cc75194d094e653825396d20ba211dc5830477254c11dc075194d05e618381798b3605e608c8179845a05e67908179897205e67d3817982e205e618b817982f208ee3c8823b864608ee7a681ee835b0c3c1284033806606b6662803682e312c41494067858e05c2030cc8d00c3332c030c2a900c32324030c05d00c32eac030c1d300c332a4030c1ad00c32474030cbbf00c3124c030c28300c3094c030c50d00c3108c030cc0100c3077c030c34f04250176653805d992201765d5805d99220176647805d80ba0186643879c80bb019c02ecc8f00bb2de402ecc9f00bb31d402ecca100bb2d8402ec36900bb322402ec2b700bb322402ec06100bb324402ec8d500bb08ec02ec43b00bb06a402e423b84760dae213836b84b60dae649836b978a01721b4cc8f06d332341b4cc910f19019e648806780ce0da65d58ca6835b0aa40d6cc93035b0abc1bd4177993a05de19b817780c605de1e88177886a0e1a033cc9100cf019c0bbcc8d086d05867f080a8824f329c093cc750a71019e6478067824e019e650806780ce058663a8ca680cf323c033c02100cf0ad4033cc9100cf019c0b0c36902c332240b0c73302c3096c0b0c16102ef10ec0bbc1a902ef2fcc0bbcb3102ef0dac0bbcc9f02ef05dc0d6c1ad06df000c1b7cca906df1b141b7cbbd06df0b84096400382b6000e001836f83aa0dbe5e3836f8552324a1b5c311191d058615a8161991e0586644816180420586399816182c20dae1888c9e82c30f640b04369856e3222033cc8f00cf3244033c5a500cf321c033cc9d00cf3284033cc8900cf10d4033c06706d308ec1b4c309193d0d9609384aa8477327411dc5030475032664b80c9919203221b1c60d192d08e6211823886c3233431b435f992601c66448071825a01c6243807181be01c21a0cca706830b4c1a04357854e321a1aac2ad19110d362be834d91de0b721a2c34519410d1e2948218868b055c1a2c441068b14bc1a2c0eb068b013c0974341981a0be219dc77d0bb103760d080dc86630a0c198c32505950cb6644832d880e0cb602781328637113c6534235977a32a20d3cc97034f008416540a1846a028205bc235016f02dc0d342318c52069a08bc117034d02a611a80a8840308d411841ef846a0802048c235012106ee0dd81a6802f08d400b409f834e027e11a809e83a307440d3411d846a07ba005c00b023906960d281a682ab069c0aac23502a906ae0d581a6835b06b40d34135834e04d611a8134813708d404d417f834e05fe11a817e8297069c0a5c235029506e60dc81a6833f067c0d340d9846a036218cc431034d0c5e11a87ae845b08d41164119846a0462188c3bf034d08fe11f81a6861b14240d343098782069a0a4c149034d051e0a381a680ef01dc0d343078cb2069a182c00b0cc9038e11a80e2840708d410142fd846a112217dc235076908ae11a822a853f08d414f42f5846a106a135c23504d50ba620981a684f709ec0d342e78916069a170c397034d) (ReplayFast.packedGroup 6 0x1c4048cca901233244048c1a101233224048ccf501230adc048cca1012300a4048c5df0123321c048c04f01230244059c1b301671104059c23d0167327c059c0b3016f24e405bc2ed016f0c6c12940b3991202ce64880b3856e02ce46a80b3991a02ce3b1868881233224048ccf501233244048c2b7012300a4048c091016700cc059cc8d0167216c059c071016732a4059cca10167177c059c1a10167168c059c76301672354059c0eb0167032c059c2d7016706f4059cca701670bb42e94091991202466488091856e02460148091990e0246027809180e202466548091994202462ef809199ea02460d0809182ea02462338091888202460d98091819602466448091856e024667a8091992202460148091990e02460e080918b5202460be8c9e8067321c019c04f00670174019c0b300670384019407181a2322202bc4410365003e648800f801e015e64f805780ba015e0238057808a015e02580579912015e02b8071994e01c60e0807198ea01c65d58071843a01c60388091812202de01280b7834202de65080b7886a02de2f180b7843202de2a380b788e202de64680b7890e02de64380b7868a02de22080b7867a00ce0d98033803200ca012cc9f004b2354012cca7004b0b3c012cc75004b2eac012c1c1004b0244012c05d004b0874012c309004b0cc4012c557004b108c012c4fd004b13a4012c4f5004b0494012c0b7004b0b84012c27f004b0c7401240b791aa02de19880b7993e02de3a280b7994e02de16780b780ba02de1a080b7830e02de64a80b7853602de18080b7814a02de1c1826281230f846504071992201c66538071975601c60078071993e01c6167807198ea01c63a38071834a01c60e08071991201c602b807180ba01c66548071812201c615b8071855e01c6154807183a601c614080718a0601c66498071839201c628780718e5601c603880b7887602de65080b7842602de1f080e881233224048cf9f0123003c048cc9f01233244048c30901233d34048cca701232eac048cc7501230694048c2cf01231d1c048c10d012300d4048ce69012309d4048c11901231374048c4d301233ebc048c027012332a4048c64f01233f84048c4cf01230174048cc9501230894048cf3f01231154048cfab0123130c048c4cd0123135c048c4d501233c24048c1c101231d14048d1730123467c048c04701230114048c0490123012c048c35b01230134048cc8d01233c5c048c48701230044048c103012307bc048c091016f132405bc2a1016f083405bc20f016f03b405bd065016f417c05bc5a1016f01c405bc0b701f3324c07cc1c901f300f424d40b798ea02de46a80b79cd202de7a680b79f3e02de15280b7855a02de80b80b78afa02de0e480b7a31e02de3be80b7988602de62080b79f7202de2db80b7a22202de8b480b7816e03e627880f9a2421e82038cc7500e32eac038c8d500e33284038c43500e301c407cc60501f30c8407cc13b01f3126c07cc2ad0d7d01c66508071834201c663a807180ba01c65d58071843a01c646a8071850601c649a80718ce601c609d807180e21a1a065c0f70cbd02c65d58ca6811f329c047cbab011f0b3c047c1e7024d01e68888079a21e01e62398ca080bf0a6402fc599195100d6726803581f2393a012c8d5004b0174012cbab004b0b3c012c543004b07a4012c34d004b05ec64a400f801e009663a8ca6801f003c012c025006b08440db402580ba00960078025994e00960128035992200d65d58035806a017e03a805f864a017e644805f80ae017e296805f87a6017e02f8079884601e6274807989ea01e61228079865201e610b80798cde01e60938079811e01e66548079816201e618e80788163037c058c2a70163321c058c42f061501e602e80798a5a01e6173807983d201e64128078811f0174047cca7011f2eac047c2f9011f0ad4047c423011f0494047c075011f0c94047c63f011f067c047c64f011f30f4047c2e1011f3254047c23b011f0b9c058405f80ba017e296805f864a017e194856c806b003c01acc89006b0abc646400f804a003e644800f80ae003e02e800f80be003e296800f801e00d66468035850200d60658035878e00d60ce8035992200d60d08035994e00d63608035975600d6029825e801f3224007cca1001f10d4007c025001f329c007c487001f321c007c05d001f3244007cbab001f1c34007c337001f3224007c057001f003c01ac25f006b17f401ac1c3006b091401ac30f006b071c01acca9006b321c01ac0a7006b0cdc01ac057006b0e4401ac08f006b00d40ecc1ed03b311040ecc01903b3008c20c41c7994e071e64881c787ea1912029cc8900a73244029cbab00a70ad4029c05d00a70aa4029c053038f324c0e3c12d038f18e40fb40ff994e03fe0e380fe833b00940cec2c3033b32340cecc89033b015c0cec05d033b23240cec331033b15f40cecc91033b014c0cecca7033b32440cecbab033b23240cec07f033b108c0cecb37033b0e440cec543033b084c0cec89d033b00ac0cec445033b10ec1c540cb991a032e64480cb8552324a02fc05f01973224065cca1019710d4065cc9101972394065c0570197121c065c0cb033b329c0cecc87033b324c0cecbab033b0cdc0cec5fd087d00fe053803e8197011c065c04b01970114065c04d0197)) (q (ReplayFast.packedGroup 6 0xa400fc1b9003f053c00fc19f003f0b4c00fc201003f325400fcfe1003f017c00fcca9003f10b400fc2f9003f3d0400fc01f01230a7c048c22501230d54048c185012309c4048cfb101233eac048c2f501233edc048d0830123133c048c4c3012309b4048c4bd01231334048cfa70123132c048c4d7012312e4048c20f01231324048c5ab01230834048c09101670f64059cc9f0167425c059c30901673d34059c0b3016f0adc78b40b381da02ce84780b3874202ce8b980b384d602ce13980b3841602ce08280b3a0c202ce84580b3858a02ce23480b3896e02ce10184da8123004c048c5b50aad00ce648803380ba00ce6538033975600ce4648033991200ce0078033993a00ce1418033850a00ce1408033866200ce1958033862600ce1bd8033991a00ce08a8033994200ce6548033810200ce59e8033890e00ce12880338bbe00ce5ff8033990e00ce1a38033809e00ce2388033888200ce1bb80338b4600ce065803385e600ce01980918aa61b22038c01300e30174038c00d00e33244038cca700e32eac038c21d00e32324038cbc500e32efc038cbc700e332a4038c5dd00e300a4038cc9500e301c4048c12d0123023c048cc9f01230a2c048c10f01233234048c4870123102c048c6450123321c048c7470123076c048c109066101c60068071978e01c65e28071992201c66538071975601c6644807185c201c616980718e8e01c63228037856e3232014cc9100530604014c34105c10036653800d87220036648800d91920036644800d80260036007800d993a003602e800d97560036287800d84b60036654800d978a00365e3800d80320036646800d80aa0036140800d8046003664f800d801a00a609680298cc200a60148037834600de0ef8037838600de65080378bc600de1ec80378dbe00de0b4803785a60be2006c0df001b0a9c006c2e1001b0f0c006cc87001b0014006c00d006f029c01bc183039500a602e8029992200a65d58029803200a664680298a1e00a66548029994200a62f180298d8600a62118029846e0812011c00f00473274011c05d00473244011cbab00470874011c01900473234011c28100472324011c25b00472f1c011cbc500470b3c011c023005314e4014cc9100532324014c05d0053208c014cb5f0053079c014c49d005304b4014c86b005304ac014cc8700530b84014c1db0481008e0078023993a008e009802380ba008e64880239756008e00c80239912008e78c80239192008e12d8023978e008e5e280238a1e008e7cf8023804e008e8c780239cd2008e01a802384ea008e08c80238446008e8358023809a008e0248023808a008e0258023a12e008e0118029904600a60d1802996be00a60f380299e9a00a60868029893a00a6096802990d600a6095802989a600a6784802982fe00a60088029858e00a6158802985c200a67998029848200a67d780299e4200a63c78029837200a602f80298b8a00a679f8029813600a617e802984d600a600f80299f5a00a67d380298b7a00a62618029854200a614b8029855600a61518029841e00a6106802989ae00a62d58029a33e00a61a08029858200a67f08029841600a689081d680470b3c011cc9100472eac29c4019992200665d5801991920066370801983a20066169801984b600665e280198e8e1912009c00f00273274009c05d002701c4009cc7f00272cdc009cc890027008c009c0f500270064009c0130053324c014c029006f323401bc0370123074c048c3190123327c048cc7f01233244048c07f0123037c048c2a7078500de653803797563242014cc91005301c4014cc7f00533224014c023005303d4014cc9300532324014c01300530064014c00f00533274014cb3700530174014cca700530814014cbab00531e54014cc8700530704014c1530053327c014c029006f032c01bc00503a100a6643802981c200a61a18036804701c4011cc7f00473224011c00f00473274011cb370047008c014cc8d00532394014c85b005300a4048c09101673244059c0df016702cc05bc205194d02ce1bb80b38e663282014c02300533224014c04f0053321c014c029192102460118091991a0246472809180e2024663f809190b602466448091801e024664e8091966e024604880b3859602ce03f80b3854a324a048c00f01233224048cc9d01233244048cb3701233284048c091016706cc059c0d5194d02460118091991a0246038809198fe02466448091801e024664e8091992202460148091990e024606b80918342024659b8091994e02465d580918382024664f809182b6024665480918806071a011c2b5004701c4011cc7f0047003c011cc9d00470244011c023016704fc059c13d0167057c08f40238122008e64880238562008e0078023993a008e038802398fe008e64480239922008e59b80238552008e649802384ba008e0ea8023800a008e059802380ba008e0488023839e008e06f802380e2008e63f80239912008e02a8023801e008e64e8023966e008e15380239942008e64380238786008e0538023801a008e01180b7830602de1be80b7839602de1c680b7848e329a059c0ff193d02466448091812202ce1548c92812301c4048cc7f0123003c048cc9d01232cdc03f4071991201c603880918ec6024615b809185863232038c5a300e3) (ReplayFast.packedGroup 6 0x667a68019803e00668cf85b6801b0264006cca1001b020c006c61f001b3224006c41f001b0244006c1fd001b4484006c2bd001b0ae4006c1a1001b39a4006c035001b09d4006c119001b0004006cc93001b0aa4006cf17001b12bc006c00f001b3274006cc8d001b2cf4006cf9f001b009c006c2a5001b405c006c2ad001b463c006c8d5001b011c006c04b001b0114006c04d001b03c4006cfb9001b004c006d173001b41ac006c05d001b078c006c049001b329c006cbab001b091c006c487001b0814006cc87001b0044006ca51001b013c006c103001b06e4006c12f001b08b4006c22b001b037c006cf21001b12c4006c40b001b1e5c006c12d001b3d04006c26f001b3d34006c501001b09c4006cfb1001b3eac006c78f001b1304006c4bd001b3e9c006c2ab001b0a8c006c0c3001b12e4006c4c7001b0edc006c793001b1cd4006c5a7001b417c006c0ed001b1df4006d075001b416c006c0c1001b4244006d071001b13c4006d08d001b0b14006c00d0033211c00cd19f003316dc019400da02e00368c7800d80ba003611d800d8f4e0036626800d82ba003626a800d851e00360b184e48003003c000cc9d00030004006c00d0033143c00ccc9100332eac653400d99220036654800d80020036644800d801a006607b8019919200660098019801e006664e801980ba006665380199756006612d8019843a006600c80238502008e02a80238056008e0388023840a008e21180238aae008e14580238046327a038c43b00e30e34650401f84ea007e08c801f9e12007e790801f9e82007e138801f82fe007e137801f9f62007e7d5801f8986007e3c7801f9f4e007e25f801f8546007e1db801fa0c6007e83c801f845e007e00f8071897201c63c98071826a0cea00cc0010033003c00ccc9d0033329c00c405f811e327a00cc019191901560008055801e015664e8055994e01565d580559912015602e805580aa017e0e9805f872a017e102805f801a017e041805f9952017e04c805f9942017e16b805f8bc6017e21d805f8002017e007805f993a017e464805f84b6017e187805f994e017e011805f83a2017e64f805f85a6017e11e805f84c2017e18a82d0803f09d400fc119003f3c2400fc17f003f3c8400fcf41003f030c00fc26f0ea5000600680018122000604c8001810600060fe80019cd200066448001806a000613a8001823200061118001919200060098001a2e600060078001a0d6000602e800183c600060248001808a00060258001a33e000664880019f3e00066538001804e000602f800180e2000680b80018afa00062c18001819200066508001a242000615c8001857a00067a680018c3e000626980019f5e00061568001856e00067db8001991a000678b8001898200062128001908e00060bf80018556000678480018f1e000626380019e4200067d380019e82000625c800184de000609a80019f5600063be8001897a00061518001818600061db80018f2600062d5800181da00060828001a0c200061178001a122000682d8001a0e200068468001858a000600f80019952000621680018742000606e80018bb2000664f8001a12e000625b80019756000624380018bda000610a800180520006000808986a6020618b815c803f01c400fd017003f3e7c00fce69003f322400fc035003f09d400fc119003f088c00fc05f003f032400fcf4d003f134c00fcfaf003f0ab400fcfb7003f130400fc05d003f0adc00fcc8d003f109400fcf17003f05fc00fcf09003f3c8400fcf41003f09bc00fcfab003f12f400fc2a3003f0edc00fc0c3003f1e4c00fc0ed003f1e3c00fcfa7003f12e400fc135003f1df400fc105003f424400fc00f003f41ac00fc00d003f024400fc027003f0aac00fc4c7003f16ac00fc8c9003f160c00fc847003f026400fc083003f324400fcca1003f187c00fc013003f17ac00fcca7003f15f400fc115003f0af400fc2b9003f068400fd121003f467c00fc089003f45cc00fcc9d003f078c00fc049003f011400fc04b003f007c040c0e501031d7c040c00101031404040c31701030204059c4d50167055c059c44b01672eac059cbbf0167067c059c1d117fd024682a809186ce414a040d05b01030304040d071010313c4040d08d010312dc040c2c501030854040c64f01030a54040c15d051d01c61598c8880bf322402fc2b300bf322402fc2b700bf003402fc91d00bf32a402fc58d00bf177402fcca700bf324402fc09900bf020c02fcc8d00bf328402fc2d700bf160402fc2ed00bf0c6c02fc05f00e30454038cbab0101017e650805f9912017e654805f8bba017e648805f891e017e02f807185f201c608d8071836201c62a8812280bf329c02fcbab192100ce8908033a2e600ce26a8033859200ce1d0803382b600ce2268033993e00ce84b8033842a00ce2f6831e803f32443ca400d801a007e644801f803e00ce15b8c8c803f003400fc071003f00cc00fc013003f017400fcc91003f329c00fcbab003f087400fcf9f003f009c00fd19f003f39a400fcc89003f00d400fc275003f046400fc223003f232400fc00f003f41ac00fcc9d003f013400fc049003f011400fc04b003f2cf400fc425003f121c00fcbff003f3c2400fc011003f328400fd121003f291400fca51003f074400fc103003f)))) (q (q (ReplayFast.packedGroup 6 0xce6448033862600ce649803381b600ce0218033804600ce1568033992200ce5d580338a8600ce06f803385c200ce1538033826600ce5de8033990e00ce031806a8033325c00ccc910033328400ccca7003300cc00ccc7500332eac00cc019191100d621c8c888067329c019cc97006731d4019c033006b323401acc97006b324401ac8d5006b329c01ac0af006b021401ac283006b0b2c01ac32b006b0c4c01acc89006b05d401ac23d006b06c401acc9f006b00d4022c605008b1d1c022c1a5008b007c022c24f008b04ec022c2ad192500d664880359756329a019cc9700670a0402e40239756006200fcca1003f32a400fc2d7003f149c00fc1ad068d006602e8019817615da009c5f31941003e835800f9f3e003e013800f9fbe003e2ce800f898e003e64a800f860e003e2cd800f8232003e26e800f89a6003e7d7800f8982003e266800f876e003e2d5800f9e12003e1bc800f8402003e7a0800f80f6003e7d5800f897a003e265800f8f26003e076800f862e003e0b8800f9f4e003e25c800f8992003e3be800fa0c2003e3d0800f8976003e139800f84d2003e73482fa801b037c09740018002003663a8ca680033244000d12100030004006cbab194d0006000800d99260036644800d854a003646a800d801a003e0078013992a004e00c80139952004e05e80139942004e2f18100801f0064007cca9001f0004007cc93001f3224007c2a5001f2354007c00d001f02f4007c00f00273274009c2a900273234009cb3d00273c5c009c2ad0027463c009c04b00270114009c04d002700d4009c013003f017400fc049003f089400fc0b1003f2fcc00fc487003f049400fca51003f328400fc011003f06e400fc3a3003f178c00fc1a7003f3d3400fd017003f3e7c00fce69003f467c00fc101003f0584160401980020066649801999120066152801991aa006600680198afa00660078019993a00661548019991a006659e8019855a006689080198032007e888801f9896007e1238ca68033017400cc0010033324c00ccc8900330aa400ccc8d00330a9400cc00d0033194c00ccc950033089400ccfe100330ab400cc8d50033003c00ccc9d00332cf400cc1cd0033069c00ccf4d003315f400ccf170033405c00cd18f00333e7c00cce690033004c00cd173003341ac00cc04d0033012400cc0450033012c00cc019003f007c011c0230067096c019c48700673134019c01100671354019c4e500671134019c215006700cc023cbf3008f29440dc40339f7200ce01a803384ea00ce08c8033895e00ce26980339f5e00ce2608033899a00ce1db80339e7e00ce22a80339f5600ce25e8033899600ce3c9803381da00ce056803383de00ce26480338efa00ce0828033a12200ce08e8033897600ce13e8033a11a00ce1628033852a00ce14780338a46038a011cbab194d007e8b4801f8742007e624801f89aa007e380825a8033003c00cc0010033324c00ccc8900330a9400cd01700330aa400ccf170033235400cc00d0033069c00ccf4d0033323400cc65300333f8400cc05d0033325400cc22500330ab400ccc9d00332cf400cc1cd0033004c00cd1730033006400fca51003f06e400fc01f004713c4011d1690047459c011cb89038d007e734801f9912007e01a801f9f3e007e026801f8092007e022801f8096007e054801f8022164200cc0010033324c00ccc8900330aa400ccc8d00330ab400cc00f0033327400ccb3d00330814653400d99120036000800d99260036154800d801e003664e800d991a003659e800d99420036006801981aa329a006cc89001b0004006cc93001b0aa4006cc8d001b121c006cc87001b013c006c019001b003400fd121003f328400fc1a1003f003c00fcc9d003f011c00fc04b003f011400fc04d003f03c400fc013003f45cc00fc023003f135400fc32d003f04bc00fc005003f052400fc079003f037c00fcc93003f322400fc2a9003f323400fc797003f2cf400fcf17003f0a9400fd017003f0ab400fd18f003f3e7c00fc8d5003f017400fcca7003f467c00fc1c7003f007c019cbab00670814019c3f50067102c019c5b70067064c019c00900671d1c019cd2b0067150c019c35900673d34019c08f006706c4019c8730057065c05040238032008e65080238342008e0078023993a008e00080239926008e64480238552008e6468023967a008e15680238bc6007e653801f838e007e5d5801f84621d1a00cc00d0033328400cc1a10033003c00ccc9d0033000400ccc930033322400cc2a90033323400ccb3d00330ab400cc8d5003332a400cc5e30033329c00ccbab0033121c00cc2050033035400cc12500330fec00ccc8700330cb400cc005003306f400cc47100330d6400cc2e100330b4400cc25709f50036650800d9912003601a800d80020036649800d808e0036025800d808a0036026800d81e20036009800d801e0036835800d8106003604c800d8122003620f800d8c3e00360068019995200662168019871e00660158019992600666448019854a006680b80199f3e0066734801984ea006608c80198552006678b8019895e006677f80199e12006679080199e82006613880199f5e006601380199f72006626080198556006626380198b4e00668908019991a00661568019a31e006602e80198816) (q (ReplayFast.packedGroup 6 0x3ccc010cfdf00430d64010c28300430084021c1d5008707ec021cb9b00873274021cca900870e8c021c2c10087178c021c14b0087172c78b40418c3201066548041994e010600980418052010603a8041992201061a08041994201061708041804201062f180148073329c01cc013007300a401cc0750073324401cc3410073060401cc22900730b8401cc2bf00730a0c0104029802600a6648802991aa00a601c8029992600a64348029830200a648880298052010615f804184aa01060b780418a7201063a38041991a01060d1832680730ab46444033850a0052009cc9100272354009c33100273224009c3410027329c009c01300670b3c019c2d90067327c019c0330073095c01cc18100730e4401cc1d50073324c01cc2ad006f322401bcc91006f235401bcca1006f049401bc0370073164c01cc0bb0073008c6434037824a00de2118037994200de0018037991e00de646803783f200de03980378e7e00de64e80378d8600de12d80378bc608d2019cca70067004c019c2cf0067327c019cc9100672354019cc8900670d04019cca100670a9c019c2e10067321c019c033006f049401bc423006f05dc01bc25b006f2cf401bcbc7006f07946464033992200ce1538033990e00ce6538033802600ce1678033993e00ce644803391aa00ce1a08033994200ce21c8033828a00ce01b8033807200ce64e80338066010610b804181ce323201cc2e100730ac401cc8d50073322401cc35900732cdc01ccbff00732f1c01cc2ad192500de6538037992200de46a8037994200de0098037859e00de64f8037866200de0018037991e00de2da851080273244009c8d500270cc4009cc8900270d04009cca100270be4009c53900271d1c009c351002700e4009c0df00270a9c009c2b100270b84009c39100270084009c14500270104009cc9d00270d64009c0370027004c021c69d0c8901066438041994201060018041991e0106339804180c6010618c804182a60baa010c619004332a4010c53900430d44010cc9100432354010cca10043329c010c02100830494020ca450083108c020cc9d0083034c020c3e10aad00e616e80399202150a010c747004314e4010cc9100432354010c3410043000c010cc8f0043329c010c20500432fe4010c1a900430654010c4230043077c010c49f004304b4010cc8d00430b84010c30d0043074c010cbc700a1000e65080038072000e6448003800600861888021993e008665380218be2008615a8021854a008615980218c0a0086649802186c200861ec80218042010631385388073000c3594021804200e610b862080433284010c5f10071000e15a8003992e000e02e80038006008629c88228007069c001cca700070b64001c2d3000706c4001cc9700070084001cca100070684001c05d00070c44001cc9f0007208c001c30300070f64001c25900073234001c36500073284001cc89000710ec001c43900070aec001cbf90007000c6544039836200e608b8039840e11fa019cc9d0067141c3004023967a08e200fc2df00cd005664b8015802a007e653801f98ea007e02e801f8502007e646801f91ca007e195801f9942007e00f80239926008e0118033846200ce6488033975600ce3a3803386c21912011cc89004731d4011c0231921007e64b801f9942007e653801f98ea007e644801f803e00ce0118c90803f325c00fc05d003f0a0400fcc8d003f239400fcca1003f329c00fcc75003f0cac00fc231003f00cc00fcc97003f005400fcca7003f31d400fc05d003f0a0400fcc8d003f239400fc313003f0cac00fcc89003f324400fc487003f039400fcbab003f321c00fc785003f1d1c00fc261003f038400fc0d7003f04ec00f4033994e00ce64b8033850600ce00a803380ba00ce1408033991a00ce4728033994200ce63a8033865600ce1188033991200ce0998033992200ce2438033975600ce64380338e8e00ce3028033864200ce3228033848a00ce0df8684805f31a4017c915047500566538015992e005663a80148033136400cc11900333c2400ccf210033325c00cc05d0033405c00cc14d0033171400cc37900330c5c3a540159922005614180159912005600a8019995200661668019855a324a00acc97002b322400ac283002b324400ac8d5002b092400ac313002b0cac00ac043002b00cc00acca1002b006400ac001002b017400ac289002b09dc00ac231002b121c00acc87002b011400ac2f9002b098400acc47002b0d1c00ac475002b14bc00ac441002b0054017c2ad1925005602e8015990e0056046801584c200563a380159a260056648801591aa005619580158066005614180159222005664a8015844200566438015991200561c880158f2e00563228015864e00560ff8015965200563428015825e005601c8015805e005602c80158082005600a80478396011e1a4804783ba011e1cf851e808b2eac6484043992e010e02e804385023232019cca10069006664b8019803200ce6508033994e00ce63a8033991200ce0118c9080330064019c0c5006702fc019cca70067325c019c283006705d4019cc75006702f46484019994200666538019800a006664b801980ba006614180199922006646a8019803200ce2388033818e00ce6548033814600ce6318033859a00ce3d380338342) (ReplayFast.packedGroup 6 0xc400cc0290033327c00cd09700330b3c00cc1a500331d1c00cc10d003300b400cc03d003332a400cc2c100330e8c00cc01f00332fec00cc12500332f1400cc08f0033181400cc12d0033323400ccf1900330a9c00cc2c700330b8400cc2a9003306e400cc13100333edc00cc09b003313b400cd1210031007e650801f9912007e648801f8006007e647801f800e007e15a801f8062007e016801f807a007e654801f8746007e8c7801fa33e007e160801f994e007e014801f993e007e167801f8e8e007e0d2801f821a007e84b801f9f3e007e80b801f8082007e734801f8026007e64a801f844a007e7f0801f9e9a007e211801f8be6007e338801f991a007e78c801f993a007e154801f84b6007e6bc801f8b76007e7db801f8f16007e098801f978e007e00f803f89da00fe0dc803f819a448201ec007007b325c01ec041007b328401ecca7007b143c01ecbbf007b327401ec267048d00b603b802d823200b6653802d800600b6647802d994200b6003802d856a00b6644802d992200b6018802d805200b664f802d859e00b63a3802d834a00b6086802d9e1200b684b802da02e00b6009802d9fc200b67a6802d992a00b6112802d807600b6231802d9f3e00b67d7802d899e00b6263802d844600b679f802d88aa00b67d5802d898600b6266802d876e00b601b802da2e600b68c7802d992e00b6734802da33e00b62f1802d9a5600b621f802d995200b626a802d884600b601e802d833e00b648e802d8a1e00b6395802d977e00b62db802d991a00b678c802da24200b664e802da0da00b621d802d83a600b6154802d80e600b6790802d9f6e00b6109802d871200b679d802d897a00b6335802d8c3a00b61a7802d8f1e00b6265802d90da00b62ad802d811e00b6280802d9f4e00b63c9802d82ce00b60da802d89e200b625c802d81da00b60ea802da0aa00b6264802d845e00b60fd802da0be00b63be802da0ea00b682d802d805a00fe848803fa0e200fe887803f80f200fe1dd803fa11a00fe05c803f8e0e00fe0a0803f828e00fe056803f81020a3a018c283006300cc018c2cd0ddd00a6650802987b200a66448029856a00a60038029992e00a60008029808200a60098029992a00a60018029991e00a601480319a1a00c601f80318ae200c606780318ada00c6211803197f600c65f98031977e00c665480318a6a00c60218031991a00c62c98031990e00c601886d880870f64021c57100871504021c0ef0087323c021c1d30087092c021c10b00870274021c19b078900fe650803f87b200fe644803f856a00fe003803f992e00fe000803f808200fe009803f992a00fe001803f991e00fe2f1803f887e00fe089803f995200fe211803f834200fe48e803f8a1e00fe395803f977e00fe2b9803f993a00fe0bb803f887600fe17f803f990e00fe01e803f849a00fe646803f872200fe0c4803f879600fe036803f80e600fe3df803f849600fe307803f842600fe1d4803f827200fe049803f890200fe03e83c880533224014cc9100530ad4014c0070053325c014c0410053004c014cc9500533284014c0030053323c014c029007f178c01fc43f007f32a401fc423007f247401fc50f007f1cac01fcbbf007f327401fc177007f10ec01fc2ff007f321c01fc03d007f323401fc49d007f074c01fc7bf007f07fc01fc33504c900a6650802987b200a66488029856a00a60208029802600a664a8029800600a66478029819e00a62b68029807e00a62118029990e00a65fd8029890e00a65e28029893a00a66468029801202aa003c041000f3224003c013000f3254003cca1000f000c003cc8f000f329c003c5f1000f0b6c003c1af000f0a94003cc93000f0ad4003c069000f0abc003c2b3000f3244003cc8d000f0d84003c491000f0a14003c029000f1814003c593000f1d1c003c1df000f023c003cc87000f001c021cc9f0087029c14340418006010610e8c8e80730f6401cc7330d9100de2d080378b5600de38a90628053000c014cc8f00530874014cca10053329c014c0210053090c1184021994e00861678021993e00866508021846200861ec80218dae0086211856c80273224009c0130043325c010c2b300433224010cc910043004c010c0290043008401bc2b5006f1d1c01bcc97006f0d0401bc02f006f324c01bc869006f150c01bc2e1006f049401bc03d006f14ec646402f854a325a014cc9100530ac4014c2b504ad00866538021859e008664f802185b2008665080218026008664b80218be200861a0802180060086647802183aa00861428021804200a610e802987b200a62b68029884600a615a81248043329c010cca1004317c403440139922004e1a080139942004e653801391aa004e00980218052008603a8021807200866498021804200be167802f85b200be15f802f993e00be12b802f872200be0ea802f806e00be141802f802a00be01780418bc632a2010cc89004300e4010cc93004303f4010cfb90043329c010c013004300a4010c0750043405c010d18f00434484010ce6900433244010c8d500433e7c010c34100433284010c00300433d34010d19f00430be4010c53900431d1c010c61900430d44010c0410043150c010c12d0043095c010c1a3004323c4010c8ff0043240c010c06f00430434010c23b0043))) (q (q (ReplayFast.packedGroup 6 0x41ac006c539001b0e84006d173001b4484006c3a3001b10b4006d19f001b329c006c1a5001b079c006c0b5001b089c006c6b7001b12dc006cbc5001b2ffc006c86d001b416c006c215001b0d64006d071001b1714199400b8032002e646800b800e002e64b800b8002002e648800b91aa002e644800b9942002e21c800b8082002e653800b833e002e011800b993e002e167800b8632002e0d2800b8e8a002e3a3800b8bd6002e00a800b8ce6002e64e800b804a002e005800d85c20036014800d99260036302800d923a00365e7800d864e00360ef800d81f600360a1800d824200362ad800d92d6003628c800d8d8e0036032800c80530004014c2ad1911002e003800b992e002e000800b8006002e00c800b994e002e011800b993e002e167800b8e8e002e0d2800b991e002e0cf800b9942002e009800b8082002e646800b8632002e3a2800b804a002e64a800b9912002e2f5800b802a002e339800b993a002e648800b91aa002e096800b8a86002e322800b82f6002e07d800b801600a60ea8029979600a64b58029855a00a664b8029992600a61278029923a00a63ea802982421462012c5eb004b0054012c673004b3274012cc91004b0b1c012ca51047d008e00380238032008e64680238b26008e64380238082008e0098023992a008e00180238046009600a81da80470004011c5eb1941007e000801f855a322200cc00100330adc6444017897a005e25f80179f6e005e7d3801781fa005e0bf878e8013029c004c3d900131be41254001808200060098001992a000600180018002002618c8009993e00260048017802e006664680198b26006664381da802f005c00cc0090033000400ccc890033324400cc0070033325c00cc0410033004c00ccc950033000c00ccc8f0033074c00cc2a90033092c00ccc930033054c00cc35700fd005e00080178632005e64f8017856a005e65080179912005e0b980179922005e0038017992e005e65380179672005e59b80178e7e005e5908017991a005e64e80178552005e02980179926005e12f801780c2005e5d0803880130004004c007001315a400a4001991200067cf80019922000615a8001a31e00060038001a02e000664b8001802600066508001800600067a68001991e00068cf8001994e00068b980018032000664980018552000664680019e2e000605d80018b26000664380018002002614180098066002630280098b0600262f180099a56002689080099952002626a80098b6e002600b800997f60026092800987ea00260e38009987a00266258009811e00260c580098012007e3a3801f8356007e888801f8362007e0dc802a802f2ca400bc02300bd00060038001992e000615a80019912000600c8001992600061548001991a00062c98001990e000665080018176000678b800181fa00067dc8001a2e600067cf8001992200068c78001a02e000673480018006000664780018026000664a8001844a00067f080019e9a00068cf80018002005e2f180179952005e26a80178b6e005e00b801f967a007e594801f8046007e64e801f993e007e031801f811e007e2fe801f83ea007e0c6801f825a007e19f801f867a007e2fb801f858e007e278801fa242055200bcca1002f000400bc5e3002f32a400bcc89002f006400bcc93002f0aa400bcc8d002f164c00bcc87002f071c0144001800e000664b8001856a000664480018032000664980018552000664680018b26000664380019942000605d8001808200060098001992a00060018001991e000665380018be600065fd8001861e000600b8001993a0006386800186360006000801f9802071a000c3e10003033c000cc8f000319c4000c4f500030c04000c063000319bc000cce900033244000c001003f32a400fc2f7003f03bc00fc2ef003f150400fc42f003f042c00fc527003f015c0124017856a005e02080179942005e64480178032005e64980178552005e64680178be6005e0928017800e005e0a880178b26005e64380179e2e005e07e80179f3e005e8c78017a02e005e73480178026005e00180179e9a005e6478017a33e005e5288017a242005e0dc8017815a005e0148017838e005e00f80179952005e16080178ce2005e337801789ea005e1d180178a6a005a014cc910053001c014cc9700530104014c01300533254014c0030053064c014c18f0053023c014cc9f03b5007e003801fa02e007e009801f9fc2007e001801f9e9a007e647801f992a007e112801f8076007e644801f9f3e007e7d7801f8032007e7dc801f8982007e266801f876e007e734801f9926007e07e801f84ea007e08c801f8552007e78b801f895e007e79f801f88aa007e7d5801f897a007e265801f8f26007e076801f991a007e0f7801f8992007e3be801fa242007e231801f899e007e263801f806e007e117801f9922007e8c7801f9942007e8cf801f838e007e654801f885a007e1d1801f8b6e007e0b686448033001c00cd0170033004c00ccfe10033000c00ccf4d0033323c00ccc950033089400cc03b0033118c00ccc8900333e7c00ccfaf0033133c00cc4c70033324400cc2b50033463c00ccc97003339a400ccca10033467c00ccca7003301dc00cc1190033088c00ccf3f0033115400ccfab0033130c00cc4cd00330edc00cc0370033) (ReplayFast.packedGroup 6 0xca001c0130007323c001cca100073224001c03900070004001c00b00073edc001c3070007006c001cc930007088c001c01300073d34001c4d300070134001c4c10007009c001c42500073c24001cc8900070104001cf1700073c84001cf41000701ec001c04f000712f4001c019000700dc001c0530007012c001c0510007323c001cca1000700e4001c49f00070014001ce690007010c001c00300130e8c004c00d00134484004c0310013321c004c03d001300ec004cca70013467c004c0250013007c004cfdf001300ac004c2310013005c004c00f0013056c004cc9f0013425c004c11100130c9c004c32100130154004cbc500130054004c54d0013059c004c1d500130ce4004c01d00130904004c5c500130d44004ce4d001300b4004c0ef001303cc004c059001300a4004c37900130024798400f9fbe003e650800f8746003e006800fa242003e018800f860e003e043800f8132003e057800f8d76003e00780118022008e1f08022806300d4018cc8d090d00a67cf8028805f00bc648401f803e3242013c027006100767cf801c80233e7c0084007800e3242001c003192101667cf817880af07ac64840558c8a3242029c869192101463cb8c90809f3e7c7d5404d9f3e3eba025c8bf192100966488025804a329a024c01f1921010e648804385620712006cc91001b0b540064035806a3222013cf9f004d005600a80439b1600ca014c01b00531094014cf0900533c84014cf3b00531e3c014cfa7005312e4014c0d90053041c7db402598e20032011c04300450076014801c802300a40084007800e0092015c02b0581011e0cc802480030004305404585ca0092021c285004901061578024807f33bc012403d9a22009201dc2db004900e60d78024806b0abc0124015802a2fd2019c01517ed008e01184e28027004c6484031805200c626284c68037166c08c401980520062009c78d0041003e014800f8042003e212800f8026003e0e5800f8036003a017cbab194d00b60148786805700548c7402980024062012c001192d008e27a836c80430004010cc8d0043325c29d401f994e007e62e800c803b05fc04f40018002324200cc2a3076d005e1f48017812e016a00ac015002f325c00bc2b3191100560008c90802703f4009c08b1925004610f8011803a02a2006c00d194d000665380019756000663a80008017002c008cc970023329c008cc9100230a4c006cbab0001002e1528c888013086c008400782ce001e0b283b0800b04f4002c137000b3244002c2e10a85000e8cf80039912000e21d8003800e000e01a8003800a000e3c68003991e000e7a680038016000e01780039926000e4348002800b3254002c0050013323c3c64005806a00160048005994e001617180058876001646d8005800e00165d58005841200160058005850a001616d800586c63222001c0350007329c001cbab0007236c001c795000710d4001cc9d0007001c001c43b00070024001c00b0007000c002c285000b0254002cca9000b00bc002cc93000b05ac002c425000b3edc002c42b000b463c002c2c1000b0e8c002c209000b4484002d019000b0564002c2c7000b0b84002c08b000b0014006c1bb001b0df4006c363001b006c006c2db001b0abc006cf17001d002e1028ca68013001c004c035001310ec004cc97001308146534007967a001e64e8007886a3222001cbab000731c45f94001803e000600380019942000600080038016000e65480038bbe000e00a80038082000e00180098ce600260048c9c80070064001cc8d0007001c001c00100073284001c00b000732a4001c5df00070054001c5930007321c001c0410007004c001cc950007000c006c319001b327c0ed4009800e002664b800999260026006800985e200260098009800600266478009992a002600080098032002664680099922002646a80098c0a002665080098016002665480098bbe002600a80098b26002664380098082002665380098012005e64f8017859e005e0d280178e8a005e13080178e8e005e193801783be005e07d8017802e008605280218042008e49a80238a42008e5e2802397fe008e0e880239312008e4c9853680430294010cc9f00430b3c010cca90043177c010cc91004304a4010c29b00430c14010c2c70043061c010c1d500432f44010c96b004314c4010c191004315d4010c59f05e5005e647801784960e0a006c007001b3284006c001001b002c006cca9001b177c006c015001b325c006cc91001b2354006c019001b3234006c593001b321c006c041001b004c006cc95001b000c006c583001b216c006c009001b327c006d097001900260048c8e801b001c006d017001b004c006cfe1001b000c006cf4d001b323c006cc95001b0894006c03b001b325c006c001001b3e7c006cfaf001b3edc006c4c1001b1334006c3b7001b3224006ce69001b0064006cf17001b3234006cc93001b1094006c28d001b3cfc006c455001b3eac006c017001b132c006c793001b03b4006c077001b0464006cf09001b3c84006cf3b001b1e3c006cfa7001b12e4006c4c9001b1df4006c105001b4244006c3bb001b3244006c8d5001b1814006cca1001b002c006cca9001b177c006c015001b050c006c041001b160c006c85b001b0084006c747001b03ec006c673001b)) (q (ReplayFast.packedGroup 2 0x8412c4001991e000600180018076000600f80019952000602280019912000601f800080073254001c003000b01246544003805e000e01080038016000e0018005808a0016023800599260016029800580960016002800782b2001e02b800783e2001e14e800784f6001e1a58007978e001e00380098f96) (ReplayFast.packedGroup 0 0x10007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x200000100000000100000200100000010020000000000000210000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000100000000100000200100000010020000000000000210000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x200000100000000100000200100000010020000000000000210000000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 57, 113, 124, 152, 165, 188, 224, 249] 0x200000100000000100000200100000010020000000000000210000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 82 ≠ false
    have hv : Q7.OrbitH7.ext p d 82 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 17) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
