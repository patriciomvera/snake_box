import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x110a1f)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x115195) (leaf 0x115623444))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ba354668c5)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6b056)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239471865)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xea1941a825)) (.fork (leaf 0x1722d452835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e26c4581b) (leaf 0x128649276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x10416f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11a804)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d459835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1cc33837) (leaf 0x12c828))) (.fork (.fork (leaf 0xd216424809) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2744a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1942a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15e2ac4782f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb7d68236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44c839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x10c177) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x73066)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xea19422825) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2ec578ab)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb6d66234)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x12e25449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d454839) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1171a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5)) (.fork (leaf 0x1de2fc588af) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x108153) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2e45a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c668cb)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6604c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc4b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11e80c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0xee1a433827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2344580d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e29c4b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1da394668c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x72064)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xba56d236)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x87)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb6565234)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722d44a835) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1161a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1181e3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102169) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb4561234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21b435865) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb8569236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x110197) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc157b2f4)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x104a07) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1be35c678c7)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7506a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbc5712e0)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a2544681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x107151) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ca38c62865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de344678c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x4f01e)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11b806)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x85)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb5563234)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be36c678cb)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x15e29c4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x16626c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11e88c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b6a170cad90e362a643a342df8e362ba216ecad90b6e2b8216dc71b059d097612e8ada80fb2b6457085b700f90b660ea82bb100a21c2036c06d0b3a2b7a16bc47b08fa1b9a168c8e3035223a2167cad915361d1a166cad504d2017406b42cb95b609a40ef8258858f1a6c37342c595c22a5c44788e2858321b45d48870857f2b54034826901ad0af64c2898703a10aee43e887703a90ae63128ad4856f2aac56c42b391e60aca15ac325064e072a0d5c1ab118a0ace47b81d4856318a456a42af8d36261c33e42ad8de22e4437542ab89d61d32154c1090216074a153c88d112207420d5cadf118206ac46242a5863a0c640e542a180be034a14fc3230642072a14dcf811f21087610e8dda853308746ec428f843a375a146c21d1ba90a2e10e8dd283fb07f467a428983fa33ca143c1fd19e10a0e0fe8cee84ff07f4676420d841a339a139c20d19c909c61068ce284cb08346704261841a337a108c211199509461088cc8849f0844663424d84223312125c2111985090e0058cba84830884631423f8442318211ec22118bd08ee1108c5c8473084c6204219843230c211bc219185d086e10d8c22844b086c610420f982608941078c04846b08946004233959e1a1a118cacd059901f6568807c845f2004571422d95ca2a5c40889d68457223c57042298de22de437742238cae196457a421d9b9e00046e8421780be015210acc39187601be2cd806f15bd084665f81e71981083666d8cdd040f1a8456c41fd99d207ac67540b78bce02dc56d40f1995632a463e8b2918fd038664980e11929002e0058ca5192632540fd800b043e088465280f118a6318c63a800b0442084c65280f1194e322c6468c7d18fe31c4630822918a107ee6338b2718d103c664a8c9318922c74625400b845603c41108c65043e315c10e8c47043230dc10381fd041a084410a81fb00163e3c7c68bc68017002c5ea41fb83f62f8a10ac21517d908461088bfa841b083460541fd83fa306a103c217185103c6110821f0426086410d8c7918f6319c6348c6318a631546248c4b188630c461180f1041e081c6018c0517fe2fcc0658bf081e3304c6068c0f01e2088a115c221043e084c6478c9118fa31fc1138c7518c63154114cc4118722c5c61d422798fe31f46338b2318d108961128bef03ae2fc2112c20717e5088e3188ad6844331640f48c5a843f084c10e8c448427087c1108213041e081c60a8c17181e300c6028bff17e603245f842218436309210fc2191865087610e821b042e309a10ec2191869086e60e8003183d086661581d91859085e0fe8213183107f610681fd18110836108820d17f1084610a821117d5085610a82171f1a3e2c5e2421780162f4a10ac1fb17c1084e0fe820f180d07f610681fd17ed0836108820d17d1084610882131f163e245e1421380162f42108c1fb17bd083e0fe820717e907f610681fd17cd0836106820f1f123e1c5e0420f80162f3a106c1fb17b9081e0fe8be5040e08347c28f83177908360058bca840f07ec5ec41fd83fa081c7c38f85177d081e0058bcc83fb2f6c0fdcad117ad002e5668bc8801300245b8800a83f300245b7800a83ef00245b6800a83df00245b5800a83db00245b0800a800f00245a8800a800b0014582800683d70014581800683d3001458080068007001457f80068003000457e800283cf000457d800283b3000457c800283af000457b800283ab2b4c5678af083a72b445668aee83a32b3c5698aec83972b345688aea838f002c56580088383002c5648008836f2abc00541b59452002a0d8ca27001506be4108006835b207400341ab9036001a0d4c817000d069e40a8006832b1fa400141938fce000a0c8c7e10015062e3ef800a83131adc00341878d6a001a0bac6b3000d05b6358800682cf1abc00341658d5a001a0b1c6ab000d0586354800682bf1a9c003415d8d4a001a0adc6790005056633b800282af19d400141558ce6000a0a9c671000505462e78006829f1734003414d8b96001a0a4c5c9000d050e2e38006827f1714003413d8b86001a09dc5c1000d04de2df8006826b16f4003412b8b02000a094c57d0005049e2bd8002824b15e400141238aea000a08cc571000d045e2b78006820f15b400341038ad6001a080c569000d03ee2b3800681f3159400340f38ac6001a075c561000d03a62af8006819f14e400140cd8a6e000a065c535000503262998002818f001c2988004818b001c29780048187001c29680048183001c29580048177001c2948004812b001c29380048127000c29280008123000c2918000811f000c2908000811b000c28f80008117000c28e80008113000c28d8000810f145400440858a1e0022041c50d001101e6281800880ef13f4004407589f60022039c4910011019e1d3800880b70e94004405385c60012028c2e10009013e159800080970aac004404985520022023c167000901160b080048087057c002404182b6001201fc157000900f60498004807702440024031811e0012017c08d000900ae0438004804f0214002402581060012011c045000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x35606a8ad481b3036456a42eb800a0baa20bc41715c9107620e8ae48837106c57241ef83de124a026c0030099116622c8ae689ef079c33e44f193722b8a277c9bb15c513b64de8ae289d7213456e44e983f22b0a273c85115b9138e4748ae089c3238c57044dd94ba2ba226dca6115d113660048ac689ab296457444d38f562b6a267c9b315c513365318ae88997297c57444c794b62ba207fc0ff15ad03f607e8ad6895712ac57444c584b22b6a12dc25b15b5130e31f8ad6897b07642c144b78c862b5a257c63915ad12b63208ad6894b18ec56b44918f5a2b6a219c63d15ad10b63d38ada849f1e8c56d423d8012145a10dc42d08662bca04fc24f013e32cc65a8cab195203c411e809f196603c46548cab196a193c56b8c951932320c10d8c67016e31a211ecad50222324c64c8c83043607ee63380ab18d1027e248823d192a324c0fd823d19261294248809f04363214635823b084e085411b8225088e08d45fe8b0b17fd129611e8c9309222b5463f8c83013e086a0fdcc7d190607ec10d409f98ce027c63443b39d260ecc74a43ef95d22a6438d83ee816702cc05781ca858b2b8440882c48947075c41485590a79127656a809d021e035224dc45915cd111e2238c10847b08f464e43e787ce3d5224bc3e71ea5124611e8c9e842b085461e4427884e3132247c2f315cd123656f87fb129e2302244c84f15b9121e05c81dd083d120656f838507162b7423fc7fb11910c3671f830d1c81107e0ec831d083d11f66bb875d1af111d674988f91d2911c66bb87631af111be4298547006a2b52236c701039a075400281d288cb36d41138db288c738fc43f8e4088c31d1c56c445f95aa034c58f80d088b71f2c3d144578be61e8a228ca1f08fa2b92227c47b052d101e15d840703a9112e05a825e88931f1456c441994e229ac57a433f8b1e16442c58adf15aa0e0c069429796aa1162121c8f511e22bd211fcad501b62c2406b423995b216cc16742278f9e2b6c14b8ad90fae2b5a110cadb04d6095210fc1f303e2072a109c5b30c71084619f8ae8841b1a7c37341fd82ee0952070c35911f22b7a06fc41915c902fe0eb853c8017112422581fd041a086466c8211047e08e40058213043e088465d8ca9197a319c11380df18d2319c6558ca9187230ec05f85ff15a9037e6208c5501c231a46338cab1952312462580df0c5a2b5a070cc6318a2318463b8c8b01c2328211cc23918e2090c0788c86847f090c078823f1916328c0058cbc889705ec68144499a0a344a128c17b1a0108661288449047a328c10c823f1919112665c823d193a324c64a8cb719562cac654423d8432322464382270437083c6364219841e08e4639420f847a112422582190436111c107444b842a30fa224c427189d111e606855d181d11166e080071b85110e6fd80051bf9110622082f71c11110656e882b1c110d061a08ad71d860e7476243419d860d04762443f887e2b8c7938a131e4910fe56e8f2508e23c9a1f3cae31ea20f9c7a7443d9ee207e47b942419ef200247bd423f847231dc1208427043e314a11cc23f087a085411c443d884e314210acc39042a2b540358c3a82f733dc67c817b15cd10ae5708ded102637ba214cad90d3e1f143a7442798920b746254425995232ac335866503a9108e71c8e4d1c9e38fc7208e3316b638aa210cad90d3e1f14170441f80c20152209cae914ea1c2453044078fea2152202c94b128a2bd2201c7590eae0aea200c5930e710ff62e985d503a10c46188887f15b90fe656c8ad70b4e18ec0a6874c87ef3c242188f0a87eb1bac0af811903a90fce57189b9174a26ea0a7cad7027a053c31d4313917e2b7a0e7c1cf15e5057e373815f0dd50c3e189830f03a50fc63e986990dcd0fbe5748a59176629821f6c3e715c50fae2578ae887d31f2c31c43e794ee132c574415595d22b8c4c18a5d02aa26da1f2c64903a90f8e0b781390376068a052c09d15ad028605080a503950f861e783cd03950f7e22e846715e50f761a08ad687b72b7c3fd8937112e29cc1ea43d995be23145d288c6826f2b5c31e81370c710f5e5728041008e106a1eac8c115bd0f4e4da8ae287a301a406943bf9e1227b478543bd922224540ea43bb8df62bd21dcc41f166a10621dbc82d03a10ed63b2875f15e90ece484890303a90ec63b48af4875f0be452c43ad91ce2b821d4cd2d1a850e9e2d3874c874b2ddc321437f8fea0752082c10515ad0dd64648ade86d7204450e82e486c323b45c188ea84ab095456d435d93b62ea44ef435b9e7207bc79d435795762b1a1aac1d50fea23221a9ca5d173e298a1a8ce631cf10d3e76781ed1da10d0e7ad8342869b1fec571434996be12c21a2c75115b10cb61968f6486870cb47b1434192de2b8219fc4b3169212a212bcadb04ae2d1c129433d8ffe2b8a190c32115b10ce62e98582866f1c2c33e4335899212ba18bcaa5062d0cc64398b7910e10cbe56e884d175a212a196cf5f03ee3d82195c69f13ad0c5618a8ad686471c9439181d086432a6418bc69f0e8d0be645482f8862b18e45c2863a86171da417a430982a20752181c7210e3e074217ec69903a10be645381d085eb21e443d8af485d3053c0ea42db85b62b62173c80b10d10b964358bad10d10b8e12b8ada835706ac56f422d95ca0af4116425384a6) (ReplayFast.packedGroup 6 0x18ec05f46578d2e14a2325cad5005a048406a464388a211e443445c785761d942e3464183ca078c2e7463f8b4e191c322463d8a8202fa31dc6bd0d76074231cc173039518de3f688030a3d0d761ae8ae487eb21a443681a707e900a601483d08c6304cc317c14b025918b656a80a30bc518a609981690259189e56f858f1512188a312c13b029a130a311cadf0ff61592310c1d50576201c439461f95c613b427787f70c3b1a140ea461992f625f40e846158fe2147a203c40715b918162d38759068a2e4c292460193d227ac0ea45ff83ba076c2e7406f80de2b521e8cad504ee0f422fecae9099207941f545e78f8e2b622f1cad504ee017406943c987960f240e5419b83362ce40ce45d9837606fc0e943b987722b922e9c277026606722e8c5e909790e561ca894f15bd173e1828307039517365b98ad5006a159c49b80d30b9701a456f45c99302260c0e845c785ea1d7c15d45c59302170e405851e8acf159c49e839115bd159e4a18adc8acb2b7c49b83d48ac72b5406d8b1501a9158656a811f00ca035a2afceeb1df90a3676f8ebb0519152674b8ea884cb0994744453d9cda3a2229dce6d1d0514e67228e5a846f08dc71744459c3638ba220c445088114de6be8d928a0f35f46cc443d887a359a27acd511acd122e6a88d6c84ff09fc6a1417b82f6347a232cd091a3d110e0bd8d188857342468c428b8516159c74c428b84ca1594742426584ca158c737426584ca158472e426584ca11947234265846e110c7184237885608dc132828b1bc910ae2158e1c846f122c11b855f1b55122e23685491b2911b621f853d1afd10fe21e853b1ad110f621e85391aa510f613f85371a8909fe130827f1a5d09860bd82611a35085e0ec8011053e085a0bdc24b02f6342a1cfc52d073d0f9e37c81c508d90cde35d897d03ce1a6c3418336867322a42c581d90e2a16bc19c42a38fb61a32040c2a301010b5624582d48513141c27a420f841e0a22112c20f1932089421f8cb08497083c125843d19350d6e1ad83e68ad315a41f3456d86b615b22e0c5690ad916fe7838f168b7b3c1478b45bb9e0e3c522dccf051e2916de7728ef68b6b3b9477a45a19d660a622cfce911d4916767478ea48b373a4475145939d1e3a8a2c8ce631cf5160e71d8e508b0338f4728457f9c76394a2bece3d1ca515ee1438e26843b367c10e45799b4208722bbcd731b1115d66ba8d8a8ae7352c6ae400b801634ea2b8c00b1a710a2664c824a841f0a241078c6e851331ac64242419ed20902139cf67048109467b38f6c813f027c6914235813e3482005c09f0016349210cc2351a19027e2b88251051209cc04f821919ad15c611a8d108adf08d468742419ed60902196cf5d06590f9e7a683e68adb3d2c1f344979e92125a2b5cf47092d0d6e791835a8ad33c841ad44479e3e111a213cf1d088d0d3e78d842685333b0414c428f9d7e0a3a1a0cebd069e0d04764434f869e3b522b3ce810acb39ac2b1ce590ac3390c232ce2d088710ac70c42879bd60a1a141cde9050509c66f382708883378c132442b851611042218de1085637c2221c4431bfd11062208e0a843b36c410e424d9b5e093211dcdad047511166d482368517157c14584451b4e11946db4445888a37122afcd910a9335ec29ecd650a77353c29ccd410a6f34ac13fcd1704c305ec683424b995e08920bdc43f02f609fc1308cd1195a092a0bdc17b19f510fe64b843d98d6320210acbff04290a6e5fe821484830a6c120843d1eed09061208f7e85370a6c21f843d1ee910fe1208f7c86b70d6c79b843f1e590d6e1ad8f40888f111c79a843f1e55111e1ad8f3e884f109c799843f1e51109e1ad8f3c85330a641a08ecc85330d3c76c428f851e0d04765428f869e3b5a146c28d06823b1a146c34f1da50a1e143828d085637e2146c4431c0d0a1e2208e1285070a0c143842b1bed0a1e2218e0485071104708427184e20a0c2158df48507110c70142718882383a132c26504e210ac6f9427188863802132c4411c19087610e826508ca36fa132c4451b99093614c824d08ca36f2126c4451b9508ee147823b08ca36ea11dc4451b9108de146823708ca36e211bc4451b8d08d611a8287013e3354138423582f633fa112c225050609941268cd2844b05ec67e42158476109c10a8237044a08d42234535806a2b521e3c3c715ca25fc57145339e5e1144798453193061a0c38984f68a5f3ae41c38eb68a5b25b457043bb91ea23c41dd82b289032b6c0bb822087bb0e0c240439d87062b7c539848080ab076402e805486af0d5c1ce83dc86af245c1bc400980120d5a157c1e7055d0a5e14b8ae684b32b6c12a8b3f04b112c62588ae885a30b44570452b89622ba2254c4a915d112ce2598ae8882b105457245298e9e2b62293c74b15b114963a68ad88a471d2456c4521800e1f921a3c34715bd147e00087ea8a3b26dc571451b93b22b920fbc1f71561146600288228a13275c57241f983f2142206bc0d715a9145e3d48ada8a2b1e9456d451383d21742288c8c715bd143e4758ae08a1b2394570450b91da2b82282c8c315bd01ee16e8ad100f5140e4628ade8a03000c2b944ff83da25da27ec85515b913ee4298adc825b079c096434b86962b7a1d5c1ed0755124e0ec805481a3034456a40db81b62b52069c0d315a9))) (q (ReplayFast.packedGroup 6 0x504267484f92be1382426c71b067b2a6c532422f845e0cf456e406f8f8e1182035c06b00dd211e234884690971eac00181d290931c6c54c8a64908f00cc0ce484582961052421c80f0a3d210653a8a64907f257c1b5483d826609dc100483b8ace24dc1a3482d83a20af4407882d0a3d20e61138528906f25e454b8a64828b05140b9812c906b38ac7248e4b08c6385c222482387060c7c353482189fa040c0d681d48b970e5413487c101ba25342e5481f953213520e2cd271a5207140e681d287cb191c1f240438402010c10244338ab610ca2fec10d021e2bca098c131028a04b2259cae909660f3c2fe83e089672ba4264852b0966078c14f45fd853e17f240ec0f1049617bc6494779943a0b1c3bc82e4903713241a347958b9218523b1ca1710f61cd2356cadf0f2a141210acae3042a3c0c2df87d70d5916862eb849084ff0a6c68a8ad50ec631fc682827e8ad308543564533842a15a21c8c3910b410a36299839105190d3e10a834e86830e441a0456f853615ba220c52f088109c6297827088db0a6c01b846d1b310a0e29782828af714bc2bd4219853608620bdc037053605ea04fc29b013d08de01b829b0a5e08da21ec29b006e10f221fc29b006e10fa221c0370536110a40cc037053611b46c94817853600dc13f4261853600dc130424b853600dc12540f1853600dc0784573801615ca132c29b0a5e00dc13245c1842a17021adc21506b515b610a856c888f08542234427842a109a2dbc5330b6d16d629985b4851f0e44147429987223ad414c48158a663b82401c5331dc520062ee85e103a11ffe4aa84e88ffb2b5404e837d01ad1fb656a810b005a036a22dc45b15b51fae0bb8ae6830b060c0c281ca8fd30eac57940d981b22c1c06b4301901a0c02281c5051742140a3f3c89b113a07423b9ca730ee51f9602981d28fc7156c50e88688fc335dc1248d788fbf2ba438d8a9b09a91f762d583ac84b32b6c13482588fb72b6454c869f0a511f66655864f195107ee6338c6903f6176c56a47d79e223c4c1df8efb1dfd1f4678487ab1e151f3e13b80d28f9b257c49847c380d201ac1ea47c195aa035458980d88e9f1d3c57047b995aa00cc1c783d08f5b0c34393ce331c2a387a389c523172e118235fc3570146173a2b8c825105207422a3c0a904d2096211ac9ed08762b92005c29b0ae2002c3a88d14801708d4005453395ce3b6c1e38edc853733340a08cce842b14cc5734037806e08543b18ad50a8e0a6a01bcadd053600dc10a452f8d7e1c9c56e43919d723adc19d852f0e262b7219dc39115a909067b78240804f009c01280d686670cec19980d28f57283450581d48f532b5401487368f4f21bc0af82ba8bdf32ac0888ca88bd717ac2f781d08d131a2456c450b95362aac25941a7835a069c28540f381e6041c25247a58196032425747a3898603ac257468d95b2169c346479596fa0dd23c7cad70c8e169c261478595ba13ec27e85470ef606723c1c81113c51e0656d817f0522095a3bdca1315c50e463bd895707222b723bdc95315bd0c5656b85b306291de640681d08eef058437446538ca6194457a46b195ba0aec35881d48eeb2b7415d81d50fee13f23b8c77115b11dce4bc84dc8ee32a6432b476f85e62b7235cc4e10d72142c09e81d48ed32b8454d87658b6613821d3c1e703a104fe09f8135094908966bb87671af1083e56c82bb08060e9a078c20f01e208923b1c29b006a08523afce1f1c651d767848a0d1e15008e06b802301a51d4669381c31a510546570815115b11d3e47b85a909c51d367768efe8e971dac0ea474984a209ca36cc20d0d3e1b623a3cd270e0234a23a2cd4d1aa91d0e56c86930dde05d41a2474195b21a4c29481750ddd1cfe6bb876b1af10ef674983bd1d291cf6292816108c105261ba814907a90c063f7851e85f70c0417d81ca8e6f076c0ee81ca8e6b21b45d3886e8e5f1544436472b9cd239c2394cd270df234a2393cddd067a377a359c6b315c11c4e75b83951d7105462d584e302a21492388c50b027a1382372c03501a91b7654d85b30472058429246d981e61bba36bc5250d871d54361465795b21d5c32b406d80da1664069411f995632a408f812103a51b3627b81d08d97075415986c5900a23ba361c75b15e91b067458e9e85fb03a417e46bf9bba08bc6ef40fb81f603a425246b995c2201428581ad10e51ace35986b78566138a35ac2bb03aa201443946b395c22e0c2d586868d631fdc27342fd820214fc17e86f08d5f3c0478840e181c2074a356c5c1084e0cb42b58251068609ca355c0f9022e1292354c75903a91a9e5ab83788d4b35546b546a389122e8427346a18b1e12f2348c55b06d50ba65708ad70b66138c16882e909851a363ac85248d17165c46546898eb216ac292467f95ae25ac33f468795c20acc0ea88050a1519fe56b85b30ab612ba33ec58b097919ee054838306f119e61e9816d09d919de56d82531676131233ac53f017d19ce56c86930eae14a2338c18902c614a2337c7fb020713ac08184fc86ab2b7c0d582b30b2e0d52336cad70c8e16a4261466995d2077c333c4c90955198e56f87fb15120f52330cad90d3e16cc55284608cbf2b7c2cb86228c3f2b8c300861e8c0b181456c465d95be2a2424642c38146029c0e5422f845e0b0c56f465983a2) (q (ReplayFast.packedGroup 6 0x31a40fd80ab15ad284e40a8e36941b2b7c4a6859906251f661c1809d06f1092e12580f10fb23252504cadf126e0dd2502c54109f5280e03580690a0906060be8181056927f60bc81730569198656c87d30cc127ee56d826715b6077c0fe49f9806a00cc27d49ed95aa042c4f6430f9c7e0c3c72049f7847636046cb4535807a3bb2126c4fb0f0a14d211dc8030475087640185751ae208746c2857b1b36160c1268351102a164c71b88e71c9a16e473089930ad11106401844093eb200c1264579900615e24f9c803043908de401823693e3081c20b49ef81522b522edc0a9016a2b542ed867e839b00b40e6819e897f12fc0fc49ed95aa00b42b145318d3214c219ec8a10679279e16085530c4127965748a79111e13724f0c4751cfd1d166c288af08fa1d1241cc2e3107110e6574871b15762a542654235887208d40e943c7878e2b9a4efcae1154a16c44cc49dd95b21d0c5c1874093b72b643e287d703a21a641a249d995c22014479836082bf156c3e5815e910f38fc4438e4093af3b9c776484b846a212a33fc67f0fa62b5a4e6c4c103f122ee45d88b7099d146e419855910d111ae235877b15b914265728509176e146a4e2c2070e41270e53988368e9f1d3c34341ab83562b7a4e0c00503a9212e21c884a910316bc25741ab910206aa4aacadf11e625524dfc2dd0a4d1efe3d887bf09a5238e56a810911c526f634e84f693772ba445584d49007369413d8da2813f200c04f89b91a39027e04f8d349373349c6948b431a2918f62f0863c936f172436649978f8a1f4c4cb8ada936b0fb4539834a8cab195432d81d4936700d413b81a493632b7427385cd09f9179e2d988c284af089c12b85e6935b202c2ab81d0935316cc3d14853926e159c429845f80a60d1a150cad503960b0c150438f95aa0e3c019845e934f025c10b49a395c614745d184ee933f17a42f681d0933b163425e499995c213845d8850c932f02d456b499582fe097a4c9ce751e223a2c7808e9f120a22224c8cd0508ca34c469987511a2a10aa1c3c38715b925fe56d82670e6e09524bbc7c70bae130a4bac2270a4925ce01e896f9d363a7423a8e7f0a75028656d826901420952409c81315c125b64088ae092cf01a410048ab91562b824aac7f90d5917c656d8269015209522eacadb0baa17c44aa8ad4862b2b5c4b583148f032b6c05a878092cb35dc1238d7892b7135c0fc495795b60954592825a92ab09a412a45758aea35bc6b0495395c629d41e94897926e225c49845b784d216d60ef825e87230e442db4299853216da138c2990b6908ee11d82709007027c69b45b7900616da1a0c8031de50a1e1a08e971d590a0e141852f050e38a2499c2831c4920561418e2286830d0440a428f9d620a3a2edc0ab0bb62b5a476cae115562b622fbc0ab0bee2b5a2fac0ab0bea2b5a2ffc2690bfe08023e7c0bb11d91e5604887948dbb2b6c1348737098905164a68932825f04bc0a245a195b61f2c2d045438a822b542a187ce8603209418046318dba2b622e2c8a70b8911be386858f0ba105a60b4863087ef11bc56e42bf95aa0e0c15f4217801a085a184cf091e160fdc184425384a62b6a317c3c50c5d140e2818ade8b471c1c2c385a309791a8e3518adc859308bc56682c888cb15bc23247138e262b62266ca97099903fe56b8105164a03fa4a3c52d12d6257c56b80b506f1250e4b58ad6927b29e4265493b9536132a1e1c3c3078a072a056c0ad092524e657483e1095524ce2cc8914925f151427d491794e62ba248ac7fb1512232a488c5c909b9243e1e08ae486c30d8457049098ff62b723b9cae9111e2a5c3b949059d5e0a3a476c8ed15c5240e3e283f491d71a64475490195c2223c54d84e291fb223c57448fb95aa02a406b48ed8c021a1428e48eb8d0613da474ca8709d102e605c8492816f2b5405480d8816302b405881ca815702ac05b8ad491cf0e442da48e59c2e387a1afc261102e0ea43a88d1480570d7c570847515bd0096012802b0409238e56a8063047d08c6117823091c33a6c01ec8151d560d02017c02f007a08123ebc7190e2e07421afce9306be3a52089c01f003a32ac654811f02262b543ec8ad68b7f0f94322424195c63b9c7768f030b7e17041968241068615ac3eb842691a32a0c2744515885a2e7428a48cf88c62b72466ce3f16b639022a4c549051920be4528ae0876f20bc1db48c995b6093c5c384d28ccb04443328ad4918f2b642d5876b105714945c785268cfb1c1c2d8867c8bbf177c2c58707117d036606c8ad485ef0bdc4158adc918b2b646b0847d103b35ac6c0441d95aa31fc40e44158636132425a40a7882a014420e402995aa0e0c56a80a70051230e56c87a30e7a0ba218bc31715b11c8656c85b10e420b3a460c89f1146074245fc8a30edb16c425e44719aee35e4238876d15e922f656d8abf03a20c8c2fc824e84370434087821b055122be6c38d611ad5094e12d8b2104a522b6112873f03a90c2621b8af2833f09ac0cf40998e7a149418483ac812f025c04c81ca912b3a7c7888eaf1e020a3c444c8031de122163db8a1109d10f6e03483da910316540ea487595ca11ec20a486d95ca11ec20e4439887227b457248658bf617e40e841a7834e0cc242ec06900d6159242ac2dd09c118be0be862e90a7159c49b834a90a3) (ReplayFast.packedGroup 6 0x1cfc523caed1a4d14d629a8f0c90973c244258f0a8df3349c37c8d28892f125c56b49a78022004c4d3457995b6077c2f842838af20a0a4f9c9f3050515ee2bc857a865b27cc2bd4251865a09422c8ca470b212c665238e7694a7291c73a409f813e294a4facd9d13e929466998a50900f201c56e4943926e14b44a7894d06f22b5404e894295f72ca456d4a8f95f62b6a50dca1b15bd115e22b8ada88b7116c56d49e792f6279a521ca8f15bd170e44685c2869b11a456e846b069a0cba4bbc97715ad1f3e06187ce8bab17b42ea4795811a1e524c4c3c713110ac658c8ada8467290c56f41bf85622b52097c3c5025d01360a08232807300b408581bf00720132598c3830cb92cbe00382f4965b0c6c3ec4b2b926e1f324a8cad90e3216c43e283168c3b1a74037454b8a9619d208fccab1952187408f46a786360e0c353406f95b216cc03748d19d3e39f474546a18b621a82038c0af00b301c402c481992a22342220c81908812ca63e28705049d2c9e6c08506932739f474345198566180428c81d486470c8c4e1446d91ce38dc2dc8e4d0ad2291c4c9423b88da08ea591c0cf03a12c862d588ee84b72b6c13381df04b52c7e0a185028d5f16e43574b1d91ee1442245c3a909152c6e4af851a8a3320243fc8518960f2b6455285b30fa61a7c38941a183462c1c0d049919322294252ace4b14a92c662eb87c715f523263e288c8962f01ac2814b0b9d362c2a58accab022a32a2589c29104bd11be2d6846e96231fd443b84fa961f29e45744b0d88fa358a30ec0050ca906960d2814107a50fce30e83f288af1f1c22b4af186823c02131c26304bd0a2e63e8d0515e20ea4002828a8ad738fc72088870ad52c2e147888884432b6c0548220961338cc5754b058e6e097a581ce9f1ce2241474382991603238410a4aff9b3627d257ecf09046a3c2a57dc7050f6a145a57ccd3114a12bde3a388ac95e331f456a8d05075202ac394842495df1cdc4574aed87ce34a2575ce4914a9067e019819e95a7078c0f281ca95a304e40d24acf806a00cc2754807929a201a566c59f1d3e239c4828a9e912b291c4738e750b723a2c44a420384062cb41024acb8752355a564c3a909e912de51b8d8107521f840e244978b4e12da1a1c497068528a65148538958f38847194ac589ea14da561c03d1c3e3a6c7198ac19d0e2ae67248a551ce1286e5398a1a9567275c558c00511592abe6938d29038a07a437c4a379aae28da44ac8950ad128de6b088c51ad628da556ce8711c12aae6cb823a954f0ea46ab8d6a80b301642494aa184f2273254fc5b911121abe35785688897099c0ef844a900f0aec4034a9d8a8a122254ac2b30d6a075415d8ba70fea1462547c7fb14e605223d5cf090f563c2a05fc99f03a2155c05f4a8b83a22a1e2d7846e88b71f2c22d8b9908590c361868e14950312ec2954a7f8db2180253dc4450a711fbe3f7884294ef23dc2814a7189822bca537cad712d616cc2614a6b8e3e13de34c84f68e9f2b844b5874e94d31fec18947dd95c223dc3ee499d8e32267212ac1e10e3609541338ada94c7087c254499d8b622672225c29108952986159859507b1297e2a9878e94bb156405f4a5b91161aca2e1c7f30b85290e2cc8a4294b325343fd84ea94af078c45749c3911e270a41acd050155111e7158e21084638cc52388351cea111a517c1490575286e3fd83d48c732b8c3fc863893cf1fcc406851e8f1f25540d546f98df21c040ea44b7818a030c1f284b716ee1e3a4ebcd77145a35e2223ce8b14aa3a7c7388446915f04cc096435d8d2e0d72333cae90636199a403c6a30a8a101a3bbc1750eed200e40381d48e930aec4f3471d8ab21b9a297c52f15c115ae44181d48a5f2044570896b0b662a944cc44479d0e241474d8889007a3c047768f111dfe15b4786832d088e1d241afc56b06850a6e0e8828d90160cc2145c71d143508565178341042a275a055c71d01560d7a01bc8af01561c74401828d0a5e00dc14d828b1d5108764578a2f04390906517824084ff02ac38e827e8ad328bc2b44539915e14e2236c0ab0e3a11b22c8c8af0b210d46457835082f702ac0bd423781561c7411b443d81561c7421e443f81561c7421f44438156110a40cc0ab0e3a206240bc0ab0e3a205a078c0ab01e10ea638e83a88ae71c742b9400b8e3a002c6a58d5e84cb22bc38e80ab10060992196ca2f06590d0e517834294ab22bc72f4a538e3a3522528c71d1a8d291e4578e60948b15042514a43929a198a403c8070c422ddc43743a5874a130a520c2bb0e6928fe4b5855710d1218e400867c90c3154c430886305660d8251dcaa7133128e62eb83e50c551aa63ab86a88f5708d40f487aa946f360c6a684f4946b29cc0348ade94631a0c4a945078a0e08ea504c7fb141123364668e2a945f3d5c4768f58915f39544578e5515c2224c72b48af95be0c7c72b42b99ae222ba158c2b916e60ac2516c249048e074a38ecd3d1a7e07860f08adb0e3a2b62515c39515b9281656e894d140914d677f8e9b0a6920ce4448f00906320c441981d08c732b8c4f484ec82f305e431c4a29888a14de29b8440944f14ec2a44a218ab221ba50fc0c910dd286e05581c502260d7a130c0ab15ae32542f78260883b0744460851e84971f9c56f41fb8156092c20e40ab98ce)))) (q (q (ReplayFast.packedGroup 6 0xfec476840d081e102c77d8f0915ce11441398479028a001c11b8ad915c226742418315013a3c644a684751cfa1f146828219013e35346ac84631c56345468e8ea70ff6002c7338b1d039a19045b541cd86ea0f544aa88f90c2e1be41a68af91aaa3b9c17984550c82385427d8a5710fa21fc15d85cf115a0bac0f5869300aa016410e81d305ba36340e6873d0f261bba32fc6010c32278a0a2cae70d9a2b9c23c827315aa197c0a28a890ff611444a68ad915c20c54145825b0f8a1c144ce836509060902366cae10d172b642288b6484830acc15d82408cbf2b9c32f8ad908a22d94570465f95ce1154183864109620bcc17b847904e62b544a68ad90ff61144570831504b62674145865f0b8a1c6c331863b0576201c5228735140a1a644c1855303ea266c54a465f84e61fec56a894d15c2001c5738455060e1904258828b08f22b6423a8e7d1a0a086468a8d1d18fa07ec2158a511ac2027c6ad8d6f0e8a35346aa8d6b096e27d41798e15102a0bdc00585750506118c71585831e323a9c7a28b911cce255437c83a909ea1a2c4b58c950cbe387c581468b9cce11d423c84631c562b642288287044a2d5a32fcd6118fa07ec21583a909ea2b5456c85070cbe08ea258c3ed14e62dac2588b4f0569198e56c87c50e36171431d89dc89072b643e28ae1104a15c431d87170d321b9c4ee8860800f2b9c1398007090611ec2288ad90cc62b82147ce9b051d198e4138ae512be20445528b3f10e61a5c43e82bb05662c820b5c09b02d5197e1128424884724cc71b43d98aa621ba140c281097d0d9656c86930eae2d8216bc8f70d150a1e15d86b50483154c39a423795b605dc2bc400795ce001c56c845116ca2b82106c7c50d7a155410641f58c761b32003cad911b209cc5738a61000e2e4459b8ae0800f2b9c13988d914c22b640038b3715c1001e56c8ae704e624dc46c8479104e29843e2845115c2257c0038a890e0a189c331865f0e6607d431d880b06620b9415d86d116c107d656c87050f8a27745c38902800f2b9c5b38ad915c209cc46c882714c20b5c23b8473165e2b9c5b38ad915c2257c4ec84751cfa3d14733845104e624dc46c882714c23c6416b87c508c611dc23982771a2a1fec2fb85f30bf617e45c58ad7192a0f6437c800718fe34142f780ab08f238ac10c8d1d03f610ac5288ad91ac2027c6ad8d6f0e8a002c2ba8d4d1aaa35ac25b89f50506160c1a8859303be363455588e315da24cc2118e3314a62bac7458e711d3e3a1c74d828f0532090463f82771a0a111411b8e151aee07d45a642418a7214ec14383410481001e540879107da130442e8a090bfa23d43fe80db01b22bcc56789f906ca001c508821105ea23b426c4b2f965619fc55e8ab70c820274570882704ee24dc3fd8a810f220fb4260885d141217f447a87fd01b62bcc59789f89723190419a4b4789822d1a59bcabf14e6209c3fd85c5109a260c59b4b8f97060d125c3c55306a90f665708ad911ee16ac1ec83610286202c4ed479186e612aa16bcae704e62364530879105ad2e060b988ae94c32b6c05489fa91b32b9c2288ad911b22d9457048d984e62e0456a8ae705ae1e4641385e515c22cac55f86410669190e349852885af2b8423c882715b21f142f2893708a2257c5958abd156e0b5c405864306c221cc2a988f511ee171c17a82b30dea1a4c1148791068a236429442d795b2267423c87c508a218ec52286990e2e0b5c4ee855314c21ad258ec595163904566b08ad91a9a34546828c7d03f610ac08a8ad48517165447b88ca822b0a2c27a8114970b254430c4b8195ce0ddc4fd4b2583a2186434183d284b72b6c0bb89fb164a096a5bfc21f04d6097a5bac63b16ea07425bec27b04d62d8a5bdc63b16c52dd62ac87c504192dc63f9884296df0bcc56e4b6d8e0a1aa439c4b6b87da29cc255427395ce0bcc56e425184a209ca5b2cae50d3e2cfa5b1cadb0e0a1f142484b13838a2be2058c0b1162516362c683d4867b2afc539833c96c30d145c1867296bf061c2674a45933a200452281d0918b23145554b5d9956195465446f78dea1bdc57a47a595ae16cc4b587a5017d2d6e1038a5696b32e9c3ee4b579606141c70f43358cce2da419a4409881e10242544b5596d212aa576c4f50a6e1f8457641158a6e08943f08aed195632a42128115000a275a1d1c39f01020e8a2d0c7b50b4105ae135816b16252d4e078842a96a338dc57bce4d14a516fe73e853a87cf349c6948729038a32541f380050ab625ac2d485d70f9616fa19ac31b066912de51b84b71b020ea40028af696873bbc77f8f13084e0d6c1288b4304e52d3e2068a56960738dc72685910b262c0a5a6c033070a034a5a5c4c900d208125a3c4bb0bf92a0626f8a80862b2b5c2ad87d306292d1637f8af4889705ac2254b039c66294c5758e8b16052d0e1a1834f1e1e3b9c2af4b418a7a25ca32ec0db01aa158c035865c871b0e3406c4b3f95ca2a944088508967b0aec1fb48e395aa17bc6828c7f0156353427a82191a3a07ec2158a51146e2aac13b8e1f1c4238544718aec96773a3474f4b398e6a03a43514b3790ca2caa1dcc8130771072669381c91a5111066a68d61088112361c1848c8a232dfc2884b3591ee143a599c4df097612c2594c0c3012a06aa4cec5dd13392bb668285370882) (q (ReplayFast.packedGroup 6 0x2d9c239847702ee2b8444580b50dae0904570888d096e224431d8add15b2198c38b87d70ae2012a331cadd04822b8444684b7112218ec5b385d10b122b643e28a2513ba2b8c17b87fb129a2234448863b17620ca456c87c50096074434c81df0cce08445b588ed062611842ca86628daf2b5433b80b503be2ccc2db84ab050a29c233bc37d072e0de2331c8dd050d1746120888f15c116261208ae9111e2b822a0cadd129a150419744b7896e162456a823715cd16261208ae9111e2b8213fc74504fe1d1c57c4539844e265c33b44b7896e2b645738ae104b60c5225bc24115d2223c570424195b22b841208ae5000e2ba425b871b0ee62b8a25bcae915ce2b6456d8177096e176c12a44b795b605dc1828ae50cc22b5c05a830712fd120e6a68d6115b2294435284b684ff361455887e2835723640d5424195ce120c5708ad9000e09fc1208ae289070bcc56e430b85661bfc121427f95d22a6c13f871b1102132a13fcae715b605dc2ed8305060e25fa120cae708f22b840038b67112a28944b08ad915aa2ba45398a9b1e86240c38d8439156a137417b8ad515b2240c24186d713020fc438d87c504ee1fec5398a9b1e320c2c0ec85b10e421cf410386631b1a232c4a7824100d616245a680d3057600d439a84e70aa6263454a42419c56118c68282191a2a347463f81fb0856294456c8d61013e356c6b78745001615d46a68d551ad612dc4fa82830b062aac4998e371c9a16443e285b10e7a2b542f7848308ea174464a827f11c62bb47198aeb1632166c29c85030e3a090229ccea70f72385422285391ce63a3474f89050532085401e8e9b1cfa3a1a465cad504ee1fec53987c3169a11b4159839d1196034c2c48b3c8cc72b9c0bb8305060e2bbc2e7430b93022b6438d87c51536172431d86630ab21cd437582bb0b5614940c8830a8daf2b6438d87c509620bdc56c8a9b0d120aec3c8873512b2154c2ac81d5152a17244ff85b10dad240e56d85db1205258656c89fd15d229cc54d8961133a260c4c0863b148927f656d85db15ce2b6c0bb8305060e25fa4b0c71b09b9240e5738adb090207740ed85ce912b225457347d592c22a8c3ea84d891b31fd4356489595c22b640038ae9112a2b6c2ed8177060a0c1c4bf4895957e1c6c54d84cb14e62b8a440ca7315c51e461b2879081431cdc050486195b6099c39b89568fd32b3c036411595ae325408a47e39b0a1d143f08b128e6722b400189d68ddf2ad43db84d28b4f169c1a244e389c62e9c1d64691843e05aa2d6cf111ce23c047438b0a8a0f2b6c3da85e516c50f6615d83d8800f001c57144b195b21f14382836487e32b5c2ad896b028a19fc1f8899e88db21f439a845381d213ea003cae7000e11ec2288ae116ca2b62003cae708a6001a226c5ad095d0ffe4b5869085fb2a243bb42eb902225ac3f142738a0e2c3411d41458f961aec31d899f1101012e2ac863c800f2b9c2288ad90e660514003827315ce113456c8ae7028a001c11b87c504ee11e413987fb08a22b84241804b07060c6c03484c917220de417b84550c8212c4102850b0e3614b433188c7050d012e5708ad915ce051411b87c504e61fec228804b05d627f419382f70962173c2e281e714ae18ec37781d085d72b6411b871b14e62b843e284790ff6114417b82f308aa0bac56c8ae11536290c4a1815085d712c4331828712860dd447985c515b21f14331863b0576075417e84fa80972b8423a8e7d15ce11e4715827308c635846828219013e35346ac8d6f15b2345468e804b18fe07ec2158a510e8a002c2ba8d551ad612dc4fa82830b06399c1a88593000e3a9c7a2846d13fa0c9c17985cf1c2a3c6452b881507fe104471b8f091df60baa236cf4515c211d473e8ae708f238ac13984631ac2341410c809f1a9a35646b78ad91a2a34740258c7f03f610ac5288745001615d46aa8d6b096e27d414185831cce0d442c980071d4e08441fd840f1e123bec1798e151e322054773846c8e672d94570444d88f22b845448ad908a208dc3e2870506ca1ccc4fe832706361ddc15d82f705e611342e787350ba6295c2ac8553006a081c54a82b30d4626344cd85030b86163c0fa473395b21f14570870506ca120c399838309920de428582f70a5a1e4634482868e672b84544877715b21f14570870506ca2a2415d82f70e651dde2cb8a768e670a1c39a8943170d1c7656c85ab11ee2c7c292413f829e04fc28146ef840e1c72366c151050d05260a4882106e9197e47b85890a0512c60ec872116b6173a241c5f50817027433f42eb9c9a08767738894839b1ddc294404b95c22b9c0a28007046e11e456c82730ff611444a68315133a120c0258a730cc60a2c14382bb0a5a1cd45968a5e80972b9c228827308f20514003823715b22b844ce8483062a3c644a68d611a0a086404f8d4d1ab235bc005857504ee11dc2398d151a3a3a9c3fd8f451722399c58e81cd13fa0c9c025894d15c211d473e84631c56358456c87fb08d611a41a68103100e385477385410fa21ca4112869315f236146aa857b1ad6160c6c0835113ea164c40a88e71c6e39345298e8b1d3e241444485bb0ad23c447808efb10222a9432f404b85e60c1c320836906c6173c2588a81154204cc3e183750bfa1e1410481a311f221fc02587e8839b2b9c5c88f450422) (ReplayFast.packedGroup 6 0x2ccc5744a5f818a2ca23f7c88d0fdd28265048ade86932ba41a484a8898f2ba426d8bb5098d20ae4158ad8885b10b456d435386a62ba2465cad9171e14a231ac2270c69226e52f8ade895b12b456b45158a2a2b6a3b5c76b1195221e44d8886933b22444ce4a8791222a1a1abc33b06ad03860708e92875f02340498ae9152e0eba5cec01b002e07125cdc021003a07123d2c7a503a12c8e01985d289ff24d427f4311806a034a0f7c31103dd1efe1f68a75146a20f202bcad50212015c06c46278f7e2b6a2c2c5850c4d187e571897914ea187a266c97909992bb65768ae88ecb2b84552876483d707ac1d9495b94fa2a0c57a468f95d22b4c33346818d1e1a040fa455588ce256a01dc139007514360ac8b22814b14b44b580a506f1038674a802b01c106be0d7850c87d32b5c2aa85ed07d12c763878a7509b526860458b1d0d3626843c14b9995aa02a415f82690e6e03b412f4b978e3e089c34c82ce831b063c0c680d288bf117c1a54b9595be0e0c02f8b9501b20d2c01dc03b0fc92e5656f838300be0d1a5b9cb7309cd1c76134871c97272b5c4b5822707f21cf416c442d885a2e6412747df8fbe2ba2257c4af022219120cfc469033d2e465748abf11421f7e21b8bb90fbd2e262e48ae8970f02cc20f4b718e1e21ae53a84dc835b2b844af8a971022228438841a9835206b44354b6d9e223c04444890516cf264c7504b6587da132426d4b6188e611dc2fe482d871e2b743f8882d15c1259e13484c903be259a483c1df0992010a47fc8ff120e2bd215bc2b7153612a2421c7f110851a9e05486a696b725e45714b5788ea39a25a8cae5143a14225a7ca3715552d36570895f06c12cf63f081c485cf257c1734b379d3a00f2420c70f10812cbe13b896683772b540dd85d905522cae03280d8905b22844164b2594ea17245324b2180be03620d1c141034520de53a8836963f1c3c0e885c90d0607d241bc8a1106d037e06f820703e92c7634d81f49627355456c8d710e89253e5728a1d16c90e1e4a78386946f07ec2b78d1d15f228da464c63b11911c3638684bc8c632b643e38630894f0ad4253862e85172534145413d826a04f42814b0d929e0e0c0a44b0b95ce11ec1e0849a960715c42e1416d87a613b40b68406925f21f4497443f85ee13ea139c43f04e5226656b8c950bde110a3b0c7610b8d103e70a840e8c4f169425e438b95be2264313433b87160cea30ac80d0c2921d61e08874853f003414f8061092518d616e863501f9207e574871b103d2bb638d84d484b32b6c0ee8258958b078412c4a3b95c2204451d4419863626ea1d4c87b142e21ba0fbc41903ed0e3e56a806904ee0e3a11dc1fb0ade347457c842b075228dc6a6823b1ac12ac64b2811e8d6f2b8439e86b6812f209c595405983962b4c04b8058856f0adc5704a8b92c60ba253bc3510b250a7638d89c2847b0a7411e42e98f460ba2538c189171e19c2530c7bd0485297e4458a7d11ea2822522c97b16e1290e53c83548cdf19bc56e4a2d95c22a943ee4a2595b21f5c037493b8b662b62441cae90e1e29e444144ad895a2e24252443795d21c6c49d4431886e10c4579493d95d21c3c49e4045808a07fa03fc2d500fd283644582d683ef07dc57a4821876e2082288c35505661442502c2a7151527fe1e08a8093fb078c0b449c18f7a134a1d5c10f0755265e78c84268373051c0dc45238a46149c5ce8ad8930b079402a496195122c92484cd55103b207455549038f8e084a46dc09b11b50cf638d85c90679238e31782b491b705fc14885b6910f2614180488389962eec263457f9c56160c2bf8e3f1c82221c71b8883102a22b446ccd8113e9232e3b389c11459225631d8afa8a9b1534437421d843a2b9a440c15307a5187656c8aa50c39211e40a8b50907302ec3428b6c8f4b2b5c3e387a48fc700cc1c280d48f4f1ef42944791806a196239dc5b30a49087610e847b15b211445718b6515c11c7639b899488a3114457346ff95aa31fc13046d795b609ac11080a903c220e2345cbb11419198e72685908b130c0c0ac82388883110421e85888ba3118c70b458988fa14da25bc46b08d2120e48484ea843b2b8c573821d0d162b8223cc277108d111e4948927049d103e715846314f50fee39f87e1148d087610e82f315cd09fe2838ad50f8a09ec5be8b8b09a5087610e847915cd090656780da843b090425b8a2515b2087436b8ae0843b2b9c3318d8d15ba118c71585d11e8a3854120858906522b6425b87c5144a341410c8d151a3a358404f800b16ce11cc23b821d03c21c1438b8719095610242548d4d0ae2130426484bb1df60fec6ac8ee71cce2b8473e8f091ade15d423a888d11160a9c13f832d0c763a9c2ac863d15fe160c3738ad518fe20541a8873b013a19dc0fd85931af22bcc21588e70392120c2dc83a915562b14223421d85ee09042c4832916ce174410888ed144a2b6425b87c515c22234448863b15ba0fec23a8f091cfa103c77d86631b1a118c7158e151a0a086468a8d1d1ac2027c00586ff1a9a35646b7857504fe0cb457f8583102a38dc72685910b262b844458ea708ea39f47a28f190c820cd4733821c8dff2b643c8868911b623743d384610ab21a641534663848212dc5128ad90dfe198c57346ff95c21b5e44683f08cc7174412085890652))) (q (q (ReplayFast.packedGroup 6 0xc6c179830705ee087c15b894715ba156c037873d07f21a6415d829a825704ac006800f0b9d04ae17b878b00021e5c570879d13ba09ac01d8ae5078217d40bb82af0bf217ec2f2895f0b9204ac56e846900660a5c17882810ac6087c5b084df069104ae0ef89dd050e02541a488ed03e204aa157c2f715b22cb41798305063614b456e821f050e0adc344812b918e2d2a01dcae100021e5c3c5879d055e00ec574869b15c200043cb878b0f3a17e42fd8ad9062e16ac09582c715c51a6e353838306360bcc50e894715ba2b8c5aa89510c320eba225c8c110850ebe56c83170b562a9434f89dd0db20754300880913c50b1e552869f143a29fc3c1412b8c322b8a01dcae3025600ec1578ae10f2e1e841638979025600ec1578ae10f2e1e743d085f30bf217ec41b8ad712ce050456c89bd105a2192163c76f12f22a5c0bb86a708320c1418383ff0cf62e6456b412b80760abc57080010f2e1e2c3ce85d70bca0bfc56b82f3165a2b7417b8a1d0a5a27743ed832102760a1a01dcae1152e0abc3cb85f50f422b8c4e1897913760ebc26384d505e604ac1c18add007628744d08192855f2b843cb87a115aa17842ee8a1d08961d0454b82bd0e922b8c56a8305060e087c2f085dd00022b843cb82f315ba112c3a082bd152e28743c5879d0326079c34d82af058e173c3c181410aa6180413380610992231c1054749875e131c0e889a115c51d0657483c1063619a2225cae115c6253c56c429380d2241a0c9c5dd0bc215c440082f9032507ce2e48a75098d07c63a086890d69064e405879481630e0c4db400183e22b8c56c87a10326000457283c101620c9c4fe85ce83271f7c5704153860e1a42058c0b108962b5a058c17700022b9457182f315ba207c0588adf0ff60f040f88ad90f2e077c5b5819307822b8c14983c115b2054c0f9429387a6260c0ad821115c223b40374193933e1d241e089810326084457088ed05251d2657082f70b850a4e2d9896b09c107ce57082b700dd07c60588adf03e2223c57041f182ee00045728ae303e62b5c0f880b115be0ca41798add103e1fec2f683c10f2e077c1088b6b15c223b403782a702b622020f9c1f315aa236c0f841f383e2175c2258ad683e302c456f8ae9111e2b82058cae315b217d40bb829315c224a4058831f15b2000457283c10e920adc0f881f30b9d1d2618f88b315aa0bfc2fa82f315ba2b643cb817704d619ec17b8305060e14b410f869104be2b5c03785b30ab61b843978aa881632ba454d88a7101e02c456a85d71002099c56b81e705221d22459c5d708962b5a40fc77b1615203e570812b0f2e1e8457484db114e260c2e4899f1002075c56b8ad5060a0a44139474984be07742e740b184d622cc1f6800115ca17d40bb831f07060c141838749114e00ec40085d703ce1cdc0588ad68e932ba410f83ea807709ac1f68a75146a26d42ff88fb004600ec1a34415878210521d1cba309f50a4e3a4881f0bea1d24407800115ca0f040bb826b0d4e0c141838691043e2b5c12f85d7052627f41d185ce903f2b542eb844b15ad203e2f985e515ae236c56a47498e922b8a3f7c26716091d2656c87a10fbe2b8230ec30705490fbe1cb837b06f100061f787970bea2b645708aa5103e17cc2eb85ed0bd201bc30e85b303a20bfc4b5800115c2207c1f78ad90f2e2a94037820702ee0f3c52b4001901e000456a826b15b21a5c552817705ee173c18382f303e61a4456e825f05260e8c56f82a70fde23bc4e388f70e910e8e19381f315aa0e0c10b805f0cf6009c47d807b00ce0e8a40fc5f507de05dc56b82910b69104e1e782b487df2b8c1338ae912f21e5c3d083ef07da136c54c8ad887df2ba44bc87970bea1e841f78adf1752104c56b85d715aa0e0c0118ad9146a2a6426d43ef95d225e43d083ef15b1104e574881f115625e43cb85f50f422ea456b85d715aa2e8456c8a9907de136c2098a350f7e010c38e85ce903f2ba44bc87a1103e2b625d4c5f502ee0a4412f81dd03b6173a5d2c69d059d2e8656a8383060a1ea2397c87d0e5d2e7e56e893709052db617f8ae68a0b1414356806b01a527be56a826901ad0afe4f782be8ad339c4746859f11ce16e45b6856896b300f42dfc5bf1d392d562ac836a92032b842d588f71536223c5ac890087d72ba45aa83ea8b6b099c2da4b95929a2a0c50887bb09d10dfe573847b0782116209ecadf06ea04f41bf4b2b8ab6287416349b795aa0aa459581d28b17024c0478141136e2b8a0dfc58b037d2dce56e8b7309f92e4e56f809501860acc4478504969f1cfc56c4b0d95c60f0456c894f15c12aa61488b92946f027c682821889e72b9456c8aa909e505b6081816c92db0e14586471d972a2b52139c0a90e3908ee139823a83572b7c4a681aa8a23144456f427f84fe2b6a1ccc3990a5a25b41724817902e28da464c817169d20e64648ada87b302ec1ec4761818e20e20a2c14515ad11b62368adc814b257c05241c183821d8243ac87515c90a7e0f2829e8c2b25ec30a484392f6210a497c92f15b929c60b18a70812f222c04b49ff93fe2ba23f1c7e315a9240e4818ad680971af402545a18b422b6a140c39305011a8644886a0866b0cd45744a8195022ba232fc65f15bd1dde3bb8ade8ddf1bbc56d42fd85fa2b7a5c7c30515cd2cce1798ae69653) (ReplayFast.packedGroup 6 0x20e214ec843109207445338a6d137a1a7413c89af13562dca004ca190f9225a400441b390461ae20d0cae7148a06840f385ce83430a745268ae315c220445738a4516de06841d684e10e22049c17b82f30b9e0bfc0d98add1086074406682c110fa21dc30f8bb0875b068414e8abf15ce2b84296896b15ae2cb40d9ca3315c625e456f863915c220445b782f705e60bfc56e87fb0cf20eb450e8b3883430a743c4879b149e2b8c4bc8ae115ce291423585cf079e28740b9813308b206840d983ae853b2b8c570851f053a2b621d6cae1111e07541598b93026a0eb228fcae705e62b9c522851f03ce173a28fcadd15be2b8c57085f5108222ac450851f05f20e0c0528b54908325e45738a4516de21042e78bb180d213245d7c1e31079291619385f5130a0b742104323911e29141914bad92ca0b1a5d5c069107926ce4d9834d034120ee09a81430a490e8e15d83a30ee9122656e84e7091208bc41d496f8a7a25ba5d4ca1d16e92e8644381d096df2a5c57045a195b618ec2d04a69951229a2590c7fb16dd298e574888f15360d4a248c4d3171612423e7ca6315d116fe734853d0b7d187e5718a7512f2187c0ea8ba30f9d0c0656a82c3164106564bd85c3032a0c02411c82310d12e7641382868a27165c3ac88f70a25181656c87050f8e18125c6cd271a522e7438087aa96e319e40a44b3995ba21f459c4b6191562ba251cc7b50b3228e25a6c4c914ab0f0425a444595d62954466844496232b643e9869904712c2e57488a90fbd1abe56b89630425085677d8e8b0b3e3a844738905042a222401e86af1d361d741d9492f929a24ba35fc33b129a1afc56a4855815e21542494b09952e2dc2310c2f705fe0bcc3108adc8f4f0c74193891715bd188615d82c1143a154c31044d795ce05bc1bf427995b20ec43d382f483f3135c13c838103f12c161e788ae95530af45744a9d95360c0c26a4a8b85ee0bfc1754a7f85e62b9a3b3c76715b114761e3851c927b2ba4447893c94c3042c01680dc883b107456d4a598ab61f4c4e34a318e6e0152322c55b0c891cee54d873a84e70a4413949fd85e62b7241acb1315fd01ce1ef8af308b201cc0d0474595b21d146b78d608f772b6446587c914c1098e142826288ef11cc23b8af28f6720d427a46e78f661eec57a4449840e1124373484f94622b8a0f5c1eb01c1146e4088a1d0a351d063a08e928b032b84408884e87970f2c4fe457d8afa16044668e36886710cc56b4a3f92d62b824ddc9bb15cd280634c8a24885707ec21549ef933a1b624e3c5b30c8b25ac32249c38f6a166454487608b8f2c4456e43b190f621e40e083b10b8d1dd63ba8adc844b2b74112873f0ee926ee182830715a51dd615d8a9d0ee91a9e35383f6936f24bc43e85450d4d26860ef8ada92cf347457c444d95ae267c22681d0920f2bfc0ef8d8c89e313c457146818116023c04987230d01141656f8375070e141247fc05f09250f6e03583da91f705dc05a825515b123be2818b6e91d72b7c445837491b7257c40584e0918f35bc6c248b39402281c57a48a58eba0b1a440ce2b08c62c22109cad70fa6084a381c12115c11bf66938d290dfa1c0c57a462b8b3218aa439cab717291ffe3dd8ab50ffd20de30089e2868f0fb451a8346905b222c56f88a1114a19a2411c0f910e5203e56b87c70b662a2a404c2ff15cd200e17f8ae69003075435485ab0ea5176e56c87c70b661cf2090c5db15b1034609080d08e5711d4395444b947e18621dbc1d1076e112a3c5c3b50ea51d2652c8adc89e313b45c684f08e8323fc74a452b88a2116221acad90e3601ba217c8ed153614aa10dc21b085e10d42fe46d983a215c402546a7974612221dcc87105820ee20dac869036a21c22aaca731cd10e4e1c985548d372b5c4b58902833727e427e846b03350f3656983cd042104ee294813b08c1053e56b855b029d151e39b85f08a3f223c4118ade89c716ac47b88ee8987181432b820f1005123e56b85b312c61f1c2f984c288f32b5c2ad896b0fa616cc252441d83be151a125c06b00d2092c25e426f84de07e21a4c1d11016107218bcad90d321f1435488ca85e32b84402899885c7138c57042c78766000c07042af82de11e214dc2270f8a0b8a0f9c46b08a211620f8cae1056620144458b4c83272b8c570803b15d205dc0c981d70bf617b456b85e115aa2b643d087df115619ec1828b98832700ec5748ae10f2e1e2c3d08ad915362b8c3ef82f903ce1a6423082dd090e173a095c1f315d100ee0bb803b02ee075c2f685fb0bc22b5c56a8b2d060a2e6201dc03b0bd217e42ee8ad715aa2cb41828307173100ee56c812b00762b941e08ae10f2e1e7457181f105e60c6c0c981e709ee23ac0a0826703be132410080610b9d064e56e81930cd107c65718ad9025600ec57283c115c21e5c3ce8ad503e2074414d880b0fe215c428f85c5065219a214dc48f15b90a5e34482ba83e313dc475814112cd04ae0ef812b15aa00ec57285e10bba0f0457185c90ccd04ae01d8ae507822b843cb878b15b207c45b68ae300762b941e081770256114422c830703be119c22e826b00762b942fa817704be0a5426482970bc2177418d85c907d50a5e14b80690bea17e42fd85c913fe17f41c189ee852f2cb41828b9883e32b5c2f985ed0bd216cc3538383060a)) (q (ReplayFast.packedGroup 6 0x2a5c4f24a3b9c662722516cae912f20be458445a38b460742510c4451ce1269668e830a9337266c4d28b72943f2b8c570894f15b1195e56c8aa50cad286e36188ca93f71c3c57444018d5210024f9c22f103525863bd8961032a2b8a4e5ce6915ed100620081d493932bac49748cf8bca233a11fcadf111e08fa467cabf119d258657187fb12c1221e16e8a3a847b13941cd823c8f5b108c3d645b59c3e16d2315c5571409122e565848a8b6b221c2da45699cd215a2227cae70782113a074c0eb01d218aa383cae912f21c1a499c3431e320d3a1d1c3a315b923a63db88e8904b20942e248cf9142233a26cc96909b110ce3e5843287bb0f7477647ad95ee1eb4499441b883600f24d4c88b06a9264627284df15e525f623a8e7f1d0d116e56d85f308b5206e034881a847f290c56f40db95aa08fc06d81a1006a120a0dfc7b5037d25ee2708d4d162518ae3da862a92df2ba45698334928701ac30d81a0920f2b844b587688ecb2b844b58764919f25043e645bf81d2139a0d9c1b315c10cae54c832a883725bc2df441795ca105c5b4841a919b137c25d8a54808f1f1c4d44045808e0112089c0ab1592044c523489d943a28822e2c7f10b8921be4a68a1a8fcb2bfc483816b1b190c3e18788ce8def34140fd464f9a2a27ca2dacaf7126616be4668e328b1b05dc133825e8a632b7c44e858c87a31aec29841438b9e2b9a09acad507060f42092c1350286148a091c125024628aa0fdc1fb15f229444dc842a88132b842d984088b032b5c06980dd0bae193c1d241b392be06ca2a6c537038a2b22225c48b109228ca1eec03d058e3a6a1d4c34b00461f92185c75115f10bae57085a91669060647a86f70615059e0b38ae7139e272417b82ff15c20bac4bc8ae915ce060456d80b513f50bae56b85af089506060c08ae085c32b7415d8a1f15ba0aec2a686b083032544573897915d20b8418382b5139225f44bd83c70c3218ec2ac844915b22ea40c08a5685c30b8457382ff139e272458d8b8485c30bdc57382ff05d62b5c1798add12f22ba40b389cf13a225f44e4897b15b225442d587c50c321b6431d855916aa2b54379886f07520e64469896912b2237405282bb165a0f7437a895b15bd059e0b38ad712f2273c4e583c70b020b8456f816715ae273c4e58a3f1331160656d8ae903be2b84333896b13211026570896b13310b860b38ad712f227444e5833515c20784037416795ce25e457483c7081216d422c846b05e62b7418382ff060a0bdc1708adb139e27444e589c912f62edc56c85230b02059c5738979078e0c1c182868e82cf2b7c3fd8ad315c2266459c894302ce29141e582b492872b841798add15be1fec17f82f7152a0acc0a18a2d06522dac4a18312948b2ba45698b6b099d16d61708adb13a2272c4e4897b0b0205bc573458195b21c2c51542e195ce25e457489d1139625f44e4897b016a0c142c082e1044e0a44230870b15b10b862da817f030a0764170458195ce25e412d8ae888ab1fec49b84fc88232b844518580881329144bc8ae908122b9c1e383270822115445785ce948b27444e581e1148a2b6c5154a4592f2077c5744a3792be2e72519cd61159128ae56c87c508c128666b588d893eb2c0c0e8481d95962072078c0f115f229444dc8b5293e71ae468e8a511a0a2d4a345c68b15bd26f668284648d171fec544868b04651c462b987108f3713d4407857509c21e6a4c8c99915bd05ee35c817a9267393c529492f9c9e2c622c8ce4f0b21236e7268b188afb24cc2be4887926638e240ac8150af922166c189f49093360c5554843946e3562418ca371ab5002e51b800a813f027c6ac480f813e356a27ac09f001502ae05584f488cb02ac6ab41fb83f611922b7c1fb0add03c607884648497203c57040898112092a180c0130601205e54e8ae88e171c6438b8b748b17022c2c5434990620d221e6c3cd15d10c5e38583168477205c11d484194d22b7a41ac92f15b905ce0b98b048893052c22444cd899a2ba2411c89f11b51a9e3538adc8e0f2c74574434794e60d1a1c9ca85110907c606381f084fb09f41c9468185e62b9a1ecc09507b10e961d28ad68a2716ac28941c793061a020e0c1c70381185641286148d4329c456c404b9052012a28fc7070d41103e6c681fb0ade027c56b8c950bde264420789f315fe147c68280aa8f9b209c3e6467d915219f2388c5750e211e6e57f89f28e2320d44f946b981e215ba28fcd5b1aae0ae2270cad91ac211f446340658212019406e440f8016356c2ba43ad95ae32542f7817a8647223c57042e197522b6214fc6bb0f962caa14ec40f15b9068656a823f1456035a004cae103422b542ee85e11022002417c81d115c60bdc3ca8add05e62b9a004c6bb001100ee008829e80132b9c570881103422b542ee85e10bea0bdc1798add0012293c3c48a4d00760a740e8879515c50a76182830703ce072c14f8ad905ba2e9201dc1a115aa2b9c1798add001217742f08307007629343c48a4f14660af457085f515be221c4a681d114be0c1418381e7039619041798add15b226f434e88cb05c2059c16e86210926234c58b403b86360ad456f81e71741002657081a115aa178417b8ae315ce0bcc56e85dd057a2dbc56c871b00120a7438d81a115aa2b842f082f706462b7c2ee88a70076) (ReplayFast.packedGroup 6 0x2b645748a9b14ea0bdc183816f0d022b7436783c5054a029438283c709ba2aec55a80ef04ee11ac50787b503461a0456e8ae115ca11ec0d28ae905ee05bc18386cf078607642e284148347068c04a80c50d1210043c386830c7a0be20d1cadd05760b644db85450c26186c4a485010d86070c0d18738837b12c43da8ae115d22b7456c8a9b14ea0bdc2e2870508620254062868908021e1c3c486e30d0618f40de443195c22ba456e8ad905ee17143ba86070cfa1c320f5c6850d42133a0dec67d03a103be5728ae1034a11ec04e8ad915d22a6c56f838305ee3b9c183816f1cd23c6455a8abb1e861a0456e8efb01d21c1420880ef026a01a401a80d9022212c43e2868905761ac40de873481df2b6423e8d6118fe15bc27a8577002e39f41c18add08c638542f78e2b1d4e1b3c50783c507863414152830103f61f64085811101de203c57e8c9509c211942bd87e90b061cc41a88e8b159a07ac3a086fb01d506963408add15ca05bc17b881f15b22b842cf86390d022b742cf87fb15122b9426b846708ba11ec0b782f7103e0c1c11e809d01d22b64570841112c2270455d8ab5149a292c4a982fd0cf213c45b887c502820aec4b68945094e1a8c39a80a50cee00d40d88871034a238c4098991086227c24e0c68115ba2b941e0859f09ae119c22e847b02de0bdc40f823d013a26ec1e582771652173c2fe805d01b518e631c87490c1e144a4b0cae501d2240c596459f95ca1a0456e816f05ee207c5708adf06360e0c2cf8a4b0b8a25841e5881b0b9e08bc0ec884f0db1258657280e915be2cb4481c383063602741e585cf0602039c4c2459f95be2b94182830712dd15a6745859f11ce39a477d8e710ad22d9c743884b120a00ac58048eb9dce2b3216bc6a1099d03a607482d705fe2b645708b91007a20fa16bcae515b203a4599892b124e246c475836715c22e440b7881f15121fec16b8acf0c720f2c31685ce91d72b645708b9115ca0f041828307157e1a3c56f40e98d022b7201ec0e90079238e56c87051435225e70f88811ce1219e309860f0745211e54d88a1164920065c68ac88ff3168c0f547f795ae17cc48146498aa219244e347e995b2358423e8a188d9f11ac22c42758a7e139a0dec6cf0a01046e184811b109506960de827503491f963d885208e63385456e8e2b08c6211a386c3d10db11c1e3e385d71386125c403466b9c3e220208fcf091e161d7421d811e8c73270c4034371956e0dc2140c46705010fce5718a890c7218041f945af8ff20c4a058c8db0b5e24ba00bc01f003a005c56a809d016118de655866b1951114e715842308a518ae3e3844c837f35ac23281bf159516fe1178ace8b4f1ec44e045a59af21d9c6bb430f8042007c18745a3812a02ec2b54587818a031c2b54563802e006418743a795be0acc1d3445595d225e4584445395ee17442da444f8b92298a20ac6df0ab22c7a208c03d15c22ba4340841115b904ae574870f161604aa208cad915361c3c37186df0ab2154c1b283d10e42200417c85710b9218dc58f440795d22a6438343d3871e38521d6c45515b903e607c8452807b00f43208ae6872717245b84371927e0e4a1adc5a50b0e1c321a7c7590b4d0d0e4828f45153d00f601e8add05e62b9a10acd0508c9011e0238ad6837f2e6c08f41af926e23aa0cbcaa50b62104201ecae1007905ae46085a2807b00f44a78ad881d71ec43de87550a4103363bd837e81930c9c2e7403d95b22b8420387fb0d02135c3bd82f7037e065c54480c902ce3bec20384750ff61a0426b877b05ee06fc5b684631dce385471581971cce3c6463f856f15aa033419185c51496260c17e862b0fa22b5c64a83ad0bde05ac1858d8d081e203c2c184e106a21f945098af70b3600f44af8370807b3a9c47385b9082a231470f8e3315d639c47468e9f120a22247808f11084e0d6c1288343069e3c3477f8eed007a3a6c73e8e86819b059c07584070ff61a0426b877b05ee06fc6828ad504ee065c7338b6d08c638ac63f856f09ea11f46b0857715ce1a0470a81fb101e13842bd858306a239f47a28ee705ee135c3bd84070ff62a2478c8ad5035e2b5c64a809d0bde05ac3f284651b1a284c4628af71c3e38cc5758e711d0e08547538937111615941b387e881930f4c33c868305660e9c4fa80cf0192033425144159a0a11921b8c865112d06fe07c85be835f1dec54487fb099e1c141e087c716ee1a840d782b3056e0ca40df837103321412203c41515bd065e0cb8406835f1f1c2d985db0d1a07543fb8805035e133a20ac197080f1054573419795ce0f0426b846708ba05bc56a838309be13942ad8ad7013a17f406c805f0b9e052c09681970332158a1d3c58f1122140a0dfc30711c503ae38287c50dbe1cc446540e9943e03ac07485e10bba2b9c5998add02de0dfc4b08ae081d32b8407586e3143e113c56e894d01d22b9c56c8705154a05bc32b868906fe0bdc3bd840681d72b8456f8a1f0dc60c6c56c8705154a195c34480eb0bea2b9c1798add037e0d5c31041bf95c605bc17b881f0ee903ae3718ad90e0a2a94344865715be0c6c50f8ae7089e11ec1e0816f15ba126c404877b05ee18841828811057614b44338b7712be2dcc56b87d915c61fdc3ba82e10fe207541ab80eb016606fc1d3444f95ce05bc2274a3f95d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7441482d9057609d201ec2ff15c22b6405f805f019600f40748ae115b202fc02f80cb007a2b5c4b587c70b662a243828ae508f60f040b78b2105e62b7436782f70e0e104425280eb01de2b6456b87c70e0a2b8434286a1099d03be16c80ef0ca20d3c4768aa31522081c43a881310e206d417a840511d1032e5748a9b127900f602f8ad915c2032c01e812b129e05bc408809d02ce0bcc17b881f143a21a41cc8b3912be2cb41f982fd11ee165c4498357108104ae1798adc819738ac570805f08ea2a2456c847d1ac22b9477d80cb1cce05bc1838b2105e62b7470a868b08c60bdc40f8c7f082215bc27a85771a0a07ec40784e10af6160c1a8812b1d4e054c0ac887d10fe00e40b187ab0b2e2e4c7a28e7d060a1a446c68aff0e623a2c78c88ea82c72b941798add15c22b64382805f15122c84065868b02de207c20881530f6e056443c87b105761a140b184ce814f081c053416395b21a843e488b282b309ec0b78ae505e62b7417b809d0d4613f401a8395093a03541bf810d15ca0bdc183847b047a0f0404e845d08ce086c4c883b910da0d5c0a582b482a7017c57280cb05e605bc56e82f7103e2b84345809d15b2054c02f8ae516420bcc0b78add103e2b645708307013a2a2438286850eae1d8403583cb056a0f2c1e08ad9028619042678493056e058c4df415382b2144c33283cb04ee054c06d415980be032c5708ae505e62b740b782f7103e2c8415d84fd072a1a8c01a868b079618b40a1415380ba173a095cadd15122b643828ae1111624dc1b881af0aca0eb40a4887b08061a143dd81631175032e17b805f15ca2b8456c80bf16420bcc0b78add103e032c59686391205032e56e809d126e025c56785e50269017e17f8ae115b2017c05f8407007a2b7c18d8383014a0bcc1b58adc80bf02fc56c8ae101962b5c09580cb15c22b5c5728adf070602fc1e0816f05e62b7417b881f02f6175c2f6819308220c1c18281530efa25bc56b8ad90e0a2a6c318805e82a72b5c4b58ad90f8e16cc2528305060e0e0c38284d302a611340f381590b9e232c1a783010eae196c16c417b86362b8456b896b15b21f1c05f87050d36011c53784110c8e183c15886b10c6219a2095c12b0aae17b434d41538b8a25ba065cae115b202fc56f80cb05e62b742318e151cfa3a9c2f78e2b1cd21c140a981a502f62b7c1c1815305e62b7417b8ae5063605bc40f81a315ca2b7c0658903165905ee5748f4302562a6c78c85e10bda1a2463f8c95032615bc0bd830b1b1a103c773880f042a160c27087e9118a0d443988e1f110215a20d2c7c515b1068e56f86030c0e27cc2754153817e2b6417b830705e60c1456e816f013a2b840d18ae515be0c1c1828153017e2b640658b2d0d222a3c48141a395d22c2c2e2889505221fba0a9c7c515b1032e1828ad915c202fc56f830715ca1c1406585fb0bf2211c4b740cb95b22b845c8830502a6032c05f830705e62b74382842d03462a6c3448ae112be12c436d8b9c83472b944b78ade81971f1456c40bf95c22b640658ad7017e25ac55287050bb6181431040e98a5e2b5a065c2ff15b22b844a78ae1017e032c56c87050ee600f417980e90f8a2b62074cad90e0a2a94344865715ba045c28c87fb05ee03a439a896912b228544e988e31422252c08140cb95b22b84065894e822f2b645528657052d032e56f8383017e2b643828ae101962ba422a88ab014a03a43e28ad881d32b6455286570d121882065c0e915be0e0c17f8ae115b202fc552870505e60c6c596803d15ba0bdc0528399060e0c1416089d310fa21dc20185270b5625bc30f40bf85fe2b643828ae101962b5c05f82f715ca032c3408ad915ae1f1c57085b312d61c1408b85d712ee19b43078613074618c43ab8ae905560f0418d8210822f032c3408add15b22b5c3e38ae10b6625ac38284110d3612b42f485ed022e2a6c53a8abb156a18c42e285c90d1a083c292844d05b21cd43ad86830446283c0d884ee822f2b94183830512dd02fe56f8a87017e175c2f6841105e62b7408b85c9162227d208bcae505ee2ba41e08adf15ba1fec5448ad915ae1f1c3828ae102de207c08b868505ad045e56b896b15b216cc3e38adf095a03ac56e870501de23b416c82fd11260842075c11701d503be56e8ad915ae16cc4b5868d041e0b64075c0fb0d4502fe56f8a8915ae1f1c57085b312d61a6c02383a50822182c3078613138628e415985ae80bf2b5c56c869b0bd217d44b585b3095a1f1c382868d041e0b6443880fb0cb6202c05f80d903ce017c2e740cb95ca2b643828ae10d022b740d28ae9153603ac4f2898113060bdc065899d0db1032e20883c715c22b743fd8a7515b22a6c04e847b0e0a05bc36780ef078e11ec56e8ae115b229d40b786cf0ff61c143e281eb12020e0c1e3847b15ba05bc367898115c2223c3fd8a9b013a0aec35184fd006a22d417185b10c76172429f80cb0d0e02945be833281df03bc34284cf0f8a19c2077cae1111e2b7417e898313021fec53a82bb0d461cd401a80ef15ba2b64570853f0f8a0744370872081df0acc13b850481d72b840d2868101de06f407787b515ca11ec0d28ad915d229d417b816f156a2aec3408add0d9e2e8c0d186850ec2147430586170c36061c50384fb01d60bd20d1cae115be0e0c572847b034a) (q (ReplayFast.packedGroup 6 0x164c6b08d6b1d4e3b9c1a184050876399c320866688632ba43988e671376199a212ca1d075f065431d83ae880b35345c68ac9164e1cfc3f0884a875f253c3e281670e160eba197c2f315cd071e01b8ad5080a2b9c56c87c5084a2b740258ae1111e267418a84a715c629cc41285c90c761b6442681e7038e1a6455d8229065e0b6c16e83050c822e1c2e7432f95ba10c4539888f129a1e3c37d832e894f2b542028ad9084a2b745708037133a012c2088ae2889f28cc4424431956a2e52212c2f315cd1046539844e865f29cc56e804b129a1fec3568531048627d450781c7065e15143c7402b80562bf2202cae715b210442028ad488232b6c0bb826712ae07740ed85ce880b0c5457041ab856606aa1eec7d105ee07e20fecae115aa07f418a8ad883fb2b6c05a81fd03ba076c2e7403795ce00dc5748adf063613245718ae915c22b644a7864107d500de01b8ae6858f175c3e582c6806f0bcc01b437b91b21f841bd40378ada00dc56a8add119e2b821bdc8d9110a1cfc5238ac8806f2b8c01b8ae10633253c56c42c78b52191c32242758e361f7c4538b0b107104566a68b8d0fa22b245a785368227238413a40379d4e15b45718e691a9a31f437b8d550ade027c5898d1515aa2b8473e81131b1a1c4457f84a706a22b646b087c50e360bcc78c8add0e62012c41283a50b3a341421583fb02a639c474383b90632241414c837b1a0a2b8c2b68ae115b21f1456a8add009620942ce84631c2a358473e8e691a9a0f740b18037022a259414e82c7144d00de7158d1518fa2b5431b874702c6325401b43dd95c615b45708ad90f8a2b5456e804b104a167438d8e7d1cd20ecc2a4853b053a04542ad85d716220be44b5863f15b239f457083b303aa1524402853b120e045414e437b9dde101421289510c76142a18ccd4d06b22eb447042759dce3bb4202857307ba1042089cae115be2b54090811303be0c6c1e08b4d15b2139426f831502ee06c413a411395c22b54089831515b109d613183ef04770f7c23b84588227044c0ee81db0b9d044e2b68ae102422b8c56f8ad50b1a29fc1138add00962094089831d0632167a089cae30ada2b84090858d044e2b5453f8add009620942ce88fb15b22a6c08982f90d322e5c09d88dd11be0aec17b833082272b8c2b68ae1024216341138ad514fe2b7402588250b3a2b7c0c988fb1dce34146a6829515b205dc13181b11e321f7c3cf8abb156a0bdc570850b1df6345463e842b1cd215bc04f86f716260d3c70a857b1c562b74231858306a235546b08d6b15b22a6c73e8ea715be2b540898a1716f208ec4ac894706ae11c41bd81f911b20c241d984308477345463e842b0ade027c37b8b13069e38542bd8e2b15ba118c2c183511aaa35846b58ae115b22a6c7538ad502a20b6431b87470c9207e45648c9504ea221411d83970e62054c1848e710ad1044e734856f013e0d3c70a857b1c562b74231858306a2358456c8e7d15c23a9c56f857512d62e9c4a38c9507b20dec1d983090b261054360873111b2221439f81128b3f05dc18385cf0786079c0c089c503a1167656c8577838e1a4c39081d08aeb1b3457043dd9e220efc1ee456d8ada2b9a2b9c4010b7a0efc77d456d95aa2b642b6831515c115b656d826702ee255c0ed81dd0b9d15a6570850b1df63c64225450b943a25e41d744259df6142a04cc0c5012a2b645708a9b05f216ac0a88ba701310af621280aa83fb2b6c13381fc837b2b9415e8ae5143a06f20d4c1a90d89159654d8a1d10221a7c15e89e28abf204450e82f707b1112e73e83a51d0e0ee420a43fb9ac235ac56c89f707f6112a29fcae9153614fa2a6cae91536279229fc88f0995149e0878ad681df25ac077451d85ae0942289c7310d81138e44584e28a1716f45a144e3954a138a111c22303a913e61f6893889eb142c461443b9c56054c73e81a50d82241414c8e710875138e408895f09c513be46d80b108c6239221dcee71cfa2b8477d8e870772241441985bd07ba13ba040c08109f10f7677d8ae51e223c4c7848f0b0eba3bfc21d83dc86b339a456f88e1166e3a4c74a802b0a760d642a6829c837317640dc81d289e320443b244279e32109a277c2c1084d0d0e2c986c111ce0d0a213c42704a113ae0f986a288230c2c2084427884e0aaa269c2d704a10fce77683f2894f38ac2c185d1102900f601e8ae289230b440ea446590161da2219cadd1c2a225a09bc13705b110c639885930d82105647389050b7220cc1858f110823094421382d6881f157c7874341868216ea202c3411e05100644485ba87e7222478143b99d1a3a821d2ce8b0b390d7e27a85768017002c2bb434f89ea15d2199c00b0ae90cae2b9857486173d0c2e043019e8615b216bcf4306bd0b067a285c085633d142b642ab9e8a0d7a14bc06b097909d619d891b06f101ce0398ae68303003c577408f91e20602044c08f0111085638285a683f326dc56e41f188662b5a0f5c81b15bd070e4378ade837b0cac57241b589222b6a0d8c46703f105ce0f18172835f208c57040c1818207c20d2c7ad08a5068e0fd846482f70a9405241638f8e175c324403d807a2b9a0acc3510b35032e40580ca82a72b7470a866a8257012c37f40ef8e5e1ad2074c5c9109d032e4b58870817f341407881fb192a31fc19c85a080bf) (ReplayFast.packedGroup 6 0x265a180cf1106010ac678882b088433c444cb441f9dde3bfa160cf1905810c2e78c830a882b3c6429943a58cc60e92208c59107490d461a883a487f7198c2c943e58cc6166a15cc5910b35068e0d182b887bb2b2c15c4337888a24ba188caeb1ce50bee1888ad48133026457042c780562b7412689b10ef6174a11dc23b15cd066e16383fa803b066c01540198032007217cc41115d100de01b8ae4832f065c5704215842a2b6a11ec48504790b1e37b89bc857b299c5468a6484eb255437c41cf900201820e4cd271a5207240e7425b94fe00aa0fccae90e1221aa0facae914f21c2429f41e5955e11020d4c3c50296076c5c040c19c3e28ea01bcaa506b900ae57380370c8200aa01bcae901822b8456e8ad515b200dc1228ae281832b6c0608ae702ee2e3c183886082272a6c4088a1d12f21a7c2af883681832b54570831515b100de5708ae3018200dc56c8b91005607940f18142806f00ac01b864115cd00de12d80c115c600ac0f08add15aa2ba40908ad9153620943e2827500962aec01b8efb12f21a7c50e89510fb61e0c0fa83b105ee266a01bcad501822b8c56c8add058e012c0588e6900560784574825b1a0a363401b8d6103520af463e856f1a9a027c0fd8b1315fe1cc470a8e2b1426105419684630b060d4478c8ea7022506a63e28a9b0bae16cc52c855b12d607e411c85db07ca0be437081a8858f0bfc573425b8056076c57381dd0b9d058e57483dd09a9030656c8ad5018200ac56d81dd03b60bea060c0c1062a1e0457340618f562bf42d187e1145100ae5738ad504b600ac0308ae915ba233c570402b80562b8a0a9c9e9155d04865368a110ffd00ae56a806104b62b8456c8ae915ba091456e806104b62b8456c8ad5066e0bfc2318e2b1c2a31f42b78d0503f6203c1a78d4d162615ec2c180370242363457f8a130cc62ba413a8ab515763b9c78c8a9b0e363a9c0b182f71ac20af40158efb12f2108434f8a1d102216ac3c183d90c0102c6574899d082100ae0a984ef15d200ac2aa80b082c71f142eb85b3058e156c4b5816314b2193417b876305b21a4c3c5433795b22b5418a8ae085170cdc51640b182a613bc70a8e1f1cfa2b845748add016200ac7848f0b0eba39a450587fb111e0a2c41a81d482430484148858c82db2ba454b897914e6223c1a941139cd23b9c015c16d11ce39f45708e151c3e054c73881fd1d0e00ac482801901622294089402b83fa241473e8e8702da239c57080b10056044a1eecbb909950f5656f8a7308fd0ed656c88a70b120be21a1c1a31ad508ce56f87e70465096e5708ad515b62b645738177062a099c4ab422591c22d5c11241bd8b460eca030cae1068601840de8ad515ba096c57143818e1e2b643e2877084b72b64122c82500960f4417c88630db106f61a1806115b21c2412d8ae5037a14e43b841bd86862b6412d8ae51532091456e80610e122b8419c82bb15ca2b6434f88110a721c8417b889d03790ce656c85ab0eb220aa12dcae70686018456c870915ba2b5457183810a720c6c12d867311da2d3212dcae704b62b5456e806106862b8c56c8539048a0ce4570425b84b62b5a1c9c4b909be295219cc55b15b21c2454d833912d6209434481f90ae20ff432482d887032b7c2cc841e86872b845718add15aa01841a1894f15b10d0e19a868a86330efc571426d95e60f7c1c0826d097d091617f8ae6844b14f45ac41fd93260ee20b6ce7d074902ce3158ad680c30c6457381fd16da00dc0b783cb028607641e08307056a135c2338ae315ba11ec3678ee7060a0bdc2318e2b1e32385463e856f1a9a105404f8ad515b235840b68ad915ce0f0456e86cf09920cd45a680610e3623b427284df15c2080c4128225066a233c0ec8ae701660fbc11d8245094d089656b84970b6625ac0b185db0d6225dc306877482db2b7c73387fb129a15043a48b6b16e60894682887b10f2231c0fd857b1aaa160c6b5835111b21cc41c98ae11cfa11d4248880707ba05b40b38efb06863a9c2f2889b012e21cc4458abd076a0f5437382f50c121ef4290816516bd124656f88f709210e4e56e8adf0ff60c8c1c945318ece1d2a285cad90e3619821aecae513d60d7220fcadf0646070a18ccae315c20c62057c0af083d07f657381fc8923165418941ab83562b7a232cae112d6229c232409995b22a6c17c8099092113c639d8ad8894f2b643e2804b0875125e2eb87c7092d112e4428512837313c4570401d803a00840dc443b95b207443eb8699119510c60fc8ad8884f158c3fc42bd9a9a32540788d551ad62b5c63e82bd13ee212400289d7162a02aa15ec0f11aaa31f456a8d6b13ee21242d282bc884b0bfc5734415813e0d3a1bdc1df066902c605883a5082a112c39586c0865f078403741f98e3e2c420e3cd4d0dee355468a8d0508560fea060cad515c2030418a8ad8818300dc0e38ae904b62b9a01bcd1518fa2b5401b8ae3065e3414215856f1a9a027c37b8b13069e38542bd8e2b15ba118c2c181c715d23554570847515b226744a78ae7078239f46b08d6b06f6284c3318593084a3bec78c84310d8210ec4af888b1dce09c406088ed06e60842060c0c115ba253441381f9115a358473e8ae91a9a1acc32087290eba0cd456485b91cce2c9c16081530b5a109a21dcae9078210c478c8efb1cfa))) (q (ReplayFast.packedGroup 6 0x66456f8ae3151201bc5728a7f15ba1fec1e081770152032c1c4833b06fa03b415d84fd043a1b3c183836308e6087c3e782631321032e0748ae514fe2b742318e2b1c2a2b8c0cc868b18fe0ccc29986f715be2a2403787450af6160c0968d610bde11d47738e67037e3bec56c847d03ea2b9c096819915be2a240378ae514fe2b7434583c115b206fc382817703e60c141838259043e03ac15d80cb065203520fac1f515c629fc56e8ae707821c144dd80ea83eb0aec51b80ef0e6a3a9c2d685531cfa23643e8851281db2b7c2cb88f7062503ae19c82fd06520ada074c19915be2b8c53f8add15b206fc3828a9b06460f4419c82bb01d604b40cc8adf06462b8c5728a7f15ba1fec57383c102ee0cec074823f05ee0ef2075c0eb05ee035439a40eb95be2a242a98559074e17244fa40d583322b7c544806f15ca29fc56e868b0ff62b9c09683c1037e2b640bb80a904d60a6c5118a1703e61a8c28880351296251406a850504861b0c08883bb0fc9032e56e82bb02ee09ac0548379128e0bdc1828307050e2dfc0f980ed0dca1a8a037c19915be2b94573812d078206fc53f8add15b205dc054826b05362b5c33f84790ab625ac2d982f7060a0c1c10f806f06521ddc14382d903e603aa037c705056e01bc0658699133d06660cc81bf09622b820cccae115ca2b9c571812d06360f043348383025a0c6c573894715ca29fc56e80a915b205dc13581bf0326066417b828107821c141e88a9b048a209419c828708a22de424d8305060e11745bf821f052a0a141c9826d0bfa0fbc24e87fd006a01ac45f8658833319fc570412d825a06fc2588ae0825b2b840968ad9037e29fc56e826b15c62b7c0fa87a10a3e1e7c574888f14f202a41e887fb05f215c42ac86750ba2128a096cae11cfa2b9c56c8a7f15ba06fc1b28ea70e0a2ba454d8339057635840c9867f0bde3bec23e8ae31dce09141e8882518fe1bdc299874505ee0eb45738307060a0bdc5728a7f15ba2ba4571882514ea06fc56c83d1048a2a6c0c9838304d62de409683c7078a15d43c882a0825b1144573830514fe2b7456c817715d206fc571824501520e0c24d87a904d62b9c0bb80a9060e0c1417b8ae315b206fc3828ae915360ce40c9867f15ca29fc56e8245002e27b453a829b06ca11b445582a5086e07e4097879f03a600140ea854b0b9216c439084bd040e0cfc0cc812c88db2b9c0bb8b990cf50eb639a83ad0ab239a428f81d0875b2b742318e2b1c2a002c2bd8583057603bc39a85ad0aa623641d9873114ee12121b2cb9115c506fe57380a9090226840df425995be2a2456e82f7075a21f42ce8ae0837f06fc6828a7f1b1e096456c8ae7015212040f08efb02ee09ac14d8364877b07cc23643659dce2b8c5748adf14f2399c56e84631c56385468a847d1ac2002c196858315ce2b8473e890106ca153444784750d1629dc1e3898318fe1bdc299842b09c22bfc39885611d4e14741de875f0e8e20722b0cadd0b4e166a0dfc1bf15ce05dc182830710c112161d98594837f02a412c8ae115b22ba41c18d0514fe2b742318e2b1b1e385468a847d1ac2002c19685831df609ac56b8c93062a11e42ad84650c9e11fc5a98c7f0ac2192c2d084e1037e3a9c57f89f715c62bf42428ee68ba300d415985048b8b1d7c28ecadd08c629dc39886c10a39164e4328658872b2b7c53c888f0eee25ac2e240e995ba0e5456f87fb14f22cc40a4858f01d106ce45081b281d320a40748570837b1b040de84968447194c111448594261d7c73e8ae11392125c24285928a7b01ac30b82fa834f20140d343b99cce2b7c29e83b9120a0e444b9856c8b8b16cc54d86ca877b0ef42cac7d10b29158e59385628b83257c52d45bb8f06154c300459d8b3a2b7a21ecad7192a17bc21e45af8556149e2108445077e3bec3a640ff8aba156c29380fe8a232b74081851081972b643e9855b041e032a12ec22704b916b664a83439a0a0d0a0dfc1bf0e522a9a2d4cae90992077c1f545a783e628da2d1c1e10f32120210ecae70d9e013c10e45a195b22b5c35784310bd5167e06380c301761f4c248459d926e26a22cdcadd15be0e2c50489370ff62082289ca770a25166654489370ff62832289c5130335158e40a85628b2b1b042c9c90509a7239c269425995ce05fc01e80a904b217c40ed85ce8b232cec4be83b88b1308d426741bf992603c40df8ad686b32b742318e6915820d620fccae9153607e22bacae90e2a22a426e456394ee16d42b1456f95b6099c0bb895689a720cc20084d28a37146c29b451d920a2ae42b7431986a23a1c36088e711c20a3c18c4233809608ca18cc3f30631134e21083010a390c6626983188adf3a1c47082990ad9134e1a084d28adb2bc42de830b04a20b5c2228ee70e99134e185842109a515a6773840e8ac71b040cd4555920a15164198420866714cc199454190860cca29cc831066514ce37b883088ff11fc4184521891628cc424451b861e158c4eb44978d8207f423a849689df257c28d44a79c562b1c25344118572278420844cb93ee2b0a25fc6fd12261be225cc2b30df6023a253c9c90ba20cda24bce691571124635481d50d261d4a0cdc905053216e4160819b04a1121673e8410833720cc21082aa830335340cd4171802a05c40c0447f8c9e1ae44d244459e26) (q (ReplayFast.packedGroup 6 0xbcc573411f95ce0bcc01541178ad60ecc112400b80de2b6c01e824b00da2b84005811315b20c5463f8d8d1a2a324c23f84e115fe118c71586b90c9e1e6c2c1847d1ac22b5c1ff8efb15ca39f47538ae31dce045c0378adb04962b84005811315ae0ffc5728305060e25ba08bcadf1cce0bcc23a87311c2a29dc36088e7120a05ac41989f70b7a0d0c160811f037d044e56b855b15b21a6c2f6896b0f9609d4218844c80172b8c773811715c201bc56d803d15b211d4089847d0bde39f412584631c5601b47538d151b1a358400581a315c22b644a78113060a0c1c4b741a39cce1a2c1798c7f1c2a1bdc299832d09c2160c57f8a770e62239c360816b120a27dc2d68b071df620cc2de82c104a20aac2108b8d154e3414215411782262b6456f8305060e2b84571896f129d044e08b824b15c209d456c806f15b600f457183d102263bec5d480090a3d044e0378adb007a092c56c8ae115c6091463f8d15022e3414215806d1d4e3b9c73e847508c638ac13a80bf0a7236341798e15065a160c0898e6714ee239c1e88323106217bc0d1842b1cfa38ac29c8e15065a160c53b88e710622b8439480cb0eba0f7464a85b915fe232439881e48347068c57f87310d8224144198573041e1d344708e87037a09aa107cd6100de2b6c01e824b15c2091463f8d1507a211d43e2870508fa39f46c6844503ea3c342078b8d0a9214ec14e8537087a13c4237899f0e5a2dea0f2c75f0d822ae448281e4841720cc10e41bd872a11bc4cf8a050c7615c42a541a387ba068c3a383951929044e12584631c5601bc56d803d1a2a2b840368275017e14e46c6811705e63854196858315b22b8c1228c7f07a23b9c480847510621f14382847d0bde39f47538b2d0226005c17b852d1a0a3bec523884b1ac212c4270842b050e2bfc5538a1313ee0fec3af88e7139206f42dc8905106610840fa8f0d0e9a2384743831101be325411c84f1133e1b4c3968b62822f01b456f8b2d0a5a0c1c18282f705e639a40378adb007a3454570824b04ea02fc4188ad915361f14382847d1b1a2b8c773894f048a0f0463f80171a0a10ac6b084b10d12138415d828710962bfc19884510e62204c40286211df601b47538e690496118c715806f0a72363470a832d0b0639f41a888e70b722b7c57086f903aa2a9c00189f70ebe045c0de8e87120a20cc21081f51e1a1d3447080e104ee01a42648ad302720f5c10541e590661084743853503e902fe56d870f017d05ae7738ae31c56114c36089050ebe2ae474388e107e615cc16085af04a101b60368ae081bf31fc22080de822f38ac55c83d30ebd037e1368a7a80db2db40378adb15b21f14382824b104e257c573806d022e2044198406d80da2b8c56c806f15b617cc33f809d04960dc406f828d03ca0e0c1c540df80de2b6c125837115b217cc33f809d12be156c3e285b3095e209c258870508b6141c13f81b5088e2af448d87e30cba1ec401a86a705ea2a44107406d849601bc56d84b115b21f143828ad7013a037c10a89371116147c04b828d156e2af413f81b50f6205ac50b824306ce01b4571421581be2b5c57283c115be0e0c04e824b00de2b6c571837103ca01bc56d8adf15b22bec55f8307060a1a3a0f2c95f0496209c0378adb09622b643e287050d7a1aec14688c106b6177c2d88a3705760a5c5118a170da60cc406c88e31456235408884fe82d7257c41384b115b21c1451b8095018a0ce418b8a9105ea1cd41988559101605aa06fcad7013a01bc56d84b115b21f14382824b171617e4494891d051a09fc10a81b50f6e0a045118a1701be0d9c121806d15c5037e0378adb049617e4146806f15b6092c57183711dce363401e8d15192a11fc2708aff15b211f456b85ef1ac2179463f834313ee39a42298adf002e24a42fd85f91716118c7158d050432193c3cd8583013a2b941e08efb0f8a1c1413f821513da2bf41408a23142e1d0418382f302b238543af81e503fa037c4768b25047d037e0378adb0bf22e2c12580df096501b612588270ff6166448a82bb13f201b2146c95f104e2b643e287050c76202c198840311961b4c36882e6847f39f411f42818bf617e45c5895f104e12c456c8705146e1f5419c85ab0eb22a444ed82f50519037e56d870f0c4e1bbc450842d0bf6257c4138ae3104a29d42e48b25117a0af4549868305ea268c19882351026037a13ac82515c509c656389c9061a0cda136c38f1c2909ae56c847d1ac201bc56d803d1a2a363464a85ad13ee1d7c68281e484b3345437b896704ea31fa112c5b50ebe1b0455c89051d0e2384112423f84e23a1c2dc828f047d07966b08ad915722884187858703c9089614c8af106820892125cadd05e62b9a11fc833044b0b040df41f995e207e20fac41503e9087e1128ae0843b23840fcc4210e9a105478681f5926609420dfc421055609420ccc4ef0c320d22096cadf0566075428180050552250a076cad70be6092a075c93701d3228443287cc81ab0b840e840cb95361c242d9859e80df2b9c17f8ae115ce05dc56c80cb0eae01bc34f8aa50dae1c1421440cb95b22b8c065894f15c1032e5718ad900de2b9c0bb80a904d60a6c53f816715ba2b845718a1d0d3e2a9440887830e2627a42d581d505ee0f62037c1bf00de12c4570406f95c20bdc0748ae7025a) (ReplayFast.packedGroup 6 0x1a6c2ab81d1097a22dc05bc37f028611ac428862e808f2b84003825b016e107456c8ad7000225ac02340b784b6001c56b854f016e1fac2bc879d15c225ac1098ad8816f2db412d823702ee02dc0038ad70a9e025403f81df01fe04043808119020e03cc0cf81f115ba17540c9812715be1de457283c105ee03aa07fc25b046e05dc05b800715ae153c04a80bb00fe02a437882ad0dd6081c5728a7f02e60f0456e85cf03e60bdc15d8327130a0b743d180fb03261a8c56f40eb89d60fd205bc00715ae25ac570407f84b602a4003807f15ad02d656c800715ae0ad429781a915c9029e49d8ae08113001c570831515b101fe11387cb059501f62988ad8800f047c5738ad915c6001c4a78ae0800f001c03e81df119a05dc05a82630782163414a867707be08ec260838904dd01f61e081df016a163414a817704c60bcc56e8ae3000e09a417b836706de2b84416807d06ce01bc11b81df016a16341798add15c6001c55f88cf07b609d405b80e5130a173c0f38bb101d62b7a03ec4ab13fe0dec1f684c115be188c5048b21126e14f447c84fb10fe0a0202fc10d168e264452a4027929a0682011c8f315b214c432182b2800f0c941938007030a2b9a003c80300de077c2bc80b50b6e0a4412b819105da0d8c17b8327001e0f240988ad9044e2b8418d8adf06522b8c57382f315ba1fec003882514e6127c24c871b120202240f68b7903e6008c2288add04d2216c5b986a309fa0bec01a8a030b96234c15480a705b5008e0118add104a079c05d805f03a227140b94023823a280c41e400786362b7c57180b5065215e412b8191064e003c1e482f706c62b9c1798add0ff60da42db8ad9052a0a141138ae1064a077c1348a8100461e4c3bf879f02e604cc10388cb000e2b743fd8ad908a207cc511845907be043c0138035159e1a8c4a583b0804f2b743fd85cb0f8213f440c83b0800f057c08b846b14221b3c4e685d3076211dc003824d0e6a03fc164894d004e01fc03e411782be2b743fd826903362dcc3518035022e12741ef41178fd60672011c31b15be02d412b8191064e003c1e482f715ce0bcc56e85b70522089c57080230aa621f439a81f302e61a8c10381010451008e1938257001e06441e4806f03be2a0418d8adf15c602d4194857905ee0d8c57382f315ba1fec2318e151c5616dc14882ed1df60dcc753813103ce35342a088431ac22b6414a8285044e2b8423a8e7d1cce09a42f7802308a2285c0f98a2308b2047408b8adf15c2202c56e87fb06c2216c3518b73006a12741ef4117822e288c50b86930452061c0b286f507be04f4267411785ea1b6463f86f7162615ec2c18a7705fa1bdc3528d1510862c4c73e8ae107da29f4541842f0d661d3c1718959192a22642d584710dfa1ecc22787d1164e045a17ec50306ea14f409686a30b56216c42b850e83db2b7c3fd81df0262079c2db8291044e2b8413482fd13ba0a1c1848ba707b1070655d8a2302bd022638d806f0f3a18ec2d88089175d066e43d887903820ec44ad894b09d1057e55184d8827b07b44ad411d9446285c47882b30d2608a40c381650dea256c267402395be2b743fd84631c2a003c1e48e2b00de077c09881e71a9a16dc14885411086358456c8295050a089c57084751cfa399c13485ef05fa0c2440585c302be0acc1b0896b192a193c58986a50af6160c53b8ee7027a10bc1f684c10a0606ac5018375128631fc011811d0f66112c0cd413d95be2b8415982e30fba2a544c7812d0279057e6a68d150a82210c2d2872902be1d744638d05192a15ec5a9864f1dce122c564844f0ac50c2656c8ae103a21f5c2d8874305e90bf62ac844914ad0bd656f8ae1056616c4171842f07da0dd432f812c85db0bdc0f38ad915c20c6c56f832912a22ea44f38ae28323064456c4257864e173c573419195c2253c571418395d20b84576414795d21efc266411d95fa047418440418306076c2f88ae903222ba402081830e06095c1768011001e051c57283c303b6081c5c042ed84722b820c8c71b15b105b65748a730fce2442020cadf15d208ac574804115be051c5728ad702da060c008800f07862b64170871b03b6026c134825f044e04c4539843909ba058c55a87a10f3e2b6438d82e101362b7c53981db03ce09a45708901115e081c3908529045215c42e4819102ea152c047812d07a905b6007801504e5010656e81830081051e56f816d15c101062348b22807f00fc01e814700822b9417681fe807b00f408f424784ee04e40ff824708510bb65ad8b6485cf1254250804285c32a6c57042bd95362b82150c54715b50a5e7848f0b171a282c4b3873312110a3e04f8b13118e2cf44b3428d80de076c5d54281875608ea13fcae508f60f14422426d8b4a2ac2130ce2b04c1030656e8e1508c603020c5c18b0a01083e0fd86a5154e3534107842a8467086404f880f1a9a07ec1e8823284d70d7c1a7847d1a9a027a119c23318fd034601680d08217042c01682770fda1f0419d87c284c338542c185c484870f0c0bc81f2847f242c48686f8844b018c08480d6843b02741c180d6842b2b5c2f78261192a0604464820f807a34520fac4530b6a0bb470a41e5844e1f1426241bf84d20034518805d05ba16020decadf070607aa0d1c41f088a15a40fa403d80de00f456d402b8056)))) (q (q (ReplayFast.packedGroup 6 0x24e402180a30e39018e28a8517019e1f5a02bc38304ee02740348a61159e01942ec8ad103a5011601f8ae902de011402b83cb07820bcc17b8add103e018c18382b50422137c3e683cb04b60c1c15a823d013a0bcc56e82f708f609dc2b38941126e173456f80690362132410e8853043617f424481bb08ba07ba031cae915b22b5c4b187c70b6624c449b8adf066a0c6c26481e109e9015e4a78ad8808b011412d85e5125a17dc01f8ae902de0f2c1798add103e015c57486410669015e56f803302860d9c2f1404593fa17e42fd8ae515b22a9412d85f315ae0c1c491803f15d20edc0f382b5008319042e7805d1022215201fcad902de096c4508abf05c21c6c020805715ae027401f891d125a17e42fd85e515c62e4419e85c900122b7c426841915ca0e0c09a8347103e16fa01fcae300822afc031825b007a2b644508abf0082015c56b8b9107b62c3438d82e104ee0c6c26488cf0f9a087442982a905ce00fc022824710d9018e04b8ade80af2afc56c8ae317221c6c02382e1086a1b5422b404185e62b72018cb73020100be4478ae0801f28ac12e8460801b2b8400686f9016e2b740078adf0fea047c5238063008e2ba405487290e8e09a4037888f056600bc0ed8133040208241f68031004e0dd2017c747001e2b7c39482b3008e2ba4447800d0df202dc56e87f515ce047c5238063015201bc693802f0e8e003c56f87290566011c574888f023e0e74571402f805e17fc2e78ad907da0af435688050812015c56b402f95be223c0c6808715c5003e5738ae105fe2b6400686f9100a02dc56e872905762b9c08f8ae3005e02a42d18177148e018c134806f0536253c00781db078a05c40998209040e0924465400f87060bdc183817b06610036573802f02ee047c05485a315c600341f680b715ba01e456c802f02ee003c08f804104421e3405485a3008e2ba415e813b0d3234a436382070f422b8c00683ed016e2b74034838305ee0c1c03e800f008e2ba456c8ae311562404033407d86a60f1c4c08b810b9e0a940ec80670cb2150c0b6407995be1fec08b404183b607742e7400d95c62b9c05b8add01fe2b7c3fd80a1018a011c08f8041005e047c05485a302ee2b7c0238ae90e8e09a40378d270b9e077402e800d0402080c3c68ab51576063c03e80790a0a28f4455805505ba149208bc04715d2047c054826915b20af414d883b17262b8207fc0a1008e2ba408f80a9016e2b740378d2700d20a341c18ae702ee2b6407f8981130617fc2e7818d03b21b6400640ff805e047c14680ff0f1a003c05485a302ee0e0c034804715d201bc69382bd09ba22ac2ff85cf060e0c1433d818f03ba23fc3f780f5037d03fe0bb80ff0b9d02860f481c5008e2ba408f8a73146a2b7c1468383021a1e9c2e78ae6801f00bc0078abf008e2ba2007cae702ee03fc007830515cd003e2e78ae7023e003c05040ff823e004400640b785e62b9a043cadf14e62552017c25b15ce011c574808705fe05dc3948747005e03fc56b80b70ab617c43cb87230e4a27f42b88ae115ae25ac09b40ff8136095456c402f95c600bc574816305c22b62017cae9005e223c5704087805e077c574822b010e2b8a03cc23f097d00be08f8ae100f200bc56c869f008e2ba415e81e101fe2b7c0348ae312f2136c1c1810d143a054c3c1402f808e2ba407f8adf00d201bc03c826715c62b84573811707da0e0c4da810d005d045e5748979098e23ec5458ad6821b26d4029834681ff011c56f807915c22b9c571831f010e051c086408783be021c574407995c22b8c03c80ff15ce096c0bb8047010e2b643ef85f0821b0c742e740ff808e2ba2017c02f0389021e0f080ff02c501e65718adf063e2b945738067114216a2033c25b15be09f40bb806900de099c39480a907060bdc18382f3060a19ec3f782a10e6e14b4043819300f207241f7806715ae07c415f864710cd01e656f84d1040a01e41a5410780a607aa080c2fb09cd03fe1708ad881d7228457440db89aa060c56240a195b605dc2a34013909227dc13680aa801b003400980a0816f089c3e58252806700d40198b9e816b01ac30b80da81272b640498a008113202c204407f86460f52000c00115cd011e573800184b601bc0ef8269015202240008adf063613241c18b4b00d20a4c15f81bd00620ea2003cad715b216cc1f48a2480032b845718001016a001c0ef807f008e2b5c4b5855b15b216cc4a783c1056e1cf41fc82f103a9000605a800715ae25ac000855b008e01fc12d81df06360c941948327030a15e405b8ad90b6619fc4ec86b70f3a10bc1f680eb03aa04fc3b740eb95b21a4c1a281750de102de19383cf0b9d02d656c800704b619fc3cb82368003011c03f825b03be09a4054800715ae10744ca8ad915c214bc2d9896b15ca0f0405a83291122223415b82f105ee00043c987170f49000656b8ad90b6625d42ed81d50002189205acae304b62b640038ad70a5e2b941e08ae112d616cc0ef817f008e01fc05b800715ae2b844b5825b15b214bc57283c10b6610740ef87970e321c5c34d89ad13320adc18380b4816f1adc47682b7064e02dc409827f028502de56c8ad70a5e2b941e08ae112d616cc35b842f07da0adc19389d905d6143c0ea80b703ce050a05bc6a101d61fcc05b40eb95ae2b642d9841d133e) (q (ReplayFast.packedGroup 6 0x2b8c5398055006e0c9c02240558cee00d611e8add013a135c13b8467008a0bdc320846b08ba017402f8027006a120a022c3cb0b9d00de01b8ae2807f10c44cf4037806e0bcc56e403785e6008c753802b008e363456d8ad91ac2341410c826b1c2a0cb402a8adf1cce0c8c5398b2105fe38ac23182330b060bdc183803f143a2de45728efb15c239f40058901022611d453b8d4d04b209dc32086a512f62bfc39886c1120a0a6477380451a9a38546828d151ac2000c3a3883518fe10ac0e38ac90ebe2ae474388e115e200dc2a4853b0b7a01840fc404590661f4402285bd0b4a132c0fc4045813a2b7c539832305660b641ce807f014a04b409782b4807f011c56d802b0046015456f82ff1c5638546c68d0515b208cc0318c950c9e25ec57f8a13007e0bdc59083231d4e1f1438d82e11ac22b84005890104ea353402b85590aa615dc3e8827715be11d42f7809d08c638ac5398e67057606ac15981d50a3231fc085839d000a3bec4eb8225038a3b9c022405780ae2902031c2f7008e2b6c02a8adf05fe2b643e2871b05c2156c02b8ae1120203ba01fc04715b600fc56c405795b21a4c0e64055808e2b6c02a8a4b004600ac02b811315c1015e17f831b15b21c6c04e8b2d15c2002c4128bb104ee132403486410b9e23fc59781d901ce050431d821d09ee1b6202ac0230056011c17f831b15b22b6c38d827700d21904570800b104a044c5d8809d165a173c24980e703b220e410e4053821e0e3201dc0a3007501263928584808b1ae404f834f065a160c68a864f0d4a27dc3af89c90572239c2dc8ab90b220994482820a808305bc066403f95ae2b8423283f0806f16f40d1402384b6008c56d81770be2076c0ee85ce806b00d406e80b5091900ce47683cd00a62b82014c71b05c228aa011cad9006e2ba4320802306e600a438b86991456014c5704029806e2ba4320802900460dcc020803f0f8a00dc574825b0c8209dc01182f315ba0ddc1b3830506e60c1c17b896f07822b8456f82b715c6222c0198461035e14f409187d710ca18ec52e404195ca2b840cb8053035e2ea201fc03715d2096c320827700460bcc56e837706ce0c141b9830705ee081c34f869302e62b942e7896f078207645708adf056e2b8c49b8b21111600cc2e081af0a7a03e42c9403780460bfc57088a106ce096c1b980a505e62b741bb82f704ee2b6417081a70e362b6417081af15c2228417187c503822afc292873d059e05440db869910ca03a451b82bb03aa24d449f85cd142e2de436986c915ea062c3d7402385fe0bcc56e82dd0046287401b8129007e2b840d684ef008a28dc34a822c807f00dc09481e100460b7417f837706e6096c574806d00aa173c0f38bb115c62b7c590819915c100de01180a715ae0b7417f82f315ba0ddc1b3830506e60dbc183825b15c220fc2ae80fd020a012408780370046029c56b836f06ee0bcc56e82ff15c220fc2ae8635102213bc50e82f7152e06cc56c89510ce2159201bcae9130a190401b83e102f2173c49c84a9026612ec042807280472b8401185b115b1008e57282dd15c2011401187c515b1008e572804106ce0bfc12d837315ca2b8405282dd05e62b741bb8305060e0bdc31d880b0662008c55f8ab7157a2ba44b783c10422261432088ed15c6173c5c0889b007d008e5728ae10c761af435d88c10045010656c8ae100ae2b8416e804106ee0dcc12d8047130a093c22385cf03ce008c432405797222b8a022c1e105e62b741bb8367060a0dcc18382f704b609dc02a81790b9e0f0c5c08ad90e3625bc1088adf081a2b8c44580330d9e14f45cf404185e62b741bb830506e60c1c17b825b157e246c55b8abd15d225bc02383c115be06d4108827b130a19044768ae302f2173c5c0889b164204cc1038279058d00fe103827880472b6412d827705fe0bcc56e82f706ce0dcc57080a510160cc443e82dd06ee0c141838b8306c22b8c3ca87f102c625bc4c2864115be173c02b8023026601b4104402980522b8201bc467154100a6571803f15d22b6401e825b008a249c48d8921125619041b9805300520bcc56e8063006e183c30b848f00660f041e7804115c900de0b784b706fe2b9427183a30d2e00dc59f83c70a55018e574805304b62b7c5d883350cce2b941e38041006e03b2019c66716d6188a014cad9007e2ba40228921060e1904495891b124e019456c803f15d200f40228921060e19041b980531256246c493825b04ee05bc0148b2105e60d9c1bb8add00ae035c06982fb022200cc1fb85c715ae1fdc066885910be19540318ae480cb123c12d89fd15d20dcc0b7836700ca0f2c19a881f02862b7c019862c80cb0d9c12d809d13fa2ba4029803d04ee05bc572804100220f3c52b8bb11272081c56f83ed167e2c8442e852b05f60d32031c6970a11015e02e84f910b9014e552890f056d00a6574825b04ee2b7c0348383063600a4068864100c9011601f8ae9008e2b6412d803d04ee0114417888b1146247c494889f15be01a41c18063007e0114445825b124a24644178adf15d20e0c03481bd09920d2c029822f070600f413b809d00d229841838bb102de015c23583e303a60c1402c406395ae123c3fb87c700c61844068802915be2ba4023825b096623b403281e1065e143422b406595d22b7c264806904ee) (ReplayFast.packedGroup 6 0x27ec51f82b3097227442a9807a812f2b7c587824b057604c4570408393aa273c1a9408180de2b6c572804315be27ec0408ae500c62b8a040ca3f15c101ee0378adb007a1ba43c386ec80872b8c682824b08c638ac0378d8d007a345404b8c7f066603c470a832d0b0614cc37b80831d4e2b6c00589fb023e0bdc56c8d6112f6041c23e8aff1426010c77d807b00de2b6c56c87c5023e09dc03480970016156c040814315c203a4088803f138d02060058ad900de2b6c1258ae1019e00fc33f407b95ae32542f7801706862b8473e89f7067201dc3af8a47139204dc06f890506223a1c1c8821f0ad9010e0378adb007a2b643e2800b020e27ec50e80b3010201ec34f8043080e2b5c3ad87550c661ba44b8895d00be2d140a440f185e62b9a059c083001601bc56d811f013a2b841258383143a0ffc22a828b15ae2d842ac839906f1025e0058ae315c201bc56d814715b102164e481368107008c573407787f60e9423a89ca80af008c753404380de2b6c01e8ad7041a0a7c2ad824b05ca2034059403b9cd239f41a840358f8a10ea019cadf00d2132418d83830085009657088f515220b8a00ec695102227ac5a881670f05003e0118025060e003c18d8075009d003e1838ae301ee00d4094800f02320ad4570861503ce25440e8400f80462b8c1df803d1dce3a9c07b8adf1cfa0bcc17f8e67008e36346a68d050432027c01d8c9501e22c4c57f873115c211d4360890508c63854195832d1c56160c1a888e70802015c01a8129001e254430c400f8c8200ac012830715c62b7c5b5809d006a03dc56c803300ee0d5c0948ae1032a1f5c17982f702de09dc0078adf0ff6079c0b48133054e0d74517801c801f173c0ec80a313ea0b7434e800e80ef2b8440889df133218644fa82dd03ce028c2e7405787823be408e403b81ee0bfc1ff8ae0804b008c56b8305060e19040b2815f005600f413b83830992054c069809700762d2c0428025058601dc1bc808300ad057e56f852f15b104ae473812a827b16e408e40a3814600aa04bc31b09920c1c04b40a381462612095c5b902bd04762a2810081ef0bcc56e4035827a03dc56b81d700462b8c1df8ee7006a2b8457181d7056a047420986290296253c56c403585fe0bcc02780751cce118c715803d1a9a325435c809f0656011c6c68e15065a160c0118ea7025234143a880f116262bfc3988a13025614843af84111572239c2c8890508020404210803507e504f61798adc80eb00ac0a980850fb2173c320852d110e269a027c02b05e62b7c09e838300d2132404287d9009e010c1a5839b01a608c403a84f305120b4a07bc12903ae05942f68557004603dc56c4165823206e456c40f795c200ac297869b15be02743ec815301ee173c320821682bf1554080415380220c6c26481e3012d043e210810082172b5404e810a808b0114573404980ce17740248ae8817f01bc05f400b95ce002c08f40ff821e03fc1804101821e040418541498986092a06dc10701b500ce08380010065051e125824515d1046e08d825a821b0d5412540c981922b9a029c05315a9024e3e4810c8117022c0494143843a2b5209fc3a7049500ee01d802a80532b640148ae8827b06f40154137892e2b82062c047018904c63bb824a825f01bc3778ae8815b077405640b983ba02e2096c271094d04a620e802a824f09ac56c41239a2a110c0c0410f821e094208ec1e3056904661948b60822f2b6c0c285f082272b6c0bb822080df01bc08f410f85ae0004155403f807e2ba2086c1c115d100be0178ae8820f0b8457440bf817e2ba2082c00102d5032e0658ae88203000416040ff80020ac207ec3d515d103e62858ae881db0e04574409981322ba2074c46515d103762788ae881af10c457440d3800225ba068c1c315d1033e4128ae8818b23ec57440bd886a2ba205bc00107d502d62c58ae8815f240457440a794d62ba2050c1f715d1025e0008938810f1c845744085800212ca040c7db15d101fe11c8ae880fb0004108407b86422ba203cc30315d101ce4538ae880db2604574406791522ba2032ca4915d1018e4bc8ae880c3260c574405f956a2ba202dcabb15d101664c38ae880af13cc040807a80ab2ae401ac03515c100de2fa80bd15b500060008ae6806b39f423a8aac80132b5c56c85e715c1000601b805515ca00ac0048adf064600d456b8ad900021f1c38d82e107962b8c53980450192028c4c282dd0e7a118402e816f15c60bcc56e80cd15be1fec1e5827705ee05244b686bf00620aec36f83f880ab002456f803515ae14bc56c400980560bfc004803515ae2b6400087c70e360b840238ae10b6625ac34d88c30aae29341da824e801301a402a84c9006a2b5c00085f5001217cc1798ae5060a19041e08383063606f425a834b00860de4272805b073e0e8416a823080ab00d456b8ad900021f1c38d82e106462b842d985db0e9e0b8c4b586ab01f622d445c82f3087d00060008ada8087041c1a54035806e00f4015809d00aa1904182831b060e0e0c03484c904ee2ec4530804300b2074c22f8037007a00ac02a8069004602743208ae306360e0c13b8a610992010c1828307176201640e9810d0b9e02bc16e8ae1014a0bcc1f78323058a00d4572405595c22b6402a894f15c5015656f802b05e6008c191809d006e))) (q (q (ReplayFast.packedGroup 6 0x1de00080768093000402440b380020c6201fc001007d024e0008092805f00040174029800200a2058c00101b502be0008106814f000413040a380020ee2050c00109a50266000856c812f00040908ae8812300040b1408f800202c2046c00101f1022e00080988113000407440878002035a041c00105f1020600080d080ff0004067407d8002205a03dc001017901e600080b480eb000405740738002029a038c0010ee501b6000808680d700045b0406780022e22032c00100fd018e000807880c30004039405f800201b202ec00101d5016e000806680a30004032404f80020b7a023c00111f9011600080628087000403040418002245a01cc00109b900960f0846080431d7c5098e7d0042009201bc96501c100ce0218ade804b39f4012402b882200ea013c573021d009609b84270d8100866a685210ebe04b428d808480330fcc2b98527020100060008ae6801f1ae404f86f71625001602d8ae080030bfc007800515ca0f2c0648019001e05bc0028ae508f60bcc56e83c115c61b3c17b804f15be1fec1e58ae115b20004015831516e6253443f8045019200e432080710bb2074c09c89b28033003c0b7800515ca11ec1798add07822b8c36782f7009e2b7c3fd83cb005609dc56c8ae10036011c56d807d11da007c010802b060e0f2c0b7847b0002009415480e301ca0062012c30500bd0086012805d0b9d007e5708ad915ae19fc045807b133d003e179800e803700dc205400f95c6015c0278adf1cce011c0028efb00022b8423a8e7d1c562b742318d8d0016353468a85411c2a0cb42c18a771dce239c6b08d0504320a3c57f87310d82241441985bd1ac2002c6a6828f15fe38ac56e84630a823854196858314ee3b9c4738ad9020a040414b8420800b0bcc570804f15be003c56c804715b62b740138ae280032b8457182f315b200040238adb003e013c56f800510622b7400d8afd1b1a3b9c013897b1df62bfc5b680471b1a385429c832d102a013c73380231d4e006c01080e1061e38ac3988a1307ca239c73e85b90d822414419842101fd009e50e8951075d001668282191a2a1bdc4b3864f07ce31fa000c00f15ca0bcc56e8041001e2b941e0847b060a0c1c32082f315ba00ac0198ae30ff6014403a8b6b0102017c16e85cf00ba0b0c56c82b705ee013c0118005008e2b6c0008417040e148c035818904ee0b742918add0ff601340ea82b3024a0534189838706ae009c1bc80311332039c42c84ac80d7003c57283c108f62b6401e864100ea0adc0238adb060a0c1c1798add005600cc57187fb00a22dac040805f05ba000420b82070a46173c02e82c305ee006c428827700d6020c3b5404d95ba1fec0414001807a003c57283c1060a0c1c32082f315ba00ac0198ae30ff6014403a8b6b0102017c16e85cf00ba0b0c17b801f003608d442884ed099e09dc035808302ae2b941e08ad9056e011c56d876b0a460574159804d05c60a8c446898b00022622041c87d0cde0e1c018408195c62b9423d801f003618bc0a5817d0282105c066858880eb003c572830707960ad2028c0511e12204c0078ae5007a0f0432082f31c2a2b74183830505ee358456c82ff1c5639f477d804f1cce00ac0198d4d00463a9c00d802101c20c3c0238d8d0ff605bc1e580cd1dce0b0c15a805f056e0b742048999192a0d5c35c8103013e049c55988c7065a2bfc2c1873114ee1b0447389050b7220cc21080fe809f2b9c011831b060e020418280d315ca01d4027408195ae0c6c264808115162b82040cae50c8202da03dc08915c101de56c87c701b901ae0ff8b490411017e15a80a30395016e23a88d080b32b8473e807680ab0d444f08158806b00d456c40439cce0152012c0270481002e57382f7004a2b84005824b019e2b8a012c00b00b201bc01e804315be2b5c2ad824b15c21d8c56d87cb13f625ac0a2812f161e23f409883f514462b6457088fd15ae25ac4ec84790b66032c012822280b3002c0218adf00b223f4570405985e62b8402c808100862b7c587811f0bde01bc56d824b0262016c15d805f00b6092c0218adf161e04c408f806f15b6027423a80591df6385402b85ef1cce3634231803d1a2a0234414804b0ab202fc63f853910620cb4035824b08c601bc6c68e15007a345429c832d10622b6c0258c7f0ab21af4414811f0086015c2f78e670e8e19d42f68c9511320f7457f8d05119239f4130406b8566043416c88ef067625ac0358c95113203640848a4707ba2bfc73e82611a0a232202fc05f03b2024409f8a87017e154c03d804315be2c3c0988307007a01bc6c68e151a2a14e41968831192a010c56f8747049611d477d80571cce118c08f82f7060a090c4038c7f113234141ee88c915fe39f4130407b85ee1cd202fc04315be01bc56d89fb00be27945c48ae280bf041c56c405b80862b7c0378adb13f62c3c02d853f15b1016e0378adb00b6017c56c82f70086092c037803d15be2b6c06380bb161e04c408387c50d521a4c03d8ae305f21af42ac82290ec6061c37a808f0142251407e407b818e02ec0378adb13f6041c3e285b10921016602c806f15b603b202cc0430102025c0378adb15be2c3c041824b13f60164021808100de2b6c56f888300f62b8202cc8ef0b1e2b8451f8059155215c444e407b80de2b6c02f805b143a) (ReplayFast.packedGroup 6 0x29dc39880a7000a241400b811f1a2a000c56c842b16a631fc64a808107fa182c52c4017880a02847734011800201bc6a68d151086003410c896712f635843528ad915fe113c6c7842b13de31fa003c0070022047c5718ae115ce2b7c000809b04d22b6400d80bb00fe253c00b81770001005e12f8019002d006e2b78ae68033047c1e281e70002026c134825f052a0a1456c81e500de01a413e883d17021344103823b00da1b64029401780020c141838015823e01a415281cb0cf603d405c4011800207740ed85cf15cd002e08f8011002a076c08b400795ce0bcc56e4003800600bc56f400395ce047c0008069070602a4035800305e60de4183830515ba1cdc570805b00c2005c003800b0dba045c07a80ac802f047c0008ae10e6e02a456b80bf0901002e36c800115b2079c34c85cf00520b740564007857e2e6407384870309000e02e8ae080032b9c17f8ae1023e2b6c56c8ae315ce0bcc56e80030096025c18282f704ee013c03f8093000e0ec40058ba30002076402d85dd0eda173c0bc861b02661e12000cadb15b22b8c57382f315ba002c5d180930006025c025807f000e0ec40478adf05ee02bc36c863b00ce079c34c8073014a00a44cd89ab0662237c00081548017047c56c8adb15c62b9c1798add0126000c04b804b00fe001c1d8808f15be01a41c1801b0f8a0bdc13b804f015e00c4005811f15c6000c56c8adb009e012402d85dd00da1db40b0861b0ee9002e36c863b00ce079c34c8073014a00a44d7833111be00e2003cad90f8a013c05785250b6200d2001cae1023e2b6456d80031a2a2b9c6b08c7f1a0a26e410780071b1a085421289f713fa2d3c2d287c5009e019437082f701dd001e08f8ad915b6000c68a8ae7007a35344dc8d611a0a08640938d8d18fe07ec407897b15fe0a0c05d857d00161094571802713fa3b9c570807f000e00ec01f85ef192a1bfc17980ab1c2a3a9c71584230ebe00ac4738463015e00dc00b8efb008a1a7c50e87830abe1802003c0bb15b22b9c013842515c63b9c6c68d05043231fc0fd880f12f62bfc71584230016358409382830afa3a9c1798e150ebe00ac4738037023e2b6456d80031a2a2b9c2128ae315c202ec4fe807f003e11ec0b7867f060e3584027803d1a9a002c7738d05005a1bfc1798ea71b1a086463f81fb101e25ec57f8e2b0846049c141857d1c2a1d7c01588e70032001c3ec831d07861b3c15281e705ee17bc64a80ab08c626e405780171df628744088951003a035200ccadf1cce01045908071008e042c77d8098802f108c02c88e70ebe008448280190066005c4258084805b2b8456d80031a2a2b6457389fd0f8a013c2ad808d138e25ac03280771df61b840a6802c804f047c56c801b15c1001e1b6811f15b602ec0018d1515b22b9c4fe80271df6007c2128ae31dce118c2968d8d1a0a086463f81fb101e25ec57f8e2b0846002c6b08127050615f401e8d4d13723a9c0578ae100b201fc4738037005a1b8403d8007192a1bfc2f7839b072e02ac02682f31c29013608f842300b2239c57082770ebe00844828019006601a40d880850236050a01dcad700fe02fa01bce7d15c2030c04a807507662b7c73486c10f7210cc4828e87016d00b62128ae115b200b434982f7050d00b608f8adb0176000c2128ae31dce3a9c2318d8d1a0a086463f81fb101e25ec57f8e2b0846358409382830afa01644738ae100fe39f456c89b9041e1f1402780af005214a4036863b005a047c31d8d1515ce02ec753804f0aa615643e881d100f20abc3938084805b0b9437988d702ea3a541438681105202f40418e68804f14b42128ae315b62b643e2804f015e011434f8a1d02762b842dd836a803f2b8c56c894f15c1002e0058e2b05fe2b9a005cd8d1a0a086463f81fb101e25ec57f81a51cce108c005811f15b63634682821918fe07ec407897b15fe06947348ad9015e027400f400b8f720302001c11f15b6000c2fa809d15c219fc56c4003823e3634682821918fe07ec407897b15fe358409382830856002c063857d15ce02ec7538037000600b409a8adf1cce00ec77d8ae31dce0bfc17981f5086601540fe80a311ce241414e8833022a009a01dc11f006e00b409a8adf019500de6c68d05043231fc0fd880f12f62bfc6b08127050610ac00580c70afa2b9c6a680bb1d4e2b8c773804d15be39a43dc8e150b6a00ec47380b505fe38ac219875f03fa241400c8e7d01763a9c5708e691b1a02cc01b8358816b3bec17f80999c2a02ec7538d8d1c5610cc0fe8905013220cc064841a809b032c77d811f18fe3414215800b018e363410c81fb101e25ec57f8ad9015e2b6c0278ae715c60bfc715842301762c847738d61024e0a0c2be82771a9a3a9c17b82f315ba3854231875f016a272447380cd1cce0e0c03482fb010a2b740208f0b0f5621f402684fb131a22c401c40cd9c2a38ac05d8ea71b1a10cc0fe8905013220cc0648b4081972b6456d804f15c601c457040c98ae604040e78420818f353468281fb1b1a071c3a8852080172b9c17f800a817b2b7423180bb1d4e363405380bd169e27da05ecadd08c602ec7538d8d0e62029c36089f7120a1f8405e40a5823e0e0c30e80a4817f2b6401f867e817b212c09e40bb80462b9a042ce7d00b2021409540b791c2006205ac9c90055)) (q (ReplayFast.packedGroup 4 0x2bc171896b002200543e98087029e15ac0028ad715b21f4c0578ae112d616cc001800d00220054174808907fa000c0028ad715b22b842d980af12d60b4404487d316ba000432a84a50aa2155c031808a8003047c6b0800519261ae4093800100de353463f800f001a363c57f8283002e047c0028ad715b22b842d9800d000602bc4b582d100220224000800b1b1e3bec75387d300de353464986b9013e35840ad801900a21cf400481510ad607541fe80f301f61aac2a88c7f0a021bdc00786550d4a1c4457f82bf15be399c23a8007014e34140094019823e003400c81e1022500660018ad9015e0244571401780163bec7538ae10152000c56c80af057e001c56f8e6708ea029c5718123008202c42d18038802b1a4c56c4007823e000405482ef070a001a008c11f000a2b5c56c87d3015e0094089400d95c200040028ad715b21f4c00180af009e01ec4b5808900121e842f6899f02b601f2002cae714fe0012003c2cd0395001608f8307000200141828272800b0c1c003811f000203140bb802315ba026c0018ad9015e2b84571804100e200e45728efb00be202400283050e6e25fc3f780190029001656e8d0515c2017c021801115b2118c000806f1a9a3454421800d0432259c4bd85411c2a15ec6b086a50afe11d473e80571cce) (ReplayFast.packedGroup 1 0x15ce39f4183802300062b640028ad703720bfc570800d000a2b5c56c85b30006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000008000000090000000000004000010084008000060200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000008000000090000000000004000010084008000060200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000008000000090000000000004000010084008000060200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 75, 86, 91, 100, 122, 172, 175, 207, 234] 0x40000008000000090000000000004000010084008000060200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
