import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10d613266)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x2bf)) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x142e7e284)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14224446889) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x126e46274)) (leaf 0x1b232463889)) (.fork (leaf 0x1e61d439853) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14c868)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x11762744c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1ce1a433863) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x150e9a28c)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e2744d81b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13666527e)) (leaf 0x1b235462895)) (.fork (leaf 0x14622c41803) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x152874)) (leaf 0x72064)) (.fork (leaf 0x1d22c454889) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 26 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(start h 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 33 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 29 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 45 7 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 38 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x111e1c436)) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1be17c2d84f) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x14968b288)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4b893) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x12f65727a)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ea1d439865) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14f86e)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11f637270)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x15a6ad292)) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13b66f4dc)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19a2744688b) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x185703604)) (leaf 0x19222424809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 27 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 36 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 54 0 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 31 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 48 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 39 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10fe18268)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x145e84506)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13c848)) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x168eca592)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x11b62f26e)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1488e0)) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1386694d0)) (leaf 0x1b235c69897)) (.fork (leaf 0x19226444809) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x154878)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1622b454831) (leaf 0x103e003fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 27 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 42 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 52 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 38 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 59 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x114e2226a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619c31843) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x14ce92522)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1722644a889) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x13365f4bc)) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39867) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1736df2a0)) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x12363f272)) (leaf 0x1aa33462845)) (.fork (leaf 0xde1ac3382f) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x15eeb6294)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x13f677282)) (leaf 0x1f23646b859)) (.fork (leaf 0x10f18d) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x18c7112ae)) (leaf 0x1422741081d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x10a60d418))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 28 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 44 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 37 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 32 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10e615266)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x144e82286)) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744a893) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x128e4a276)) (leaf 0x1d234464889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x165ec4298)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f89d) (leaf 0x12d82a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13783e)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x15369f28e)) (leaf 0x1da394668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1376674cc)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x153876)) (leaf 0x610a212422843084)) (.fork (leaf 0x1762b45588b) (leaf 0x102dfe3fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 26 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 42 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 34 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 38 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x113e2026a)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xd619431843) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1458da)) (leaf 0x1d239c53867)) (.fork (leaf 0x13225c4a889) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x13165b27a)) (leaf 0x1e234466851)) (.fork (leaf 0xfa1d42a835) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1706d929e)) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12163b272)) (leaf 0x1ca334628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x15deb4294)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4d897) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1418d2)) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44888d) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x188f0a2ac)) (leaf 0x13a2540e815)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x10960b414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 28 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 36 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 54 7 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 32 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x110e1a432)) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfa1742a81d) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1448d8)) (leaf 0x1ce38c51863)) (.fork (leaf 0x10e195) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12ce52278)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d439855) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14e8ec)) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1822844e891) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1388c0)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21b43582d) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x157ea8290)) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2844e81d) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x13a66d4d8)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x15623c45883) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x15587a)) (leaf 0x18620c21803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 27 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 35 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 39 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13683c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1468dc)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1346614c0)) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x176ee62a2)) (leaf 0x6604c)) (.fork (leaf 0x1622a453889) (leaf 0xffdf83ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x125643274)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xde19c2782f) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x161ebc296)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x141e7c284)) (leaf 0x1ba3546685d)) (.fork (leaf 0x12223c46889) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2b7)) (leaf 0xea1941a825)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1338b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 33 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 41 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10de14266)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21742d855) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x143856)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13b8c6)) (leaf 0x1d232462889)) (.fork (leaf 0x1e61cc31853) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x164ec2298)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4e899) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11862926c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1478de)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x136e664ca)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14624c41803) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x17a6ed2a4)) (leaf 0x79072)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1025fd3f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 26 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 51 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 29 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 38 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 57 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1358ba)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xd619c32863) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x149e8c288)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13065927a)) (leaf 0x1a233464851)) (.fork (leaf 0x1ea1d439835) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x16f6d729e)) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x139842)) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15b6af292)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13be704de)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744888d) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x1568fc)) (leaf 0xde13c1780f)) (.fork (leaf 0x1762dc598a3) (leaf 0x108e0a264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 36 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 54 5 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x110619430)) (leaf 0x1f62f45d89b)) (.fork (leaf 0x1ba1742d81d) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x146685508)) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2744a815) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12be50278)) (leaf 0x1ba344668c5)) (.fork (leaf 0xf21d439855) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1696cb594)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1c22844e899) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x11c63126e)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x156ea6290)) (leaf 0x1f63d479873)) (.fork (leaf 0x1422744a81d) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1408d0)) (leaf 0x1ae34c63897)) (.fork (leaf 0x11e23445883) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x1816fb2a8)) (leaf 0x12620c09803)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 27 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 42 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 35 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 52 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 30 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x11562326a)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x14d693524)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722844c889) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x133e604be)) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x151872)) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x13a8c4)) (leaf 0x1ca35462845)) (.fork (leaf 0xde1ac2782f) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x14b866)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1428d4)) (leaf 0x1c23746689d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x2b3)) (leaf 0xda19416825)) (.fork (leaf 0x1722d44a835) (leaf 0x10ae0e41a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 28 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 44 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(start h 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x134838)) (leaf 0x1722dc5a839)) (.fork (leaf 0xba16c2a81d) (leaf 0x7e0ec1b833))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x145683504)) (leaf 0x1ce39471863)) (.fork (leaf 0x16a2744c895) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x129e4c276)) (leaf 0x3943a86d0ce1963084504a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1686c929a)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c4e821) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x11a62d26e)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1546a128e)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744d895) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x137e684ce)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19224444809) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17def42a6)) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1035ff3fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 42 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 34 6 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 52 5 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 30 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 46 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 58 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11462126a)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1c61ac32863) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x14c69128a)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x132e5e27c)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1508f0)) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x12263d272)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc35867) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x15e6b5294)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17e2844f88f) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13e675282)) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2744680d) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1578fe)) (leaf 0xba16c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x109e0c416))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 28 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 44 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 37 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 32 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11161b434)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d84f) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x148e8a288)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12de54278)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc32855) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x16c6d129c)) (leaf 0x110a1f)) (.fork (leaf 0x14227448821) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x11e635270)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1da1b435865) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1498e2)) (leaf 0x1f63cc71873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x13ae6e4da)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19626c45883) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x184f022aa)) (leaf 0x1322240c809)) (.fork (leaf 0x1762d459893) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 27 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 43 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 35 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 53 6 (by decide))⟩,(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 31 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 39 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x116e2626c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1ca1b432863) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x14fe9828c)) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d88b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x134e624c2)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1776e72a2)) (leaf 0x6a054)) (.fork (leaf 0x1722a452889) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x125e44274)) (leaf 0x19231c62889)) (.fork (leaf 0xea1cc31853) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1626bd296)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14267d284)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16224447889) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2bb)) (leaf 0x620bc1682b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x10ce12266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 29 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 45 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 37 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 33 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 41 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10d613424)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x63e)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x142e7e4fa)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a224446889) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x13b846)) (leaf 0x1b232462889)) (.fork (leaf 0x1e61dc39863) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14c8e8)) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x117e2826c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x14785e)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x136e6627e)) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1528f4)) (leaf 0x7506a)) (.fork (leaf 0x1d22e454889) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 26 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(finish h)⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 41 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 29 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 38 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 57 1 (by decide))⟩,(filled h 52 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13583a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x10aa13) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x14968b514)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12fe5827a)) (leaf 0x1e2344668c9)) (.fork (leaf 0xea1cc2a835) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14f8ee)) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x11fe38270)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1da1b43584d) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x15aeae292)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x13be70280)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x15687c)) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1e62d459893) (leaf 0x1328b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 36 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 31 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x110619268)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec1f83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x146685286)) (leaf 0x1e639471863)) (.fork (leaf 0x1aa2d44e895) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x13c8c8)) (leaf 0x19a32c6288d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1696cb29a)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822844e899) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x11be3026e)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1566a5290)) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ba2844e895) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x140850)) (leaf 0x1be35c698c7)) (.fork (leaf 0x1922a444809) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x1548f8)) (leaf 0x11620c05803)) (.fork (leaf 0x1622b448831) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 27 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 42 7 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 52 7 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 30 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x114e22442)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x14d69328a)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b22644a889) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x133e6027c)) (leaf 0x1ae35469853)) (.fork (leaf 0xf21dc39837) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x173ee02a0)) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13a844)) (leaf 0x1ca33462845)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x15eeb656a)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x142854)) (leaf 0x1b235c4c859)) (.fork (leaf 0x13e2444788b) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x18ff1862e)) (leaf 0x7a0d416825)) (.fork (leaf 0x1e62ec59893) (leaf 0x10ae0e264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(prev h 28 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 44 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 37 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10e615428)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfa1742d855) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x145683286)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2744a893) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12964b276)) (leaf 0x1d236464889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x14d8ea)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1378be)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde1b435863) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x153ea028e)) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d81b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x137e6827e)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x15224444809) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1538f6)) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45582b) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 26 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 42 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 34 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x113e2043e)) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619431823) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x14be9028a)) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422644b889) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x13e84c)) (leaf 0x1a233448851)) (.fork (leaf 0xea1942a835) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x150870)) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x121e3c272)) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21bc3582f) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15deb4566)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f897) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13de74282)) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x15787e)) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59833) (leaf 0x109e0c264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 28 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 44 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 32 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11161b268)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ba1742a81d) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x148689288)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16e27c4c897) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12d653278)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1d439835) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x16bed029c)) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844e891) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x11de34270)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x149862)) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x13ae6e280)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19623c45883) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x1558fa)) (leaf 0x12222408809)) (.fork (leaf 0x1762d4598a3) (leaf 0x105e04406))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 27 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 43 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 35 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 53 5 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(inc h 39 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1368bc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10a163) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14f69728c)) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e2744d893) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x134e6227c)) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1dc33837) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x176ee65ca)) (leaf 0x6704e)) (.fork (leaf 0x1722a453889) (leaf 0x1005f93f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x125643484)) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1bc2782f) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x161ebc576)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x141e7c4f6)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x14224447889) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2b9)) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x10c611266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 48 0 4 (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 45 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 56 6 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 33 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 41 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x10de14426)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc21742d81d) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1438d6)) (leaf 0x1e639c728e3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x128649276)) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1656c3298)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x118e2a26c)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x152e9e28e)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13766727e)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x17aeee2a4)) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 26 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 34 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 51 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 38 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 57 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x11361f26a)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe61ac32863) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x149e8c516)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ae27c4b817) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x130e5a27a)) (leaf 0x1c234466851)) (.fork (leaf 0xf21d42a835) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x16fed829e)) (leaf 0x5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1398c2)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x14a864)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x141852)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x1887092ac)) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762dc59893) (leaf 0x10960b264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 28 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 43 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 36 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x110e1a268)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ba1742a84d) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x144858)) (leaf 0x1e639c718a3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12c651278)) (leaf 0x1a23346288d)) (.fork (leaf 0xf21d439835) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14e86c)) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422744c821) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x138840)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1576a7290)) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422744681d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13a66d280)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13623445883) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x181efc2a8)) (leaf 0x14620c11803)) (.fork (leaf 0x16e2d4598a3) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 27 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 35 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 39 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x115623444)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x14685c)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13466127c)) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1cc33837) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1518f2)) (leaf 0x5d03a)) (.fork (leaf 0x15229c52889) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x124e42274)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1616bb296)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14167b284)) (leaf 0x1ba3546689d)) (.fork (leaf 0x11018f) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x2b5)) (leaf 0x15a29416825)) (.fork (leaf 0x16a2944a835) (leaf 0x133836))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 28 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 33 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 41 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 47, 13] (by decide)),(start h 2 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1348b8)) (leaf 0x1722dc54839)) (.fork (leaf 0xba16c2681d) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x145e84286)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x12a64d276)) (leaf 0x10d1cb)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x168eca29a)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4c821) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x11ae2e26e)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x148860)) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ba2744d895) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13866927e)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15226444809) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x17e6f52a6)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 42 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 34 7 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 52 6 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 38 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 58 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x114621440)) (leaf 0x1762cc4d83b)) (.fork (leaf 0xe61ac33863) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x14ce9228a)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13365f27c)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x172ede2a0)) (leaf 0x4e01c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x122e3e272)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x15e6b5568)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f88f) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13ee76282)) (leaf 0x1b235c64859)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x18bf102ae)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x10a60d264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 28 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 44 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 37 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 32 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x111e1c268)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xde1ac33863))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x148e8a512)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x13d84a)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1cc32835) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x16ced229c)) (leaf 0x2023f47d8f5)) (.fork (leaf 0x15629451883) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x11ee36270)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfa1b43582d) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x159eac292)) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x13b66f280)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1857032aa)) (leaf 0x15222414809)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 27 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 53 7 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 31 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 48 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 39 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x11762726c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x15069928c)) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4e89b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x13f8ce)) (leaf 0x1ea35469895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1776e75cc)) (leaf 0x6b056)) (.fork (leaf 0x1d22a452889) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x126645274)) (leaf 0x1a232463889)) (.fork (leaf 0x1e61d439863) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1626bd578)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14267d4f8)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a224447889) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2bd)) (leaf 0xda1ac1682b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x10ce12422))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 29 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 45 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(prev h 56 7 (by decide))⟩,(filled h 42 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 33 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a245c24ba9869e0d4c1bf4b85970a2b125d3c33b060d2e961d48ac4974716ec13a81ce970b16e45c28ab309312e86151828c973f07b430b81ee970b2a245c24b9d8b6609d45b64b9b93820ab44e14add93a22b744e94b95972a16c25ccc3f307e22b025c6c4b917192e5e21e864108852e561bc863506f52a3e5478ac497270fbc1f68ac097132e242d74b918b5e113c19f835c971f16dc0928b7c971b12dc5604b8b81ee16ca5c4c35d0c6a0d6a58acb0b16292a365468ac4970f13dc28085bd03be07f25c2caaf15892e0e2df84df0c9e13625c0c80d02c6203a5bfc17f0b6d2df60bd85b696f7162c1fd4b7987d217125bbc5b3014a09c45744aad89ae2ab426e4b758b6a16341fd4b7387662b025b8c5bf08f2135a5b7c5bf0b1212bc26b4b6d81e216ca5b5c5af00a6062c0414b698a2a145c5604b678b121712553caa71582146428b850b0b8a170414e828a96cb0d842d74b63845e2d8615b828896bf0ae42ca85b496b313945ac4b5d841e07f45adc1e503ce2afa5acc4e915892d5e1b285ae96ab12b42588ac096a708b428985c096a307840ee8abe969f074c0ea8ac2969b27cc5014b09961221c25a5cb0910dd2d26584886c968f2c244354b45961221a257dcafb0f0d2d0e57d878496832bec3c14b3f95f61e0259ecafb0efd2bae575877896772bac3bb4b3995d61dd259bcaeb0ee52cd6575877095df2bbc3ad4b3395de1d62598caef0ead2cbe5778754965b2bbc3a94b2b960e1d2a594caf10df52c9e57886f8964b2bc437b4b2395e21bd2590cafd0db12bde57b86c8963f2bdc3634af995f21aea576caf90d712c0e3558b0315da1a7258ecb030d312c6e2d48316963316b417a4b178b520bba58ac5ab03792c4e0dc84750b812c4625785be961f1704235853b0a412c364418885161711ec2df4b0990ca2b344334ae981da16ca571c6d10da62b9618a80570b792bce19385be95df1d3c565875095d71db43b78ae78b66029c1da85b495eb1d742fb875e95f71dec569877c96031cf439d87150be21c5a583cb070e561ce2583cb0716022bc437e8aff0dde2bec36f8af70d9e2bd45738aeb15de2bcc5728ae3140227fc32f4ae395c619b2572cae50cf52bce579868495df2bbc3494aeb95d61a8a573cae70d652bd657a86c096032bc457f8afd15ee2be438887130e021bec37586ed0dc61b6c36486bb16022bb4574869b0d3a1a5c3458a690d112c063558b010d4d2c1e5788aff15fa1c9c39487150e2e2c1438686fb0dda1b6436885e90da52c1638b87150dfe17bc3804b0396061a1c563868896072ba43454b0186e616c2578c6f115a21bca57fcafd15f61b7257ecafd15fe2bc45768ae90d5a1abc353869b0d3a1a5c3458a670d112bfe57c86bc95fb2bdc3654afb95f62be457a86be95f72bdc3664af98d6a2b3c35b4af78d862b243624af595ce2bc43584ae795d62b9c3504aeb95de2bac3484aef95e62bbc3414af395e62bd44ff89fd0cb92bd6571866a95e72b9433c4af195ce2bb434f4ae795d62b9c3474aeb95de2bac3404aef95de2bc44fe89fb0cb52bc6571866895df2b9433b4aed95ce2ba43464ae795d62b9c33f4aeb95d62bb44fd89f90cb12bb6571866695d72b9433a4ae995ce19f45748aeb13ee27d432a4aeb95c6198a574cae50ce12b9e5738ae913f227dc32b4ae995c61992573c67315cb16ac3374ae38b4e1982570c0090c4e002a56fc0090c4a002a56ec0090c46002a56dc0090c42002a56cc0090c36002a56bc0090c2a002a56ac0050bc2001a569c0050bbe001a568c0050bba001a567c0050bb6001a566c0010bb2000a565c0010bae000a564c0010baa000a563c0010ba6000a562c5ad0b521732561c5ab0b4e172a560c5a90b5a172255fc5a70b56171a55ec5a500152aee2d1800a9573167c0054ab78916001a55ac489000d2ace2438006956312140034aaf8906001a556c481000d2aae23f8006955311f40034aa788ce000a552c46500052a8e231800a95430f0c0034a9f8782001a54ec3bf000d2a6e1de800695330eec0034a978772001a54ac3b7000d2a4e1d0800295230e7c0014a8f8672001a546c337000d2a2e19a800695130ccc0034a878662001a542c32f000d2a0e196800695030cac0034a7f8652001a53ec305000d29ee181800694f30c040034a7785fe001a53ac2fd000d29ce17d800694e30be40034a6f85ba000a536c2db000529ae16c800294d30b5c0014a6785aa000a532c00705a60012531c00705a20012530c007059e001252fc007059a001252ec0070596001252dc0070592001252cc003058e000252bc003058a000252ac00305860002529c00305820002528c1c70009293e0e28004949b070c0024a4b83820012524c1b50001291e0d98000948b06c40004a43835e0002520c0b1000928fe0578004947b02b40024a3b8156001251cc0a9000928de0488000946b023c0004a33811a0002518c067000928be0328004945b018c0024a2b80c20012514c05f0009289e02e8004944b016c0024a2380860002510c0410001287e01f8004943b00f40024a1b8076001250cc0210001285e002801f000d2856002801d000d284e002801b000d28460028019000d283e0028017000d283600080150005282e00080130005282600080110005281e000800f00052816000800d0005) (ReplayFast.packedGroup 6 0xf8465b4d059272084449b4bb5976a16c2578c5b701822bc262fc20d18bd2fde10685bd0aee317a5e8cac90092011260ac15b013230546084acb95962f42606cac91819306660c85c497f314dc29c8bf917ed2fa62d7834317d12ea65d485b096c72d8c2e24ae184e62b8410f82be9a0716bc1af862f16ad34062db8bd30c02060267fc0e50be6039a556caad0b7d2e5e5cb85b699fb2b440344cfb851e171267cc2910b8933de20185b499eb0ffc2da4cf3880216d2678c3fd0b6933be0f585bc95b72b6c2a64ced8a3e170256fcadf057933ae04185ae99d30d742d74ce786be16ba672c43f0b6d338e21d85b699c313642df4cdf899216f266ec4cb0b79336e25085b899b308fc2e04cd79596024a66ac1ed0b79334e0f885bc99a307bc2de4ccf95a60f12666cac90089332e03f85ae999302042d74cc7839216e2662cac70045330e07985b299832b4c0594cbf81de16ca65ec24f0b8532ee12985c2997309442e14cb795960e8a65ac1510b6932ce0a985b495af2b5c0d64cb182aa16d2657c2550b8532b629085c09957148c2e04ca9893216e2653c5250b81329624d85b899472b7c2d04ca1893e16e264fc1cb0b75327626e85be9937135c2df4c998ace171264bc56b0b8932562b185c4992711042db4c918a361702647c5690b8932362b285c499170a2c2e24c89830616da643c37f0b613216564830699070e0c2d84c8186f216c263fc3810b6131f61bd85b098f70df42d84c79887a16da624c4390b6d2bde57082be96632cc457b87450e8e2c046248af70e8a1cec39e838d0b6131262d7872b0e5e1c6c6248c778dfe01cc3804af78e562bda63ac91717ca2462615c5c50b160fa46154c738b5e112c1898b6498e316cc06480a115d12ebe2d782eb175d31be2d9809f01f62e2a636c22b157d31ae57082be98d3094c2e14c45988a1aa257bcaf70e652e6e5cd89c698cf2e6c4e24ae395c61b5261bcc370dc931962de846f09f2131a631c49d0b71318609c85f90279317e2de820f042a16e423784cc98bb234c0eb88d498b72034206880e98b3245c275891898af212c582884898ab206c40e880d101e200430887f898a70fec2da4c5183f617b41004c4f84ee16ea626c0f50b65312e27384e30ba12d865b085c49607081410e820096eb16d41928b74965709d405d8256960b2c1422e85b0960b16dc0d385b508c216c2578c5b7031a2f4a57fc2210b622bf6192837897672ecc2e24b0781822f4a593c5b914f229f424c4b2983e613ac2de4aef839e16ea575cac705bd2bee2da83b108120ffa57ac8d303b62352623cc4715ea2bec5758b330ed62bbc5948b27160e2bf457f8af10e961d345828b2b0e021bfc39e873b0da21b4c03c834d0b5d2cae36c86ed16561c0439e86e306d216c2595c6fb0dd21be438787230e561cd2593cb270e122cac580871e96532cac5808b290e461cdc583874c95eb30ec3ca4c478f4e1e946238af50f2d311e599876716762d0c57ccc3b0f252cce5998af915ee1cdc6238b290e492be63a48af70e561cca57bcc470e421c7c5828c49964a1c12623cb25164e1c2a592cb25188e312457b8af9188a2c0a624cae30dad311e61b86e6988b16ec2d986a700721a92621c85715ae2162620c89115aa224a60fc5b112862ed44a24c3f987e307c2e089990a96265a61fc5b9132e09944cc4c1f932e2fc44cc4b9b9736270c60f89c0973717045cd89c3184e27025cdcb9b0b892c864f18adf13c930f64f58ae113d92ca6593870f165230dc57f86ea964f2c9c61e8ae3164130f661b86e895c71b4457185af00aa1b4a61dc7890f16031c2e14c39901a05b44074c378dc22bcc3714c358e761cf41ce8397158928e62d980ed147203c2619c30d07f130c619d833d158130be2e085210c8e148a616c4c50b7930ae2e285630c9a15aa614c1570b69309e1508c25983e1702611c28d0b89308606183cb0b6d307e2bd82a50b8930762d8837d1502306e1c38ac4983315dc283856c982f0d8c2d74c158bd604ea609c0bb013203ec0744c1182b6026409e4c0f854e057c09c4c0d82220112605c237046a2afa604c25904be173a603c5bb03a22ed42d84c05894a12ac5624a818b620df45408378980705f40c286130889300626385bc97ff14742e04bfd82ba2b0a5fdc05301012fe61cc839b0ba12fde29e85390a6e14ec5628393072a17425fac9810a7e260a5f9c1370bce04ea5f8c25d0b852fbe12785c296a72d4c1274bed96a62f325f5c80d02ca203a5f4c30b06b92e6e4e089c3173615fc2de4be78b6e11641f4843e97cb13cc2778ac497c717ec0794be1971a158a5efc7c30fb12f764068161101d2dee2da83b116f52f6e270863309b52f662e1822f04de2f325ebc4cd0b792f561388bcc97a705f42db4bd1874a0e8a5e7c5c3049a18741284bcd849a170a5e5c9ab15b626b25e4c60d02f92e3e2db81a3171d2f1e2b386410ad92f160ff861903f52bce57985b0978723c44804ad9929e2b644a84bb9939a2ee25e0c4050b692efe113828a977b16ec13a81cc977712ec0fd4add95ba275a5dccadd13a92e7e5cf85bc976f14e429b85d0976b14142df4bb38522182c1444ab58b722ac455a8498976316dc0bf860916f92ebe2d7844f067e0d7a554c5b915522aac24c4bad8b66092412180f2975706ec23985c0970b)) (q (ReplayFast.packedGroup 6 0x37ae2d88325172937a62e180c11bcf096c65e4de39bc616d26f2c5071931378e2c58cf6986f07645614dc380b2370a6dfc5b7034636fa580c80d081e203a599cb33160230da6f0cc3d005e2c8a6efc8b3118d28763de83d10f7d33ae6758a1d199137763de81030f7d2f6e5ed85be9bb713a418e8c9c9bb32d0c5984dd78fc61faa6eac80d0822203a54cccf31532314a544cbd7151230026e9c8f511f137464398bab10e9373e49b8d57127137364398b1310e9372e2c6832516ea2a646794cf78b6a102467b4dc98e7a1cec6e3c085010e2b0a6e2c90f1241370e0238ccc9b8321cc65988749b7f03345be4dbd84de32ba6ddc0371acd36e653c8a7118f936de5ac8c9c9b6b08340fe4db392f2261a6d8c3250b6136be06685b29b5b2ca45614dab9a36307c56e8d1d16862ee45984da994ee29f463e4da788162b126d2c7eb100135ae6b585c298c7318c3218ca0951b16fc2d88325193a2ab45468c869b47102c18f8cf29b432ffc54e8ca69b3f320c3198c7a94f7329453d8cda9b3b0b9c1c38c169b37170c0608d998b86096c5f74d978b620e1418e8c869b2b0a8c6454d9384b62caa6c8c5bd08de161c6004d899b12170a6c7c3211909363613482569b17170c0668bcc9b13033413a8bcc984b0abc6124d8794fa29ec6734d738b8235b46b94d6f9ade16d26c2c5bd0b0e31926c1c06b00de2afa659cb13036e16f2663c5b904c200b46634cb5996a17ec6594cf7876233da6adc1251ab5360607285f501d52f5605d8bd49aff022c04485ce9afb15dc2e28c270226308a575c2e115d535ee05e8abe95032a0463d8a7d1ad935e60d1818495170f241e38ac097f7009c5fd4cd7812e02d466b4a8395062a2c6434d778b82161c2378cec95970f1c5654d758b5e0c3c1c28b649ae717046538cab08d60eac5624ab199562ac45ff4d718a12142c5604d6f8636102c5e0cbc10c7a33ca6adc0711ab535b629d853d15892b9657285ae97c716cc5f18b6c9ab301bc6ac4d6b997a180c6574c6d845231b25fdc5af03262fea6b4c45508922e5a6b3c02700de02e46624d6599c611140928d6388b216d26b0c129024e2afa6afc455088e33926aec0fb01fe2b0a6adc1a3031a02dc0c24d598052033c6624d57843613e42de4d558a1e14445604b13962611c42dc4ae392be24ec5714d53923624aa6a8c8f71219353e47b89089a9b235c4754c5798ae230a6a5c8af1185310645788c89887310c6204b9b902620a261dc813105d343e68687fc9a2f1f9c3fe4b458fce200a596cb2d0fb12cf659e87b496831e6c3da4b47967a1eba68cc79b0f5d2c365868d1911b12c3662b8b0d1189315e62b8b4716822d1443d4c5798ae22c25a3cd15168e345c4204d159a2634544154d139a22344c40a4d119a1a34443ff4d0d9a1a343c3f44d0d965a34343ed4b2d966a2cb43e24b35967a2cd43d84b3d967a30ec3ce4ba789720c2456483e306422e9a590c59d05ed30fe2cd8318964b088c0df4b3396662c9261bcb330e5e30dc61f8742967b2ccc59e8b210e612f2e5e58b9a9a3f2f2c68f4d1b9a36347a6a4c97f1311351e4be89889a8b25944b94d4392ca25c26a0c93315d934fe48a89269a7b244c4934d3b922a249269cc913124934de47889029a6b233c4714d3391a22392698cb2f11752c2641a8b089a5f20dc5844d2d9016207a695c809103d34a640588209a4f1f843f94c47988e1f42692cc470f9d2c963978b3c96672ccc592870696671c0c38e4b4d93b62d32598c9d916992cee4ed89de968727644ef4d239a461ee257ccd230f6d311e6918c470f752cfe59f879e9a47348c57c8b4316762cc459987689a472cfc3d14d21967e1e825a6c9dd16992b764e78adc973726fc5cd4d1f937a2e6a633c9bb18cd34764dc8c66979726545e54d1b93262f2a622c9911889307e4c78c44963b263458e4aed92822bb258fc93f163d2b6649e8ad9183e252256ccad912a934664608b0d98ae22b2597c881165d2cde43f8b36967321f459c4c4190f22d0262bcb4518ae310443b8b0d110d3106620889498af227c4504b09908e2c225a5c84516952d264218b48988720fc5a34b459a2e2d14621883d18ae2132621cc4310b5345e4138d159022344e3fd8d118fca343e3eb8d0d8f822cb63d68b3598761e6259ec741186d30ee61f8c3b167a2cd43b0873f165930ee61d878c987f1cb4590c7030e312c8e34b8b22987b1a545914b4d969a30f459089e8987b30f44f84b4d969a30fc59089e6987f30f44f74bcb979626a461f899e97972f2c4d94c45988a269c61f899c988b2f2c4d84b1d963a269461f899a963b2f2c4d74aed95da307c4a64aed95b2256258fcb1f183e252a58fcad912ad2b8e5718c1f128d2b8e56c8952965f2cbc5718b0d111d2b8e620889c965f227c4544b37966e2cbc586888c965f310444d4b37913e229a59ccb39166e2c344454b379882226259cc89f11492d065a08b39161a222259ccc41112d2d0644f88a296132c245a08c5710a92d06621886296972d2c5a08c5710a52d06621886096932d245a08c5710a12d06621885e968f2d1c5a08c57109d2d06621885c967f2cfc5a08b310eca2ce259fcc3b0f2130de61b8b3f166e2cbc3b14c3798761e3a591cb23186e2b8c58f8aed163a3112685c22d0a1a1702684c9a1189e268a683c511074e) (ReplayFast.packedGroup 6 0x170a760cec10ca23afa763c7bd07a61efa762cbdd102d3b0e14d8ade9d83130c2608c909d7f130c2608bfe9d7b098c5f885b8986f234c46a8af5186d3aee2bb8e329b7b170c6de85ff17b13ae656a8ac49d6f2b946744ba38b8609840608bee969f16ec5a78ba29d6b057c0ac85ce9d67234c60288d4996f0ecc65b4eb18b8a3a3464a4c178b5e305c3148d749d5f20ec0cb88389a47348c3d587b295d70d145754ead83be36d2755cc910ca22ffa754c38f07222b12753c053032604d4752c6070265358e1928dd497632c140c28bb1021a358a751c3251bf536f61178dbc9d431704676864519553a7e2d980bb15d13a761a3834915813a6e08080fd0b9d32161858c84993716fc64d864b19c13a665618bfd00a228a65148e59144a33f274bc0cd03092dfe47e8987121e25e44908e671c892f262db8bc916fd3a5610885b89af304346bc4e9388b20cfc6434e918b7e12dc5b84e8f976a07fa746c4bb0b7d3a2e2db818b00e22f4a744c2090401305e2d7830f070a305a743c2310466398a742c13b0bd604f2694c80d02d2203a668c5bd19a217ac6694d2d9a5a34a4406880f100a1fe430887f6965f17042bc8bfe9a8b339c5428ce89673046c0c24e2591a6235462e84a90b7129f653e8a7718fd300e6018ce295db2bb47124d4395da350a5a4cb4916712be657c87ca9a47348c3e64e259c4a35126e6ce2512dd2cde59b8dcd165e22f2741cb3711713a0659b88b6963f24c458f4e6380ea398a73fc3410b6139f61a585b09cc329747304e159c2a170273dc18b00e203346bc4e7189ee39c2710c0c91c4137966f285c49b97372c2da4bd597aa170a6afcd5f0b6d35a66b485b69cf316bc1068b6a99bf337c2de4dfd80da37f2631cc630b71309e613855518452c6e5728b1a968334845a04cf199e216d2647c58d191d39de1188233157d39d62e28c0b191539ce0c38c089ce30c4c7364e6f8aee1712736c46f0b0e133a735c46f0b7139a62e284af0b123792733c92f163d398673085c09ccb032c662c0371989398e03b8abe9cc335b41d58cec9cbf0e9c65b4e5d8a7611dc2974d059a0a350a513cb35165a2f7c6ee87a89ca7394c2df8c590b79344e68985b2944b2894513813895b32474713ce27125a2b6272dc38d0b6132d665a85b49cb328b45188138945328a451781389caf11642224e5587ce0f945604e53922e07d448c4e51942a284c6e485af1c2e16c2727c4590b61328e2c18ca29bc30c942df4d539aa63782721c5b3019a390a726ca51158528ae09a8a2b0275392e2da87f718b62e06400881697d72fac5c085ce97fb056c5fe4e498b5e00b40c98cca97f716bc10685af00de2fea6eac5b51bf62a645464c55903a31543fb88009833162460c4b01960237545624e479242261c4978979163e3916712896c9c8709d45744b13889a151c6514cb399662c4c2dc4e4188b2314a71ece3d0b8138fe225831319d12b9602a8ae49c7b33b431c8ca69c770fa42c5856e9c7315e42b74e37812e064c09a4e35833204d2700c5c1158235547004e338a0e16242b74ab38a0e16245c6856e94f708340f181fc99b7336c53d8ab3158938c62c58c949c5f1ef43df810902162b0a60dc385183538b62d88c7b0c6231fa51dc135147604e25dfc5c5053a2efa689c0390b752b8e3958b329a832d446da4dab854633ba59fc4f509fe1742591cb230f5616cc3cb8ddd167e1ecc3e34d099a1236aa682cd051a8137866f08d0515c52c766848b1c95b3341456c4d2196463482621cdcd18852ce66e68b389b832c8c6e08d13105d2cde6e68b369a6337346984af996462be2715cb23167d2cf66e08b231679348e5918d2298af37045918dcd18ad343e5918dc11a1d34465918dc11a212c366e08b231b9a2c344754b479b822c8c5a34d159646370468a4e299b822c8c6898828965b2c8c6e08b2c966b2c8c6e08b3496672c8c6e08b329a1b2c8c6e08d0d1005349e6928d269a37342468d4bcb9a122f2a68fcd091a3d31166848c44983f342460f4d459bc235126a1cde11a852c7e6828b1e95db341449a8aec9c4f37844b04e259bc2258a5d5c4ff19452c4e5898bab0b79388e06980d5157d33765ee881a99bf337c3218cdc9c4309c40518ae89bcb15dc6f24e1f949e2b0a70ec5c304ea033c5e64e1b8b8a0fa42c68c949c3316dc0c58d009c2f1cf41c6873a98ef1bfc3808c77068216ba70ac5071ada32aa709ccbd0c3e32e2708c05300aa30026edcddb0b7d383e2d981a31c1b02946264e0b8b6e31e464983491731382645f85bb11be23846e7cc5d118e374645588b2987b236c46e8c5d1156352a702cadd1a3a2ee47024cf199e218fc6294c4780e2062c6804d25964634946238ddd0f51311e57c8c469bc3170c4ad8d0b12b92c8e3ae809d0ebd342668485c29b8337045918de10b5e0bb461e4dc18b7230f40188b229b9b37342de8dc11ba216e2682c939126e381c6828dcf0b71381e6f685ae9c0b27845a64e0380e236d26fec0bf1bf938062348bfe9bff2acc5558ce09b47368c2da4dfd804e3312534ca6914ce32026fdcc8714e632026fcc5af070e0b9c6ce862d19cd37de1c4838b0ba136766ce85ae9beb16c41c2831b190d37ce0128033198937c613882569bdf16bc22982eb17112fc62a58bf10b8137b66f68501042e16e26f6c4fd0b79))) (q (q (ReplayFast.packedGroup 6 0x1fac5a28f6a9a6f310479688bf1a952cde3f18d111e0e3c947144f1b94da3952642c343190930e6406880f18723c6a5a5cb4b130934be6978b369dbb3b7459b4d319a5e34c259dcedd1a612b7656e8b3a96872b745a14f279e4e34da7c9cf2711fd3cae79388fc95f32be47954d239a463caa76fc8331dbd3ca63e48f289acb3c346b24c01980216f27a1cf430b5d3b0676085c098873b342e14e939d2616c2730ca611cc137c611280bb04b637c273dc10d1cf53c8e68582389ecb3d942db4d919b2216f278acf150b5d388671085b295970f9428583b315952c666898b189ef73dec7914b9b9736310a6c2c20d1b0937261d98e409ee71cf439d8f731b913e460ef820d03f939062da83251c813e3e14f8c8a9f1b16bc5fc8d6d061e3c527c5c4591bf5328e27d8ca29da702dc7694e299c52310a7c4c8cb11bd381668289211c093b1640b8c3a9ef73dec7624eaf920a242a5cccb991d7537066e08eae9c7f38fc2d74cf58b6a0ecc1eb8cf4969316dc0c48b489beb16c419285911bea321c6fd8d6d1dd214d41d8847718353e1e5358ac0983b08345a881fc990716c460d8c8318393e164878d0512423e0e7338f8192ea17044b38bf51b653dfe5ef8b449737343c5ee8b9a944f307c58e8a269efb03a42f180e696472c8c7944f2d91ba3cb27b2c33f08b23d927bdcf75102d28c65188d5c9bb325a460f89771796261456e8dd89ef335bc67b8ac495f718c457d4f7795a630da7bacc5b0ff133a66748c429ee72b547544d819b0203ac04e8bfe98af30d462b4f71830e0612674cf57173529e653c8ce89edf16cc3d58ddd1a213db64638f609c9f393c73e807118913dae7918bdd102d3da60b48cc09ecf20c476f4f6587aa112c6724e4d943e39327b1c7c71e513d8646d8f2c9ebf047c0908abe95af068456b4ccf876214f41d58409199d3d766828e671b65342646f8d391e4e341447e8d47121e34227adc1370be604e27accbdf0fd93d5e5ef8d169773234c46a8e25094e17426eccdd9163a319e6338bb89eab242c7a9c8db1e5a23e27a8c8d303b2235261ecc3d1e5930062bb8c009e9f3cc456a8b009e471fb47914d099c8e3422791c7f71c9620047914f4d905a3aba7a5c7150b5e16c43958e171a1d38167338d471c8a25e44c38c1f1c093b0e0ca8ec29a2b34546214db39a8e39146d98d089a9b260429f898298af315c5868d4d1e9331744554cfb852e33ea7a3cd4b1a99337e2748cde99b333642e04ef38b8a077c7794f458a82150c2e84f4385ca0e1c6814f41976a314279fc47717b53cf660d8d029e7711bc6164c8587ce321253cca7916c93ce66f681fc990b0c8c6424f37867e16c26c8c3131b213cd627b846f1949289e5e58c67144d3aee2578eba987b22fc2dd88b5118e30f2600c46f180138562e08a5d14c20eac70a4f338b8211b47844f31901a3c444074c838c66320a6cac5c503be3652797cad11589336604d8cd8961312bc2df4f198b6e061c0ce8c88944f2b745dc8dd898ef0c942c88c9a9a3b34745dc4cd9984a15dc66c4f0f9e1e31dc5134f179e2e3c645844d099e3234226a6cf171a99370663b8f0f1b8134de78b8d3697873c5c5e14b3d98ee2cf262bcc771e1e315a687cc771e1e343a688cc771e1e34425a3cc77168d345663b8f0f1a2938a663b8f0f1c512cb663b8f0f16592cce63b8b3297bf3c3c5ef4d0d9e1e31dc6864d279e1e349a692cf0f1a4a1f843fa4add9e322b725dccf1917713cb678b88ec9e573c3c3ef4f299e1e1f72793cf1711dd364627b8d9099f3171467c860f1915369e2048da6998f16e41078cc6961b3c3c78b8c77117e2c32702cf191a3e3812792cbdd0fed3c8e40c87e31a2d3c862bb80530b793c7e1d38b2e9e3b3c3c63b8b471bba2f7a78dc1670b9d30ee61d8eae9e3316fc4e4859313953c5e4738f1711ce16fc25988e89e2f16f40f188e898ab201c62a4f1596ca18ac5ab4f13867e16c2788c16b02d22b0a787c7d31e1a1f5266ec5b50ff2201466e4f0d823a16dc1f581150b692efe2e281df177d2d2e4bb891d16953c2e72289789e13170429d8ca69af703146bd4f079736310a782cbfd1586014409e4f038b8214ec71e4b818fc62f743f58b809e033af465c4eff83d207ea77ec5bb04ea327a77dcded04012cd663b85b10e56385c59a4c2997fa30a2571cae318ef31dc2d84ec58fda20047624ef99bda2d9277bce8111953bd62de84f7062630b2779c29d044e2efc3078cf89de32b9409a4db187b60f745604b83976a2e0c6d885be9ddf170c1138d9a9ddb098465c4d79819a35e2775c491092633a2774c5310c9214ca773c09d01362ffa772c21d040e07fa771c0c5017a2d6a617c3a9185d3b862db81890b6e046c5834b7f9d5e205c4164a3f947e2b0a5a5ce2712d12d260868c88945b33bc5168cd29d5f3abc5a44b099d5e34b44038b09103634c44188d3516962f0c7408d391196341446f8d4711de2dfc6844c439d5e310a76fceaf169534be7578d2e9dbb3abc5844c579d5e315a586ceaf16193b6e2b88df69db301c42d74aa185322b7a558cea115622a845624ed78b86089465dc25b19753b566898ae89da706246bc4ed18b5e13dc1758ce89d9f17142be84af19313b3613a8bce9d9723347044ec998b2241a6ebc81b18aa316c6eb4ebf984a15e409a4d0b9a16) (ReplayFast.packedGroup 6 0x35545888c990b1216fa6c3c5970b322ad455585bb0b5e13dc2e0846f0b66170c05d82751dda2f3465c8d0b17e2329c7c68d8705ce32a25d9c5c304622f5271ec55d0b5e2aac55a85b30b32165c79b85af09ee170423785c3017616ec13a8cb917e2329c2d88fbd1f192aae2d985c30176310c2dd4f759a223dd2714c7f91c512ad62d985c3017615dc2e08c430b7532462a8854f0a69347e68f8d1d1685381e10a8e069c6317141f48e309e4b3c341ef8f5a9c333c3470c4dc181fe00d45f14eb183be3ac25efcae31a421ecc7b18d1917be2d143f18d111b823c9461d4b91976a365a79ece7d00e22e5a631cd291ee536de2df8a991b6d3cce0668cb89d4b02747524cb796d232da5f4cbe904ea02ec5e74c6b843e0ad46354fd995ce2dd2651cb0b193d3f3e5828fce999316bc0c98cc8974b2f0c69c4be997d209d47764af59416283457a4d459bf62a3257ac2371c392fa62d885bf17d22bd42d7844f0b7213dc2e0854908de0bac654833f1b0e35145d78ba519463f646858f3318c6160479e8f3f09462e427ecc2751fb12e462c78df697d316e457a85af09ee113c175833f175e2e942e0854908de32a45f48275095e12cc32584ad172217145458c911e7a2ad45558e3d1a162ecc6c58b5f1e8631e27e6c0bb1aba03e257ac5c1174a16fc60c8af5046e3f346dd8b5a9f9b2bd47e685b5046a08dc6c18ee51f2217042dc85491a1609d462881fd176a087c10982151b0a2a042d84d859b0a044c68585c10b7211bc6be8e110176064c7d88cb89f9b08d411b8d831a163f342d885bf0b8216e42a48c5103fa2ed410a8c2f1bb52bd613a80bb17993d466c181fc9f473d847d18f5115ea3cc47834ba5974a171432085bf1cd2170405d8c429d4b065c7524f4386e20dac6704c7798ee16fa5d2cba50b61356675e8cae974b2e9468582271ab209d47768f429e7f16fc5ac8f3f15892e4625f84bd17213d0e2d7844f067e3d0c2e085b90a9211bc27b82eb1da2318c60b8baf19523cf45c28f3307120e2c55484a30b022ae425f85d115762f6a6accba5046e08d46c18d59174a08dc64d8b5b006e359a64dcba51a16089c2e085b90a9211bc6318235046e360c7c88ee50b7e09d462881fd176a087c10a8c9b150235f462f8e1116b20ba45938ca914ee38d45798c0d1b76302a6accd5916b92a0608985c10b7211bc2df8d7d150218dc6164d7d822630942c38d7d05663f2a617c4ad0b7211bc2a4845915960c945aa8e9d14d230bc57e4c9b8b8216e42a4846f18c616fc2da84590b222b2c1928ddb193612b45aa8b0b153e29a46028afd194a2a946794e558b6a39547204fdb864a16d254fc42d1b923a725d2c27501762f32799c5c11ada32ac7998ba49e7b16bc2278f3c94532ff45148ac29c6b31fc31b8c7c991f17141f48c8e992332442e04e05820e04142e74f559c4e3d5448e4ecb91663b2c4668f2b1a66243c7938d3f1c093a967528e34983317142578c1899230ea46488a9f079d3f6605d8bcc9faf173c75a819102712b8615d81ab15c128f651e813296e32ed47e98b711d393f56227833f172d3f4e5da8dd49fa30f7c75d4cbb817632ea7e2c0cf1f893f3e5738ae899f708bc67d4a859bba3d8a53ec98b183d2f460908bd098c717041d4853d195936a66d48ca8980b12b42dc832508b22d5474e82e315fa3f245418a6d15de30146314a4d95062b126edc5bf0b221704565832508b22dc474e8dda985f29b46524ddb8b7e0c946fd85910b82376c6174fcd846e3f345ad4a4b949629345774c2d8c9617042dc854917fe38f461683a515ca2d5456382e3157e32946548ccd14da2bcc63f8a7d150a35b2540c4ad0b8216e42a48bff1c7a0e945aa8e9d05c632946548a6d15013f3601b8d669f9702ec65c8c0901c205645f94a29809e28a27e1c2371f8530be6b68c2f15193f266898c809ddb02ec7764fc796162bba603ca4b149a301a595c26116552bf622c8afc9c3b09d470e8bcd1f8b032455f4d59806e35627e1cd8316b93f0625785be9927338c31b8c929f7f205c76f4f11881e3ae47884dc98b6a16446e44b3194ba0eac5984fbd8b5e0b9c1c38ce69c7f16bc1a28e3e97832f042da4fbb864a33ca7dcc2e719cd313e62785c29deb192c77a4fb791be3c9a7a5c7150b5e16c43958f4b1c2e3ed67838c5b166d2e4e5c98a9316e93c6e59b8d0f18b63c1a552caa51e3539ae7358ca49f67089c6cc4ad1986e2b447594f6d8b7622fc62e8f6c969b0fa464c4cd98aee3362580cf0716022b3c7984add95ba2d32760cfa51ad936162c38d8518be0fdc7604ee1846e08d47704cdf8b0e337a7bacc3b1eea37027d8c2591d7a3ad4773813c9dc316dc7318ee099bf0c4466f4b1f923a2c7a5c7c5b71cc62e3a7d7c5450a6e329a5a4c5b703462d227d6ce83119533fe0158cfe9f57247c58f4f779eee3aca7d4c19b15413e9e2c48b5f1741336e75e826104b6329c5ff8a9d19b53e9618784e9099d3e0e6828f829f4722fc2dd88b51a6e231c4558c5d1ec13e861d38ea096630f546d383f896872d0c5984f9f9cc63b4a725ce4b1e993e7639e8ea90e7538fe2d784f705c238fa7cdcb331a313e6646f8f2a9f2f24146a74b6196b62d825d0c1df17413326016820f19913e561518053027135fe39e8d7f0e7533ee1588cfa9ed722ac69b4b458fc6)) (q (ReplayFast.packedGroup 6 0x2ba251acca70c7632b273cce7907be17142e18237046a398a73cce7900e216ba666cd0f17ba30ea73ccd0b1bd217040bc807700ea16c42e18c0b0b8a15e42c48c97193210a473c8385070e333465c85bb04ea16ca73cc07500ee302c2e28d0b1bd217042bc8e791d0e05e40b98e7d146a3c942c485c10af2342c5238cd304963af470a8ed50a76320c6898c9f17223a7c2d8853b1ada149c64182f31a0e2e3274fc52d0a6a2b9c29d8e9f19053b5675e85c1194e14bc1308ae70b7211ac76a8c8299a732e42dd82750b6528d67318a351b3e344c6694ccd9d7a09846b985b89b3f367c2d84f2589aa134c6434d879b0e2462544c1d303aa3a626f4c0751bd201dc63685c298cb37745ef4c7b9e2a104c63d4c5f870e0b9c6734c79861a3c526c7c4b91b1d376e2d980ff1bb538265738e938b6a0fa47204f3f94c6297c53285bf0b223cfa6f0c5b1176a37847494f1d8f5616cc2d787151c2e3c72765c8bf119634cc47a8bc30b7622ac2dc88b31d96382446389171232394c79584f318f2382e47c8f771ec12b3e2e180cd188531ae0d2827318d53cbe2578a7b0b792e2e2d98c4d0bca2e2a50eca1d1e5e38ba623c11b188d395e1f48e5698eb31d45678dac96bf329c75e8b5e9477014c51d4da985523a6a597c549165d355e6ab8e7d1da5355e6ab842f0b6a16fc2d8833f06920d1c6e485af0b762b0423c8dbb1b5216f463b8bb51ef62bd45ad4c2b846e2d6a6abc0c10b8a355c2e0825b16a630ac73e8ed2985710dc2da8c2b1c6216c473e85bd067e29ec2d74d578312355c0608e0b18be16f2705c5c50a0e105c73e8433086e30ac25a85b51c1604340c24c5f8b8a355c7468e7d0b620cfc6da85ae9aaf17142838e7d086e38c476985b49cf310d42158c969db33b6473c4f8392ce244469f8f431f053f6e2d88b0503463f6c6404b2f965e17027d7cae71c853e5e7138f97123d33f65228cee98a72b9c0528c529cb7396c67e4b3983122ce2537c5c304662f3266dc19702de2e5a706c5b304e238327c7cf8f0b8938ce7198cdb0b6229bc11b82351b06089c2e0846f1a1615dc7d78287050a3ab47a881fb1aae317c6328bb515122b947928ac9199a2bcc2df8b6f09ce11e45788b990b32165c2468c4b091e115461f8b1b088e38f258dcb1b1bee0d446434f25846e08d455f85bb1b7616ca537ce330b76336c5368a6f050a0a1c11b82351b062b1c6058f25199a2bcc11385c108de342c2bb8faf03fa07ec772821318be16fc5da8c8118fe38ec5518abd1896165c5784f25958e302c7198237046a360c11385c10aee0a14572804b18ca07f2719c4af0b7d336e1428237046a360c11385c11a1607f46ab820d08de15dc5448c5f19b616ec71982750b6538ce65c80bb0b6538ee1428287046e08d46c18ccd15e2089c2e0857704fe342c71d85b50b7e16cc71985bb01763c9413a821f1d6a04fc0a18101189934360cb844b17a52be657c87bd1a4638ac3cb86050f7d2c5e2dc8031162d3dd67ba8bde965b2cb46864a5394a632da5fbcb2d17ed3e8e7d185ba9c3b38742e14b3194ca2cc26c2cd850b8137066e085b2997732ec2e14bf397e616ca799cf330b852bd657a85c299f733ec2e24afd95fa16c27eacfd50b6d3bb677685c29f5308647d44ba1974217127d7cfaf0b81337e66f85bc992f171464b864f19192f1e5e385c499472ed46514e359c6a16c2788c4111e21324e64985b6990b12c46424dad9b5a245a52aca5514b217142c48be09f9716dc1ef844b192530b661285791e4238da657c5c3179a17fc6574c0d8b82141c2bc8d72964f2b4c63a4edb8ae63b6a64dcc9f15d2291c51a8e62957735b46564ab99bf62b1251fcc4d143628fa554c2271b253e1e6368d9295272a4c7c34e0b83462c1470585b09983056c07d8cc0970b16f40298ea719de32cc7734dad9232394c6d64c17843e0802768c3df0af2325a74fcd131d3d376e01a8b6c985f37e45624f1f8b8232cc78f4aeb95d6344c669ce430b7539360898eb50275286e6268a1b15d13f3e7e78cbf8bfa32fa647cc8f0b8928b65168e4d19a530a661485b4991f323c3298e1a9f630f7c6bec57919312a066128b4d8b8a162c5a64d85875a15e46554c79922234fc6828d471a362b7468e8c1f130e25e47228e671e873abc4914b5f817632e2588cc250546325a65ec5c31d7a32f25c8cb910b7d339e6818b5719ce2b947038cee9477046c1518a3a9b0f13b427885d09b5301c47c84db998b223d25fbcd0d1e992a3e48f8e269c730f7c71c4aad955a2a3a54ec03717c533fe67f8ac2965f0eb45974d819d7a36025f9c0fb013e313265dc275197528a62d980bb04ea37025fec19317fa28a404c8bf2950b34842d987ab0f662a126ebc7eb19ba201c6eb4f7b83f6314473f85ae9d2b13e474a4d0d95c634843d98f630fda34347bd8bde97ff08cc1188d829a3f307c68f4bf185d615241e74dcb8b6a11646e54fa589ee3e926c0c0ff0056360271ece3d0b7d2ad62e180bb04d62aae12c8cb89c7b38f455585c1156a16cc2e180bb0c8216642cb85bb04ea36ec7768e690b62170c13a8bcd1a1617042378cb917e2329c5ff8a9d095e2bd46058285046a0a1c6c18d411ea231447d784f917ee31945da8c4b16b22b9422a8ccd15e636e46d44e3d9556170455a86410b5e38f46c38343068a) (q (ReplayFast.packedGroup 6 0x3bec5d74a2b96aa3e926a5ce8d0b893cb679688bf1a95323e2e284b9191d33262d780491991363e2c48fb099c30c946704adf855206541058ade9d9b02ec7664aef832630426cccc6d1b31303e0298c0e980f17041d38d7695d3103c0b085b4997f32fc5744c9f8486327a50fc8bf0b7634cc69a8f491d01327e1238c9e955709a45554cbb99761702623cc470b6d3eee2c68fba96a702ec5a9825b0a0e1702653cdd71ecd3ae670381fc9537099c13685ce956317045588a9b1d72329a544cdf91471291e52385b29e033c042e14d758b5e170427b846f1aea3ef46d08ac4964f2c9c6d64d879b0e245a71cc5071c713da607d80991ed12db61068f509a6734cc45f88ca9f0b170c13a8bcc9a332b8c68c4b3188960c4c2c38b309a133a0469a88cb178634227c4c5c108d614ec51a4e998f663d8a5a2c5b9041e3d4278ecf670236208a51aca350b8138960ce81a50b9d3aae75585c09db7201440d4a1d9bd216fa6cfcd9f0b853b1e7638a1c9b3f302c6c44c4f9d0e3ba251cca390b5d39763f18bdd1a293af61898366950b11442cb8baa992332442e14c658f5616cc3cb8c6498f3306c63c4f21984a3c846774c9184ea3bb2523c09f01f62e2a626c103189928e6606838518f137a62d98de91b1216ea63cc44b18f13ba62e1826f17993ebe2da8459064a2a6273cc0871995374e62c8dd296c32d842e24cd78142335a6f4c5c31bd208d411b8e629c87344c5738e4298f7037c3cb4de98b62170c6f485c102e639f42e28c7b085201c42d785890b7639e429d853d1906344c7d78c7b085201c42d78e7d1bd217042e18e790a7614f46418d131dd230940b981790b6610c42dd82751cd228e46898a4718e2398a51cca3919213ebe7d78e929cf3171463d8ee9184a170c0bc85b31cfa05cc0bb8de90b82342c73c84310852166474380710b5e16ec13a872b166616c45428e6911ea16f42c489b513161f8c0b78ebd1c8214bc5858e5d15a6313c6cf8edb1c4a3c745a28c91006a36b474c8a151dda22fc693872b1666348469187ef1a5a2a146eb8edf1a5e34d45e188ab1d023e247958d3b1f0939762e185c518f63a1c685858902de39f40b9817702f237a473c85b300e2170421884290b5e16ec7748ebd0a5e2c2c72e85b11c82309413a8e690b7a306c6418d131f8e327c51c8b6d1512287c0fc8e990b72301c5774c9182f205cc6484c4f8b7609d40bc81731a26324664f8c7103f2398c5228aee9d7b30942e1827519723af42d78419085210d421885b115ce32446278c4d1b3e363c60d8ad514562c3c77685b899232b9c2e1827519723af42d78599083210a42d885c1192211dc7218c4d1a26367c6418edb152a2a5c77680d7195a2b6c2dc8ebf092a125c75b4a2b813a28ac51f813a9b1f2b9c2e18ebd0b5e17041d78a95195a3bb406b85b91d7e11a45728d8f1dd62bac5604ee98b8605e42d98e7d02e637a42e08d0b18f610c421485c50b2e166474380710b5e16ec13a8cb91d7a16242d88c991dd237a42e08c7b0862170c2e28e690b7a39f40b981791a1616cc21480710b5e16ec2c48c991d1a2c0c13a85b1195614ec29e8527190639046898a3916da31c464d8e63043e29145238aef054e36a2655c5c51a1631ec21885c31d0e162464c8e8d02f216cc73e817302ee37a42e0842900e216bc2dd827519723af473485bd0b62329c6558cb3013a286c6278e090b8a31ec2e1817302ee05e46f485c11a1639e42d984311d0e16ec13a8e690b7a16240b78d13189e28e45b68c9b15ce07dc2978cd11f8e294450f8f04943716c46cf8a1b070e0e1457e8aff1d11286e2d88d9f070e0e1450d8b95176a3a22774cee90a7614f45fc8c831e4a344c2968ae715d13ba629a8cab1dd211dc7928a9518353a262698e890a5e16e454a8eb988d62b1250dcaf309aa14bc5738a9514363ae46144c7b9cf21f8c693872b1666348469187ef1a5a31ec45585c50b6201c45428dd71a62170c7438de90b8230645fa8975136a262c68589671daa171463d85c31cf21f8c693872b1666348469187ef1a5a22ac0388a851bae34c46f485c11d0e30644da898b1de20fa42da87f917023b7c7408abb125228b2778c5c51cfa16c463d85b90b8616cc45f8e790fc6349c3958b331a42348c3f78d2d115601c438a85af1c2e2a146eb8d311bd217047438c1911ea16245fa8975136a262c68589671de2295464a8929168a12e476f8e81119634cc5e18d1718f622ac73c87e30e562ccc6908d230fde16c403887150b5e385c5428dd71de22d1476f8e810b863a1c4948de90b82349c6968d3118322fd44ba89b5131616cc4b3844f0f2e37744828ecb0f562f7a68bcd170f562a2c3cb8ddd17be24147654d178b8a17042b88573117e16ec4da8e57088a16d43fc845b08aa2f7468b8bb91876237c4598f2b118e3e0a76acc9707d216d43fc892917ba2e0476f8e81120a3b2c61d8f1d1a2d2aee5ee85b10e5630ec78e8d16945b17045fa897512ce24147654f839ea63e0a63dc5b30b8616ec13a8eec9de31cac78e85b09f0b259c49489051f0928ce1798ac09e6b3cd42dc4c0782ee39f40b78a451496301c7318d1314663bc463d4aef993e2bbc5b681f714592bde15a827b15ed3bae2e08f151dd60e1c1c28aba9f1316ec45f8c371f11334e2d8838b0a06321a627cd13189e) (ReplayFast.packedGroup 6 0x2d6c55485c11dea16c41b68c73195e08d45b64b9d9806107c411872b15b61eac3d98def07aa3bac7b38edd143e23d45e185bd0b8616ec45f8d1707be26dc3fc85b508362c142258d130b7e241477985c112ce377405d8b9d145231bc0818dad17e234e43cb8f9b1eb220047788fad1b9e243c4908d431252399c4c58f809a2f16e464885ba9acf344c6b38d1716c930ce6198ac496af3d847c94bab8896165c2ba8baa98072c1468985c30b7609d42d884590b6a31c43958adb0f561ecc6f78eeb0ff20db431b898b180626dc2e288bf16ae24142df8d25159a34b46ee8c91197e02ec5ce8b2114523b3461488ab013e32e46d68967046a34c406f87971f363d646998801143e3bdc7e7842910463bc44598e891a7224a46828f811cce24844878dcf11e623d40ef84f716da31ca7e7c8bf0b76300c2e28c91115616c422c872b15b61eac3d98def1dd6344c58285c3173a09d405d8cb901be1e5c7cd8ddd1eb234cc77b8d25159a34b46988a1f0ff2200406d8c29046a3b344b385b5197e027c2df8a291b5a2c84638836d0c6e262c4db890508963f3c2128a2d11663a244948d391a0a3e047338921121e373c47988f503be2db46814fcf9f9e338c6b28e969bb7360c7c84fcf9cfa37a46714c03917e16ec5ab89050b7e1cac3d58adb0f6637bc582844b1a26170c4c582751806109c2118429104624a42d8845906ee0dd45d385b518e2324405d8fcf1bb630a47668c6f1156162478085c112ce36b42bc8e5f1c7a3a4470a85bd11ea2b045688ac705e6391c5a88a39136a083411a8f509807300c22c85b0980716ec2e1827516ae16fc5828d130b6a31c46018a6b0b12170c5ca8421195e2f3c7808bed0b8215e471c8ed11d762acc74685b1046a16f45488b6d08b611547508a890a6e14e459f8eb91b0616ba601cb051a2616ec2df85c304ea112c05d8b9d0b123c4c6718de9179e32e42e080db1da204946014ecb9f5a373a782c8b31e09345e1b685b09c8f1eac6928acd1a5a2cec69a8bc31a7234142da8eeb16ee3d9c4ba8ef717ea391a5c0cf59170132567ac8f7e96af16e464885ba94e729cc5ab4b1984ea3bb2559c57915652c860528279197d2c5e7288c369a07112c1898d031e2a299c5388b1705e22c8458c4f059c223c126b5c5c31ea208ac6b54a2d90463bc26f3c5c3044e379a75eca7314e23af258ecd051dee391e6a38f991c8d2fc61d68bf096af29c45ab4ed18b8a141c7684c6798ce262c58e4e5f8a16397a5cec0bb17392aee52e8a6114ca2a5a68fc825143a208a795c5af0e2a385c59e4ce98b6a1fe45ee8ce89e8724847a18e531c15373e7cc8dcf1e55391e4878e471a3d2e064008ef197ba2dfa50dc7e314353db67b68f6a9b57014c6d54ed58b86282c50380bd1b3130665ae87e31bad30a62e18275195d32f64598cbc9d7b112c75e4c7998f216ba792c8b518812df6582845916f928f61078f509d4711647514a41948228f25cac0d10b65300627b8c009d673acc2dc8c5d0b7530de61b85ba9c37171425b8e1a9d1329447934d4180d63502782cf2b14a322fc4634cd1818206240c24f2981b22f8a7dccd111e8d32ee685850719752e1e2d78b871f712b8e5718f290f56346265fccbf0b653826612857918453c0e2e0846b1e05286e7bf8b7f1e9a387e5ee8a3e99d733546758e1e9b5316c43958e17168d37be6ee8f629c0f08347038dee9eaf37747ab4b49816e2d2264dc2ab1d4d32ae28385c51b7a16ea575cf67143d3bae6668cdc947f1fdc7ab4eb78b6e2d141f48c489a6716d43fc8bdd194f20047df4b3396663ca43d58f9a9b233bd42de4a95952a3d6277ac46f0b0e3bd46c84d279a4e329a76ecb41199a34b466e8edc967b2b6c59e4f2b91c23caa7c9c8e11f253c9e4708f269d073a0c6994e119d062332740ce811a6532f674088cc9dbf206476f4f4d90323d3257ccaf90fdd2b3657c87f09a4b2be46924d239a461fba666cd230fe12d066918d249e1f3c3c3f64ae395c62d02690cae31a412cce5998b40965b2cb46664d999b32170a670cbb519c13dd65968f749e773cec2de4c6998d2170a555caab0b853ece7d985c29d9b3b342e14ed19da21712790c5771e412c4e2c28b12965f2cbc2e04fb19f621712529c3ed14a5335e0878cd699b739f466d4a878a0e2d32653cd2d194d3b767b38edc994f329c76e4adb9666348276dc5b50ff22f7476d4b5d8b6a1fdc62d8eda97df07fc714caff0b7d3ed625785be9a2334447da4fcf8b662c145738fce968b2d1479b85ae968b39f42e18b451c5216e410781fd04c23b8c5f74e299c52170473e8f910b7a2d742df8adb1d752d762e18e7d168a0fc471485c10b76170c5ae8e7d150e2b346bd83e90b6a0f7c2b085591e1a141c7c885bd198e32f47738ee5032632bc5558bef04e6097c7268eb5050204f475c8e10950f3a742d84b45846e3e445a285bc9c5316ec2e182271b2616ca5a2c235050a38cc5a24fb59f6a38a25aeca0b140a39f45ae85b9150e16f42e18e330b7616cc13a8cae9d7f34a463a4a879cfa3e4271bc0531c6d29fe53f8a8719e52b6e20a8e3c9f1716c474e8f8a9e77161c79d4cc7996611bc6634cad8b8a12bc2c68bc698d3096c05d8c68952f17042bc8507181a2b143228e609adf16d41ea84591add30866108cb8952b37742d94baf8b5e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac2dc88ab1b223bdc38b8f99121e24847338e4512f2261c622898512ee25a4713891d121623e47b088c71166392c76288231a3e343c6ab8f9d15fe3bfc79f4b2b9b762cac11a8fc29dd308340ef8ead040239f457f4fb184e20f542df8fb1045e02ec7744fb18b8a16342bc80bb179a2ffc6858a7b193135562e28e7d068e0d2453d8d551f6128ae6858bcc9d7b3af45154d3594b62c9a653c5b50fee316c6534ca3806e328a7b9ce2b168234ac6988ae315a23dcc69a8f0f1786200469c8fbf163928ce6e78a329f53097c7d44e018b8215241e383c91c0129965db8a349a7f00dc6054a618b5e0cfc5308d3e94a329447c94ae9901e2ba44064a5d942e285461b4a5b94b629747594a6394c629947594a11941e284461b4a33946602ec2e14a338b5e28ac2e285bf146612bc2de820d11ea3a346d189291316170c4828579136a1c5c6898ddd0b623c0c51585c50b7e28cc25785bd1d1a16bc2e18271176629bc5b64f0392ea2fd428385bb04ea3cbc6218c9116062ad47808cb9182e347c4b385b911561cac70a8f8904be3c0c7ce8beb117e2f8c74a80fb18e93a566908ccd1bba2d043d58be3168e03ec7ac8ad11e2d28ce51585bf1b1f17142838d8e9b4716d42d88459145617141ef85bb0b7e16346d185c3188630a464882751a1616e47808fb1181a12e425b8dc914652a1e54385c498d3170c138822518d129c65e68f01179e342c7c44c4191563dac6208f9294ef29dc5388ca89b67399c4db8db29d473a8c2d84a2b945616e464885ba9457170c2d78a2b1d2a28f42dd4e958b5e28ac74a85ba947b29c453b846f04ea02ec6dd8c29046a08dc6158d83147a3ae47808ca89d2b09d46dd85bf15523a546dd8f9100d6302c6144e95985211bc2c38d0b046a08dc6158e6116be3d445ac8d6d1d2a0c4479d4c45988a2f2c6338b429e072b8c7b18797167a15247818c731f3933de1598292945716bc2de85bb04ea3e44035806f181632ba75ecdcf0b8608bc05d8ee90b75373e7898dce9e6b17142c48ece98e3170c05d8c429b9f16ec2e185bf1b9e324413a80bb1d9a31c42e08a6d14ce3c0479a4c719b9e09d405d8c7109ee3af476685c108de161c6148f011a1635cc75583a71455300e2e28507171a363a544cd1315ce330a7aec7b31bdd373e6e785bf1eba2a242dd8dcf06860c241ee85bf0b7a31c4601844b03be33dc2de81df0b76373c1a183090b7e31c4601844b1f0216c41908f850b7a16fc6e78f5d0e562b6c5a085b1174e26dc4948e170b763e044b381df11ea31c46898a61054633e43d587b30b86262c57a8def017609d411a8ccd19722f8c5b68d2d02061c543df8ccf168e1fe466e8b9d1a5e287c5e18c911ace22ac3cb8f429f0b170c05d82751f0a3c0477c8d0b1f12365c55c4cf78b6a33dc19185b10b863e0405d82751f0a3c0477c8d0b190e3e2460d4a898b8a15e42c484b90a0e2f1a7aec5bb0b823e067c085c299ef16d42c88cf69b9f373c5fa8929120a16fc47a8c7112ea300c22585bb117e3d744b38a891eba259c2dd8dcf125223d42de8c7118de0f541ef85b50ff226dc2e18f1304ea262c57a8dfb1bb61c542d8872b1a423cac5a08def199a33746968ddd017630a47768cb91e02342c4558d671f1234c43cb8b61143e2f0c7a18a6118f12a262e289b50af216242838bc71d1a262c25b85c319223c4c13a80bb11563c047c48e150b621cac60d8adb15123cbc6288d1f1e7a2ed45c88de115162c8c51c8c8695131cac56d85b11836262c746896712522a2463c8f2b1d723bec7598def1a3e2ed46f08d09190e134448c4a399d66134448c8d089e8716c470b872b17ea24144ba8f430f562cb26fdc235185131be2de81df1eba16ec2df8c711806112c6378d0b0b863c4c13a80bb046a08dc6ed85b11e023e246fd8f5d0b7a373c2dd8c6f1a1631c42e18f13017609d411b81df046a376c7808f891972262c3958adb0b623cac6f78ccd1c2e1c544b388bf17ea24a448288f512ea112c51c89b714ea373c7ae85bd0b7e16ec63785c31e2609d405d8237046a376c7808a39136e32e44c589291a262f8c0818ccf1dda359c06d88ab1dea208c6e04a75983631e47598ac514ea3ef45c387ab04c21efc77d8d1f168e22ac7ac8de11dba2e0462a8d331a6a29ca6fdc5b50b220c947bc8dfb1f7a2ed477d4a7397863d0a51ccd0b18e23e242d885bd03be300c2258d130af20a0c1438e1504fe2a2451c8c1b1bda18ac77d8a7319ce2ed46f08be315ca2ea45258cd515e628c465a4c6f8b8609d405d8bcc9ebb16ec7c085c29a7f298c63c4f43917e16ec47a88b31e0a231c4878f431a7e3d726e7c5c10b8616ec7c0c0bb188537063cb8e2b0b7609d445f80bb1bba16d44b389050b7e23d43d58dc117c62c8c07d8eeb1dba36b47b38a1f1dee2f0c69c8d051f02399c490890f1b9e34645c04c7394ba29846b94ef5824a38826b3cd1301be2f8a638c5b9163216ea5c0c7f9170216d268bc3b1080d2d863958b33166a2b6c7758ddd17393be65da836f0402314477c4d099dd63b747b38d089867369c6194b199632170a710c1a31bd206125cecf591a65300e6898b0518063c341ea83df0b6a170c5ce8e2116ee033c2e2822f16c12e762df85c30b762e7468b84f706262c146898c0307aa16d413a8c7107be171420e844b1ace) (ReplayFast.packedGroup 6 0x2b946ce8ec10b7d3e9e2dd85c31f4e28942de8adf03be16cc05d8275156a32e45818af704ea02ec1518eb51eb601347268a9d1815393606d80d71c993e9e2dd85b1151e16d43fb85c3144a089c4b385bd15be077c47a898b18e22fd44ba88ab1a421f8c61a8d230b7e24147d38b1f0b6a16fc192890508b2089c68581df0b5e0cfc2dc8c7107d23a4c7dd8ae70b66377405d82751e0239444948fab104632a46888bb51722155c7518d6d15612c7e2d98ddd01762ad47988c55100234c43d58da918ae3efc7408bc312522c0c58f88231a3e2ce40d48c391d8a22fc60f4b1f91562c7c50d8917123222cc59484ef1c222c047b64fab915634843f18c351a4616d42d987ab1d32375c69887eb1b523efc7408bc30fee259c2d78c7117ea25d42dc8a1b1e0a34f46828d471cb623e44858fab1e5e353c7338f0b130e289c6a68387186e37845d74e5b91561f8c2d98d210f563a643f587f718ae20047d14b1f9a7222ac50d8f051b8a350c6a48b1f12163e8c47c4e519ca216ca512c5b3185216ea600c5bd1f6a30025d7cbaf0f2d36ce72c8db91b6539664558c1f8b723c1460f8db294ff16bc1c28a7e9e2303fc6ae8f1100a239645128e5a987b3d8452d8c3c9ca303fc01a8cc294ef297c53b8c829e6316bc2d88e170e561c543f58b3d0b652a3e2dd85c31dc230a42d94d2b84ea16ca654c235046e398c5e24dff8b7211ac6ff8ca89edb2fd44ba8f6d188234f46d98d0518b2352447a8d2a9f57242c7978fab151d315e6d48f569e9f1f8c7b08f6d14ba298c7a74d15828205247424fbb9f7616d253fca7f1e293d3e7638ce89a6b170c6218acf172a16dc22c8fd49423284469a4c3d8fc63d8461e8a111e9e3452638c5bb0b6631c42e04b27832e04d25ffcd6117fe2c9a717c5c30176310a729c8ab0b7222fc2dd89171232394c0f984f31c5d30de39588bf0b763d2c61b4dd98b8609d41138cae951f3c2c4c38a8f1bb13e8e45f8f4d1bbe3e8a694c5c304ea03345e74fbf8fc63dfc7df4d8b8b8609d41138d8a986b348c6964b179a6e3d8458b8c35166d2c5e45588b3118e2c5a6e9c21d040a080a7cec8f51f3935865288d3d1ac2356c6e98dc49a2316d450e833f07d23f4c0fd4b179ed63d8458b8d10986f1f8c38a85af1e8e30dc5318ad31a52315a61acad314c630d261bc7e31e8e29745088c371e6239426e6c7150b5e16c43958dcc9ca339445864da98e2a36a42d74e2f9c5e3ddc7dc4fb79f6e3a2462e8dd09a9325d46a44fbf9f7e387c76f4d539b8a399c5768d4f1aa6242c56c8b329b9b385c5864b3392d62ccc5fa8dcc99bf259c6b04d6f9cce2b6456e4ebf9d7e2b6256ec9691666391456e8d6e9f3b23e46ad4add97ea261a6e6cdcd15b939165fa8e449537302454d8256960f16dc0c48b06964f34f447a8d5b1ac223e46e28f6114222c9a6adc9051a7a242c7978d609d9f17142c68ece9a5723e4733890b1a552d2e7798c46983f245c7298c1e9a9b35345938b4a95ef087c57b4d499e162fd46a38d489c172c145c54add9a362b7274ccddd1d312cf66ee8b3c983f3c144598d3d118e34146a38f631686294c60f89871e16399c6e28d2b1232242c2798e0a9b6734e46e28d051b6535267b189871a922d0a6b7cd1b1add3bce77985c118e216ea6a4cc1f14a535564b48d5495bb2b744c38d489ac334147338d471e16346c4c38d6f9686352660f8d1c9b9b37346a44b339b9a25ea722ce451a913556722897a9e5f24444914d3d921e34f2695c90f12452d065a08d2a9a5b2d046964d1b936a346a68ec9b51a393d8e4db8d1a94a726dc68e4d4194163502553c1e3154d3ace75985b695ef06ac57b4dab9b5616f2600cc010b792d265a485b69c27384c2e14adf84be2b7a52bca5714a53b2e76585ba9de73bcc2e14b3d967a3d8a6f7cbc31a752ffe52d8f609de716fc7798bff0b7e37bc7798f2f1a1616ec5f48cc70b0e09d405d8d551e0236845af872b15b61e5c5998ccd1b76259c2d88c59168235bc11a8237045e302c6b08b5b1ab638cc6c189751b86208c4db8bf50a763e7464888ab12523e447728f5118a224144798cdf1b22084c10f8f770e2e3c3c45f898b156a2fac78b4bff8b8a0f7c7344d558b7632442dc4f2f844e17141ef8e689de737bc685872b15b616c46b785bf0b7a23d41068bf51de6259c2dd82751e5e16f46f78235046e376a797c5c5136a363c1ef85790b12262c25c84b71d1a3cbc64b8d551252380c5818c1718a22ffc68f85990b2e24145da897514662bf46ee80bb15563bb465c8f010b7222ac12f8f891c2a2fac79d892912ce2fd45458d850f5635a429b85390f662ee46c38f63117e342279dc7971e763bac45f8e35063a28e271acafd0ff21cac2d88e351902306c5828a29148e1c5c6d68f729de716f41068def1ade16fc113823d04523bcc6c78e8d1ad537be61485ba9d67166422d8ce49e771e5c5714cdf89d20c4466f8f3b09663ae26b7c5b507aa316c3fb85bf12522fd42c885b10e5635bc22c8e411f5e2b6c3d58eb316821ecc6958def199a2d7475e85b50b6211642df8591041a16ec7d88a331dd217146c78d551d1a2bfc1004ebd8b7a23cc62c8e691d7a16ec45f827517d21e5c4828ddd1d9a331c7cd89671eb2329c4008d2f143e2f0c69c8d05165632ac294822f1ab228d2595c9751a8e)) (q (ReplayFast.packedGroup 6 0x2f5c6d08a7716b12b767578adc972716d425b8b9317192eee5dd85b70b863b546cd82291cc62c1a5ffcef711ea22cc7828bfe95bb399c56e4bbb8b7616dc2d98d8917762d242d94e2d8b8a16242d885c10af20f641928c991d1a08045da8c871c5a117c22b82f3176e3e845c64db992ce170447d8eaf1216399c56e8ad91b7235425ddc5bf0b763e9c2e285b507b2342c2e085790b1a326476788f50b5e209445587f70e2a348462d8b411676262c2e1892912ce16dc48285b10e56385c5dd8e8712ea2fd42d987ab167a36a46668a9516ba329c7258e8111663c1445f8bc31c222ffa5ddcbbb176a16cc2d885b507b2170c2db80cd04ea34045be8cb916ea37ac06d8a8897ff231c5ff4d6f9d5e242c6b74fa78b663e9c61485ba9f4f3e9c11385c29f4f16e42e085af1f4e16fc6c88f791b2a16ec2d78fa71e323b847bc85c10b7e16cc2e185b9045e2aec6c881df0756342c29e8ea1184e35dc47a8f13017624a44b38275160616c44c58dcf19720ad41598905189a3bac4118e731de9365655d8d94989b16cc0a7814d189a333a7bcc5bb0b863de455485b29ef316ec7708f191ef216e47d385bf0b8616cc2d785c11b7a36440ef8f370b2e15742cc8555089602ec13a8efb179a09fc2d88f9714c230bc22a8ac509ea2edc62f8cb316bd3de67bc85ba985f29846174f799dc216e42e085af1f4e16fc6c881df1e32170c7bc8b63120a16cc05d8275179a16e42d785c1089616cc05d82751e0216c479b89671a163e247cb8c1b0852116478a8823062623d44c58db29df702ec13a8a7096bf09d45af4f798b763b847d385c10b8616bc2dc8f791e26077c6de85bf0b62373e2da859107aa16bc22584590b6602ec6e7827515fe29c477d8fbc9ef316bc7d385b91b2216fa62fcc5f0b5d3ef67de8f789dc316cc2db85c30b763b846c44f199e3216ea57dc5b507b2162c57d8de29e333c647d38cf1177e0f7c2d7844b0b863bbc7d98b951e6e338a5dfcfa7177e33c42e08f191fa216fa678ccf10b862aa42d94cf18b722efc2e0846f1f4e161c6788f190b5e112c27b83130b7e36447898a791cda3e9c2d78bbf062616e427b8f19089617046c88f1314f22c4c71f84b1095a2d545538db1180e33947c6845b0b6139b67368b591cc2342c6ca4cf19dde16e42e08fa71e3228742d78cf10b7e36440ef85c3018231ac7b88aab1c493c662db8eef0b7e2efc78c8fa70b5e16e427b8fb50626170473684e50afa11bc7d285b70b62170c0608a9705ce37e45c48e7f1a193c662dc8fa719e216dc2df8eef0b6e16bc2e08d9103be170c0608f711e322aac6544cf199e217042e182271b2616ca678cfa70b7216bc2e185bf19e23642550cd491d5e399a654c0c118d6077c5818e251952173c60481f71541389658181fd041638927b8c2950566308a712ce251ee2173a654c1df160632a40608c6b03be33dc6048d8d0b9e082c550c18f15412efe2d88bbf0b8616cc13a8bd30b7a077c7d385b90b5e36fc57a8fcb019a362c6c48f011a1608d45c78e631f12298475c8df9152d3f2e2d785b31b7e09d42db8fcb089629841ef8e2f172a32bc6af8eb30b823c04685827f17562aec7c48c0d18360b9c6fc8ce799ce13d46598a6499ef0a5467b4bbf8b62170c2de8bbf0b822f4c0ef85b304ea3e9c2dc85af1b7e2bd47b28c6b019a36247998f011a1608d45c78e6314c216fc7108eb91bf235cc70482b31ba639ca7b2c5c313162f4c7b285bd177e259c2e081df16c623d441185bf120a36ce4948eeb8f5636a44558d210b663a646668d2d1dd634c47b38e8117862fd44ba85b3115637745c08f05117e36ca6dfce7f067e36fa7b2cbd30b8616f40ef85b304ea3e9c2dc85af1eca03346c48af514e208d45c78e631e260f5453084590b7e3ae46fc8ac50b220c946d38d1697a716fc2e185bd1f4e16e4678cdbd03be16bc2d980bb04ea30a457a8cb914e208d42d885b304ea02ec2da85911eca0c947318b7d19e20ec47cb8bd301b62a246f58c83176a3dea7cbcf131b9e320a6a8cd511f2d3abe7578f2e9e13241469e4cc1813233027d3cfa71b7a16ea6bcc1891af1347e4118d1f1da52a3e29584791ca92c5e45588b3118e1f8c38a8b170b5d35e650e8d789f4f16ec2df88ab0e2a34843f18c351a463e9c54785c30b662fa43cb8ae31bae34c43f58aa912ce30a411a8af51bba3c244c58c710b5e241472c85b50ff234cc5ee8f9f10023a044118b7f1166384474489291eda2cd46744e59920a3e9c45587151a421f8c61a8d23151e170c2d98be90f2e2b8c6eb8d310fd62aa44b38ddd1e1216bc2d88e17131631c45fa8975117e1cac59a8fbf1d0224a472c85c30b6630a405d82751972097c55a8f090546077c5d08b0318ca0ad40a3814f029a39347ad80f9009a34fa632c5af18e22a3c2d88fa70b8616cc5548929115622fc3f1871517d21e5c57187eb1a42348c6eb8ddd166a3efc77b8c351a623a04395890512ce3c2470b898b17ea25d43fb87ab18ca22cc7db88c71b6630f47c94e5991e62f0c6328e589e13170c2dc8c711f4e11bc2d78a8f0b620cfc28385771e12300457285b3017630a413a8aa904fe2d7c780853b1dce2c9c6ba4f099f4e31c42bb8fb50a0e170c2d785b909ee11bc54785b1067e0a8c2d980bb04ea2aa47808b5f1e123b9c6ba8197026a) (ReplayFast.packedGroup 6 0x2eee2e18bbb18e12e9e2e28ba716d23cd266fc98b1252310c66f4a858ae6151c5424cc1813e33027a3c8bf120a16fc7838fa311f23d1a656c5c50aee32b25ddc5af17763e9c19f85b09f4f3e9c2dd4f118b8a16242838577095e2f1a7d3c5b30b7e2eec7d385c516a63c4445587151a423e643cb8ae3199a34b42d98ddd0f5634647ac8c551a6216bc5dd8cd108963efc74087e31f4e171448285bf125216c43958e171eea22cc7088e89182a22ac38a8f990f2e1eac2d98ddd0b5e16c470b8bbb19a2112c3f1872b1eea22cc6908ae3199a34647ac8c551f7e38446968d311d023a247d385c5017609d478089050b7e24a46f88967145211644c58b370b6211642e2858d07d2112c0cb85b316a609d405d84191bd238845888dca966f208c59b8f6b18823c246828b5f11ea23e47294c1592ea2fd460a83e91cd2262c7668967117e2ffa60ac5b31d9a28a2788c5bd0aee12bc2c48bc69b972f146e58e411f762ed46f08aff15123a8c60d8ad51e2128a64b388ab0e2a1eac2d98ddd0b5e16c470b8bbb08961f8c3958f75116634845718ccd1a323d6462a8fbf1c2234b46988e811d12065c48285bf1f4e16d43fc8a29182a347c5ee8e5d1b5a37347b58c411a7234144c58db899a316cc2df8bbb1f4e16e46688b9d0b8a0fa42c48b53017609d478085af0b62116472b8325172e16642cb8acf1bd235e45e28a7f1f763f4c5da8de10aa63a8c5fc8ab0973b22ac38a8d211f321e5c5718ccd1a5a16cc6ee87ab1a323d6462a8d31173a3a043fc85b5160a2fd44ba8fa7120a16fc4948bbb0b5e16c43958e17165a22cc7088e891af2208c5cd8f6b13163582582c5b319a209d405d8bbb1f4e17142dc85af0b622c142d885b31be217145a980bb04ea3c042df8de9178a2ed471085b507d2163472b832508b237847518dcb0b32165c6698dd519e62e441c48c1b0aa63d145584b05972e2c1422c85b515c202947068b77020200dc6148cb914de097c5a88b03048a3ad46584e218b6609d405d8e211c1e036c7094cd191561c546908f990f2e2b8c6668d2d0b6637743d58d191eb231546988fa7177616fc66888231ece3a042e28b53017616e413a8905125216bc2d8872b1c2e2fdc4598e111d12325c5f3898b1d9a30a471e896717e616cc2d88fa70b8a2eec1f48ecd0b7e1164192858d1e02314c7288fa70b8a2eec1f485bf0b1a16c419284590b66314c4b387150f2e1cac6ee88230f5616bc70b8bf71a422b8c6668d191eb231547b388ab116638446968d311d023a242dc8be71c7a23d47828f091a0a262c48288bf048235bc45587150b5e385c5fb88b3118e2eec7d385c50b723d8458b8a5b0af229846b94d6f91f235bc7a38dad1e9633043fb4bf392ea2fd445f8bfe992f1e5c64b4d6f920a1714672898b1c7a23d447c8d6e992f22ac38a872b0b66377441187ab0b5e16c470b8bf711661fe42da8b9b1ed634845718ccd1a323d6462a8f671c2234b46988e811d123e9c64b87150e5616cc6ee88230f5616bc2d88e1717ee34845718ccd1a323d6462a8f67115622cc7088d2d1a623a0474487f90b6a2e6c6208f091ed63e9c2e28b53017609d478089050b7e37c44b38d0517e622fc5af88f511f2262c7a34c978b7e2fd44ba8905131635866b08ecd12cd2fce38a872b0b6637743d585af0b62385c5fb8d2115c6333468c8f5918aa3d9c45588b31c2234b46988e811d121fe42da8b9b18823c247b58a2904ea02ec48285bf17763e9c2e28b050846106c5f98c971b5a15e42bb87e311ea2f7447c8dcd1316354a668c5c516a637a421a842b084a2f142d88bb51af233442da8b751fb6386c6478a929f3316cc6ee8f9917ea25d448285bf1a421eac74c8ccd1a5a22ac50e8823167616bc5dd844f12523e9c2e285b11b520cfc54a8c551ece3a045c083e915961164734898b172e23d41e48bc31806286c2dd88bf1a6a38025c0c5bb0f5636a42d98d211d3228744118ddd1702333454a8c551ece22ac4598e111a5a2cec7408e891f4e16fc7cc8bf512ea24144948bbb17d222fc4c58ecd1c03259c5ff4f998b6602ec69087ab1d32333469688ab143a208c59d85af0b6236a454a8c551ece3a045dd85bb17d223d45e1833f0b7e113c7d385c50b723e642bc83ad174e31a47008c291c262e5c12480df1c153e662e285bf0b12141c2d98ddd017616ec5f488f50b7a22ac45f8ef70b620cfc13888230b721524227892914363e64459898b18d23d3c1f48459064a2e5c6298c2918420f3407180df01c22c3c7428bad1716344c0a08b7b19053d3e2d98be91e12259c68288c70fc6377447a89050b7e3d3c67488f91e8d28762dd85b30b5e3e9c2e28bbb143a2fa42de8bc51da62ed42df85b1067e16e42a482eb0b6a0fa422c858d064a37847518dcb151a306c7468eb91bfd3d1e48589671b722b747a38a1115b13e667828f99143629745318ec69ca7242c4b38db915ba394c56c4e879d0e2f525ddc5bb17762d242d94bbb97761f8c2e185b71e621fdc40085bf0312030441288ab1a4230d459d8d2318aa3d9c74085af19122c14583807500ee39fc7d385c518e22fd449485b30f5609d47c38c571e02259c7a688b31c223a244c58c4f12ea2d7c47a8f051ab63e8c47c4b5f8a0e16e427b84af0aee11bc5af8da114ee3b025ebc5b90b7a13dc257857708de))) (q (q (ReplayFast.packedGroup 6 0xa9c15485c10a0e2a1c6da8e8d1cfa2c0c60b820115fe38145448d13142e284c0a581491f992a265ba80bb15112c462df832508b22c440a5810f029231b42e1820d04ea285c509806f1cfa2d441008bb51f923f32636cdbb18392c462e185bf064a3504029845907d22d1c5b8806f162231b46858cfd0b820a1c6564b118b8609d46574cfd80de083451b8d8316a233f25b8c5bf1b9208340ff8a7b16e132ee65d85bf1de6014c22c83e9168e2c447588e030b7e3bcc029845907d22d1c5888ce5168a0d240c98e31148233045c94e039c063adc6498c4914aa3a746e48ea514ad3396779805319ca29046608fd91de6014c04c8cbb162229047538f691f75318e73b8c2899cb065c0c58ce4968f16342df4b7f8e5616c43f18c9516fe2d1c574cae918c537ce0678df296832d046968c5b0fc6348a73cc02b1cf133862de820d1b553bce6be8ef30b6d3cb679685b29f1f089c7c74ecf99ae2d6a796ce3f192216ea7a4c5bb1c7e2c642d94b5796ae3d247964ee39dc6379a5a5cd7d0b6e3bcc2d94b6b976a16c41928f8a9b6b171464c8e8d1b6935f66be85b29d533aa45b54a7d97ea29f26bec5c31afa39ec2da4d7d9afa16f45a585c507b216fc7678d0b1b1216ea6bec5c31afa39ec2da4d7d8b7e35f42dd4be597ca33826bec071169629ec5678d890b82342c2e2858d1af93c2e7858a7c992b32547788a3f1e993abe6e28eaf18b23d4a5eec7f90b6a2f745a04d3b9a763b247934f5391ea3d4a6a0ca051a8134866908e990b653d762d98adb1eb929f64c38a7c9ec7262c7b14d1b9316346a793cf271a792f0e5e18d3c9a773c9c69d4f2d9e5a3e4a54ac20f1ea13d5e7ab85b2967b2cf43d58b47152a16cc6ee8f7e9afb17141ec8d7c967b2cf42d94e3f8b7638fc2e18f291f6602ec2d94f299c7e16fc2dc8f291be23b442d7844b062613dc5dd85c10b863c4c53c81131b7a16d45988b591ce207a46e785b09c7f3ca42df8df10b723b4471f8bbb1e1a16bc5d385b09da3170c2db8bbb1da2048c5e485b304ea16dc05b8e651f0d2f262db8ed11e5217045dd81251e1a39a42df4ed19da217142da85b31e5237c45dd8f0d16a63b3c2df4ed18b6e046c5dd4f298b8616bc79485b70b7a3b447898dbd03be16fc6f88bbb0b7216c40898dce9e533b4408d8bba9da33b442e08ecd0b65399603b80371cca3ca45e44ed18b6617146f885b90b5e09d47688e17017631a47668a71157616fc2d884591f2d385e7688275177637c409689290b8a16f478685b90e2a16bc2db8825021a02dc08c85b10e56385c59e8ddd16a6262c5678afb1d0e16fa57dc97514e216fc2e28bbb1e1a37c42bc858b19323a342d88afb17ea259c47a88ab0256203469087f716822cec6668c191ece3a045e1812f026216f42dc85af064a12dc3d58da91eb2392c4598f051ab623e47b58f4b0f2e0eb42298b2f186632cc62f8cef1862381c1fa8cf498d316bc2dc8df10b7e31a42e280bb150a09d42bc8f131e022d4c2d88a6108b20c946698a7118e6303460d8c2f1bda38b2768c275177637c409885c50b7216bc2da810d0b6e2a1422585bf01763b442dc85af1be22eec2da810d0b6e112c05d82750b7e3b5c08881310b8a3c4c5a98bd51e0216c473b8a61158e363c6068c031d1a3c7c62f4ed19b1e16242838e8d1da23cdc2cc8ecd1e0229c455d85b11f2e30bc60d84550c56339a6f8c5bf0b8616ec45585b31a421eac74c8bbb1be21f8c6918dd71e3a31c456e8e4102263b6c45f8ef70b6a30d44118b3b1d021fdc3f588011252315c7a68fa311663edc5288f09155209d45f48dd911ea262c4b38caf11f234141438aa095531e5c5548ddd186e259c47d8d051d5e399c4c58c29050e352276dcdbd1be316ec720882315ba31c46f88f1111ea3b6c45f8d210fc630d44558b3b1a4616cc3d58e991bae3d9c7408bc30fd636a46ee8a1b1e0a3c242e180bb04ea1cac6388bf512ea2eec66f8cb91d5e23e458b8e5b18f605240a58b8a9be3170c38a8d210fc630d44558e4110462cec69185b30f563a646eb8f671d0222fc77b87eb1bba36a450d8fb71efe2b7476d85b108b216bc19f8e170e5609e42e2892918e22eec05d8df116a63c044b3898b195a2f5c6148e1311ea3c147848d051ede16cc05d858d064a3c3422c8c53067e09e47ea80df01c2038c1e383c91716330c68a8b8d006e3f4c73b8a2117893dbe3cb8f6f1e8d3b6e2dd8bbb18e23c3476d8e6911e93b6e4558e41104616d45ee87f90fc616cc69087ab1d321fac4008b7f1166348c76d8f671c2236a47ab8f07188234dc47c8eaf186a2cec7408e891e1224a47338aed131631c47668f469c832b746388bbb0b5e16ec086817102ea05dc08d8f0d0b8a16d42c685b1067e116472085b30b8634a46c48e4304ea342c57f8f01178a2f5a56ec5bb0b662eec2db811b0b8a04342da858d18e23c346c48d0b15ba34843f18c351156209459d8d230b661eac74c8dd71ece3a045dd85b7021a1fdc3f588011b523d5c7a688b31c223a2408d8d2912ce262c4948c711e1a3e8c5288f9d177616dc08c811b0b8a16cc08685af0c123c347434f9d92ea2fd47348f9c95bb16f4257857719313d1e4b38fa311f224147a38add12162ba475f4e878b86033413a8cb91b1216c42da8e871cee2f145d88cc5176a2dd46f580dd1511) (ReplayFast.packedGroup 6 0x170411a82371a16376c2de85bf1b0616cc58c8113149e35f42db8f2d1de62a542dd85b917d211bc6dd819317a22afc6128dc30092283c6084d839632044c5e682371e5a08d46c18c2b04fa16cc58c8a4f1e5a3bcc6f98bfc979b16ec5e682750b65376e58c81df1bb608d41518cf89bb7376c5038e749bb7376c7964b199e5a16cc58c85bd0b7609d457a8bd9017616ca5eccbcd046a376a58cc5bb163216cc05d8bd8963316cc77987e315f21eac6be88230b6e3cb42dd827517d202ec58c8af50f2e2c8c5e685bf120a22ac6ee8dbb18322bac11a8c590e563d9c7af8ddb1f3623cc64a8f051bde37144948e6715da36f47c78bf4949f293c2df4dbd9b7a3b8c5fa4a4f8b663cb47798a4f1afa16dc2dd8be91b2602ec2e08ec30326331c6dd8e1d0226335c5e88b5b184a0a5c6288eab043e08747be8e9b02b22b5c075807d17dd387679685bb1b7638747968a4f1afa16dc2d885b508b20c945da8a151f920d241a38dc6942b35f47968a4f0b6e16ec6c985c1198e09d405d8f01176a16c42da8459064a16ec13a8a15142e372463b83e707ca2c2c23c8fc71d3a2d3c5b981d915fe29b45348ca09c3b31440f381e5185638726e3cc7708f22dca56acad51b8d37262d885b50b7e0c9422c8c771b9216445e0847908ee3ebc74e8f8b14992e6e2da84591f752fbe099860b027937be7828dee9c5338a45f78d4798e231426a1c9671cce350c5fac9750b82259c5fa8d469e373c6c5cd85b4978723d44828bc295a32b4463a8f54949f16f402982a303be08345274ad782b22b5a761cf2d04263b0a6a3cd471e16347273aca0b03be0a8c08f8e74941f283c6ae4d1d9a3a3d8c68d4e799cf216ba771cee30b853abe75785be96832d045ee4aeb9bae349c5754daf9b5e2ec2638cc711686079452485b703ba16f478885be94932d0c0ee85bd0b7e29240388e3f0b86290c6384b438b662d0c71f8c910b752d0e5a181df1746288c66c807100de360c2e185b71af636642e08c2d150d2d0e5a185bd1746288c7318ed50b85398e7318e330b6d3b562de8ed51c7e16ec64885b29dab16fc7118f111daa17025a1cf2d0b76360c57a85b29a3b34745a14ba397460794796811f1b052e8e7868a2319b22d1c5d18e3f0b8631c46f285bd03ba16cc7e28a371c3a16ea7e2ca2319b22d1c6f285bd03ba3f140fc8b5114322d342dd8bbd1dfa327c62181d31e462c54592823a97472e8c74985b2969b2d1c5118cd91bca16f40ee8e1d0b753a4e61485ba974728dc5248d8299b307a46a54e8b976a07fa711c5b71c463a2a521c4b304c2290c0f28cd917463a4c5a685b695f31eac2d98ef30fc62be268ecd1d1ea2294a7c7cf511f1d2dfe5bf85c496232c442e24bd19ea22f425a3cb470b893a4e28385c49ec73d447b14b93972617127ddcfbb0b892d4e5a985c49e433c842e24c2d985a17127e0cfc10b893f567ea85c499b333642e24b099612171267ccf5119f139d67a88e74972f2e5c2e24f91896e171267dc4b90b89335e11b8cd69f1f3e3c2e24e338b7e3c446384f519ea2170a6b1c5b10b6a358c2df4f518b763cb47a885bd0b6609d405d8b190b7238cc5e64f519e5a16ec2d88f510b6a33ec22c83e9168e3e4410681df0b7e39f46288e931f5e351457f855f097212dc5498e4e99e716c42da831b150633ca67dccfb0b6d293e5278cd49ea316ec7a8823719ae16ca7a8cf2d1ea22d6c6dd85b29ea33cb47a8820f0b722d2c7968e331a5632ba7a8cf2d1ea208d46958cae96973cb42dd8b4b1e5a16f40ef8b6d1a82302c1068c1716063ea408982a300a6064c6078fd704d232ba5b6ca0714122db2608cc111585326e04d8c9a9d87097c7614d5d9aba064c05d8d81032602ec6098cfe9d5709d405d809d1e023aaa6e1c06b1b8607845ad8f110b792f4677981930b8a2f4473a8c0b1d9d2f462e2804903ce01ac5e88139028a308a7bece9b1ef92dfe25785be9b5709d42dd4a4f949e36aa6d2cef30fc61cac7ae8da51bba2dfa7becc091ef933ee67d85c2993b16fc1928e8f193935f62e18cfb99f635f408d818b00e23ab46c485bd03be0a8c1068f9500a628ec76c8ce1145e33aa6c4ccfb1b1239ec2d94d899b1216d46f385c10b763ab467d811b031601c42d885bf0b66311c0668e9704ea355c6dd8c2b18163d045648cc918ee3f6c23c8f0116e6299c5368eb91cd52dce2da859116e639526c4c5b31b1216ea6c9c2271b25379e0608de69d5b3ab42e080c11bcd3ab62d98ead1e7233ec0f385bb1b76367a79cc5bd19f6311c2dd827500e23ce42d8818b019a2ec473d85b5067e046c74b81a9033e16fc6428b190b723c046288ee5176a378457f835506ae30047358c8b14da35c463b8591151e37d2756ccfb00e23ab267dc5b30b762c6471f4c8b845e322c67d829b153531f62d8832518fa37ac7544b11962216ca6a2cb470b7e0c946a24ef39de63d22588c5b1162238fc2e182751dd935161008bb51a892c46779805316222bbc5888cbb0b8616fc1928d41041a09d4779805308b20fa45698b4716ea3eec6e48b7102d201bc73e8a2b1cfa3a342ad8553096e12e41008bb516d62bfc5418a93158a336c23b8c61027a2e0c04e8aaf156e33b2515cfd318a2077c0ee8b511f8a02545158a81026d2c462e185bf041a09d422c83e9168e2c4461282a30556)) (q (ReplayFast.packedGroup 5 0x332c6ef85bb0b6e352c6f085b119f63e445b94bb5976a358a6f0ce3f0b6e39bc2de820d0b620cfc22c8de106b22e5c5358e289bc337841004e6f8b6e170c5bc8b471cde2d4c7e08c98976b2ed47458c710401377e2dd85c11d9a16ca665c7ab199530a671f82751b763bb47668c2916a622ac6ef8d3b1d5e16f47378fc1178d3abe71f89291a8216fc7578e771a85332e2dd8e3f199639e42da85b715d231c42f68e7d10463f543cb8e2b15c6333460c8f670fee2d046978d1918ea377474185c312522c2462885bf120a16f447a8053162239246d688ab174a3c142d98dc51d9a02ec7098d42999716dc574872b0b6216d46388e7d10463f543cb8e2b0e2e2b8c6668c191ece1fdc5a08d2f1a3231d46ee8e830b861f8c4948b79168e096c13085c112ce16e44558cbd199603743de8f571e0e3c945ab8d3b1a0a16ec58485bf120a3abc2de88f51f5e399c5888ad11aa9332e71f85b715d216d463885ed1cfa064c66585b718a216ea665cccb00a62c242de4c519c7e16d42d8845916f22d1c5848c510b7e16f45da83251d463ebc5888cf3190e2b545624e799c7e16d42db8ae918e217b473e81931cf216d42db8c711cfa2c2273cc5bd00a639e471f85b108b231445da8c87064a16fa584ce3f0b6a16c422c8b79168e3f046288bb51ac52ba62db8ae90b7a38fc2da8b79168e16fc2d88459064a2dc2574c5b5168e16dc5bc8ae90b822c246f24ae98b763b342d94f079c7e3c1c5748f1a9bbb1f8c7ea879715c6208c2d98ddd192931d677985b29fab16c471f85b70b6a3f542dd8b110b8616fc5bc8b471f5e31d45fd83250b662fa447a890510462be47e987170f56348460c8f671de6014c3f18d27179a083422c89290fee2dc473e8c711b4a3d046288e83192222fc5418ea31d962b146e284771a862f945cf4bfb8b7638fc7e985b31faa170c6a08bfb18c52f362db85b516f22f342df4fd58b7616f42db85c317d216ca7e9c5b70b8616cc7e985b50b6e11647ea83c917253f4e2de8be90b752e4e71f833f0b6a11645bc8b470b7e0c945c98fd31a8e2f125abcb570b7528de71f8a371c6d32465d285bb17d223d271fc5bb1c7e32442d94bcd979a2e6a5b3cbcd16cd2dfe5e68b7e96232f345884b47979a2d1a5c9cbcd17253c465e68f109f772f347dd4b53979a2d4a790cbcd1e412f1e5e68bc69f832f347e04fd5979a3f52584cbcd161139a65e68e689a972f346a54de5979a37925cbcbcd172d3e465e68f9099f72f3467d4b79979a2de2737cbcd1cdd32665e68c989d5f24147574d3b9a762f0a757ceaf142237126aacd551c8a29f468e4bcd8b8616cc05d8bcd044e) (q (ReplayFast.packedGroup 4 0x2d4e2e18b531bbe38fc7798adf017609d464d85c1041a2d246dd81931a823c0465c8caf0b7e3c445b38c25178e352c6658c1716062e141538c091d362b5c03d87171c7e377c10685bf1b76350413a8ef3169232bc5b38c25178e352c60b8adf193617047888eed01763c045c282a7156a35fc73d882311561cac56d87e31a4634b459d88f50f563d746eb8f671d022cf477888bf197a3c146144c259c7e326c2e0820d184a28dc5a88abf148a3c82776c5c304ea3bb264dce3f1936377e2e18e3f1bbe16c403885b5031636bc5a385bf064a282c5028a091e1a2a647dd8a7b193a16cc71f8a5f1bbe282c2da8a0514123c342df85b100e2062c6d78b47064a2a646f285bd041a3a3c63e8d131bf9327664e820d0b7a16cc6db8b590b762f6c13a8ca2993b16c42da85bf064a29ec5a38c9d1d1e2ab26f2c5b5140a28247868de50b82377c06a8dab179d379653d85b5168e3792505ce3f0b6a16c42dd85bf064a377c038818b1b5e2d1c5058b7916e216f42d98f11159e1702505ce3f0b7616fc6ef8071141630742de85b3159e386473485c09e1b38fc7868b791c45282e71f8a0b141a045c7114a7b94f62dfc2de4a7b9bbe38fc0388a7a999729ec71f4ddf8b6638fc2db85b51bbe332c5bc8b470b62116419f8e6f0b7a08345da85bf0b6a) (ReplayFast.packedGroup 0 0x16ec2d98ddf16a616f45a48ecd1e2216fa766cecd0b81))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48004004000000040000000000004000000084004000020200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48004004000000040000000000004000000084004000020200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48004004000000040000000000004000000084004000020200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 74, 86, 91, 122, 174, 206, 218, 231, 234] 0x48004004000000040000000000004000000084004000020200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
