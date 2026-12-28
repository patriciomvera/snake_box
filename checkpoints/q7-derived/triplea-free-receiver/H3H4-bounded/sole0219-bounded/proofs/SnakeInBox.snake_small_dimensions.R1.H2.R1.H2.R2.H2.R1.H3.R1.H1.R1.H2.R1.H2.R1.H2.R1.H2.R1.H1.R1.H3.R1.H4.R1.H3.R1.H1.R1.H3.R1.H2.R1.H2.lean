import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x10760740c)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0x9e12c2380f) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x158900)) (leaf 0x1aa33462885)) (.fork (leaf 0xfa1e43a855) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x13365f27c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1c21842c821) (leaf 0x2023e4788c1))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19226444887) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x11de34270)) (leaf 0x15229c51827)) (.fork (leaf 0xf216424819) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e2384688c9)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1546a1540)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xd618c2582b) (leaf 0x620b414825))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1ee39c718a7)) (.fork (leaf 0x114195) (leaf 0x12c8a8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x111e1c268)) (leaf 0x1c62ac528a3)) (.fork (leaf 0xea1742a853) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1d63346588b)) (.fork (leaf 0xf21d434859) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x142e7e284)) (leaf 0x1762dc59893)) (.fork (leaf 0xde19c31827) (leaf 0x3a05406805))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1c237468861)) (.fork (leaf 0x1622844888f) (leaf 0xe7dc8250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x128e4a492)) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xfe1842f857) (leaf 0x2023fc6f87f))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc38841) (leaf 0xd4da2342)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x16fed829e)) (leaf 0x1fe3045f89f)) (.fork (leaf 0x10616f) (leaf 0x1021fc3886f))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xfc5f125c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 24 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 63 1 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 37 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 27 7 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 41 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(prev h 34 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 56, 32] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 54 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(cycle h [55, 56, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x10c611266)) (leaf 0x1c22844e899)) (.fork (leaf 0xe218428849) (leaf 0x1fa3e47a8b5))) (.fork (.fork (leaf 0x1520a412809) (leaf 0x1d2324638c5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1408d0)) (leaf 0x1e230458891)) (.fork (leaf 0xda1a432863) (leaf 0x73))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c4788b) (leaf 0xe1dbc24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12363f272)) (leaf 0x15229c52829)) (.fork (leaf 0xc21742a81d) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x161ebc296)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xda1942682d) (leaf 0xe21a428849))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b819) (leaf 0xf75e73cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x116e2626c)) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xc21642b849) (leaf 0x2023e46c879))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x14c69128a)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xf21c434829) (leaf 0x3205c0a813))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x1d2394718c5)) (.fork (leaf 0x16a2744a893) (leaf 0xeddd4254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12de54278)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xc217c2c851) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be3746d8d3)) (.fork (leaf 0x113183) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x17e6f52a6)) (leaf 0x1822c450841)) (.fork (leaf 0xe21b428831) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (leaf 0x10c14b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x11519b) (leaf 0x1025fd260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 26 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 40 [36, 48, 56] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(forced h 56 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 32 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 50 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 29 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(inc h 44 5 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 35 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x109e0c416)) (leaf 0x17e27c4d88f)) (.fork (leaf 0xe214427849) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2bf)) (leaf 0x1ae32463887)) (.fork (leaf 0x108175) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x13f84e)) (leaf 0x1e2304588af)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x5a034))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15226448889) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x11fe38270)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xf616c2981b) (leaf 0x1121fb))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15aeae55a)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xe21b43284d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x1d239c648a9)) (.fork (leaf 0x1ae2644b817) (leaf 0xf55e3258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x11462126a)) (leaf 0x1c62cc51883)) (.fork (leaf 0xb215c29817) (leaf 0x2023e47b879))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1da3446684d)) (.fork (leaf 0xfe1f43d85b) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1448d8)) (leaf 0x1ea2d452895)) (.fork (leaf 0xd219c24829) (leaf 0x11e22c0780b))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x1a62cc4b893) (leaf 0xeadce252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x13c8c8)) (leaf 0x1d62ec568ab)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (leaf 0x1660dc19823) (leaf 0x1f23846c8c9)) (.fork (leaf 0x1021f430841) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1776e72a2)) (leaf 0x1171bf)) (.fork (leaf 0xe21bc34851) (leaf 0x16a2944a885))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a26c4581b) (leaf 0xfedf625e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 25 5 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(start h 7 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 31 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 48 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 28 5 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 89] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 56 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x10e615266)) (leaf 0x1822844c821)) (.fork (leaf 0x1a616c2a853) (leaf 0x1fe3e47b8e7))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x108177) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x13e6754e8)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xea19431825) (leaf 0x790ea1cc390610a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13a2344280d) (leaf 0xe55c3250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x126645274)) (leaf 0x1622a452829)) (.fork (leaf 0xfa1742a81d) (leaf 0x1fa3b46e87d))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021fc3e879) (leaf 0xd2d9e244)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x168eca29a)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe21bc3382f) (leaf 0x1021e430859))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22644a819) (leaf 0x12e8ac)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x11a62d26e)) (leaf 0x16a2b452825)) (.fork (leaf 0xb215424819) (leaf 0x1fe3f47d8eb))) (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1fa1f43d86d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x150e9a28c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xf61b435863) (leaf 0x14226410819))) (.fork (.fork (leaf 0x1822042083d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x13225442815) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1306594b0)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1c21842e859) (leaf 0x2023fc788c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b634c6589b)) (.fork (leaf 0x3105208c11021441004) (leaf 0xdb5af35c)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1857032aa)) (leaf 0x1aa334648c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x2023fc788ef))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x1422744a81d) (leaf 0x105603404)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 26 7 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 40 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 15 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 33 6 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨(up h 32 [30, 64, 96] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 36 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 60 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x108e0a412)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xde17c2780f) (leaf 0x1e23bc74871))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x2b7)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x13466127c)) (leaf 0x1de2c45788f)) (.fork (leaf 0x380400610bc16028020) (leaf 0x42004))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1fa3846e89d)) (.fork (leaf 0x13222442809) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x11ee36270)) (leaf 0x16e2a453827)) (.fork (leaf 0xba16c2981b) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1576a7290)) (leaf 0x17e2ec598ab)) (.fork (leaf 0xe21b43582d) (leaf 0x15a2ac1682b))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2644b887) (leaf 0xf45e1258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11361f26a)) (leaf 0x1c62cc538a3)) (.fork (leaf 0xea15429815) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da334658c5)) (.fork (leaf 0x1f22043c859) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x145683286)) (leaf 0x1141b3)) (.fork (leaf 0xe21a433849) (leaf 0xb21240c809))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1c236450861)) (.fork (leaf 0x1a625449883) (leaf 0xe8dca252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x129e4c496)) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0xfe1842f81f) (leaf 0x1fe3ec778bf))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23646a899)) (.fork (leaf 0x1021f43c861) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1736df2a0)) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x10c16f) (leaf 0x15229444885))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17627c4e89b) (leaf 0x12f82e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(start h 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 37 6 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(filled h 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 47 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x10d613266)) (leaf 0x1822844e821)) (.fork (leaf 0x1a21c428849) (leaf 0x1f23d45a875))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1d232462889)) (.fork (leaf 0xee19c2b837) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x13b66f280)) (leaf 0x1101b1)) (.fork (leaf 0xea1b432863) (leaf 0x670ae13c24045086))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19a2b44688b) (leaf 0xe3dc024e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x124e42274)) (leaf 0x15229c44829)) (.fork (leaf 0xfa1842e81d) (leaf 0x2023f46e87d))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c69897)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1656c3298)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe21bc3582f) (leaf 0x1021c430851))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23a464869)) (.fork (leaf 0x1b22844c895) (leaf 0xf85e93d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x118e2a26c)) (leaf 0x1ca2a452885)) (.fork (leaf 0xf21642b819) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x10817b) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1468dc)) (leaf 0x16e2cc53897)) (.fork (leaf 0xf21a424829) (leaf 0x1322540c815))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1da394718a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x12f65727a)) (leaf 0x15a2ac5288d)) (.fork (leaf 0x1c21842f851) (leaf 0x2023fc7e8c1))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1be36c698cb)) (.fork (leaf 0x18a29446885) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x181efc5f6)) (leaf 0x400608be1782e050040)) (.fork (leaf 0x1e21c434851) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1181ed)) (.fork (leaf 0x13a26c4a88d) (leaf 0x131832)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [36, 56, 104] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 39 6 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 51 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [40, 48, 56, 64] (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 29 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 36 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 59 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x10ae0e41a)) (leaf 0x1822844f899)) (.fork (leaf 0xe21842884d) (leaf 0x1e234458871))) (.fork (.fork (leaf 0x620a413809) (leaf 0x19231c43847)) (.fork (leaf 0xfe1e43b857) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13766727e)) (leaf 0x1822c456831)) (.fork (leaf 0x1c619431823) (leaf 0x43))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3846f8db)) (.fork (leaf 0x19226444809) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x12163b272)) (leaf 0x10d1a7)) (.fork (leaf 0xba16c2681d) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ba354698c5)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x15e6b5294)) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe21b42682d) (leaf 0x1021fc2083f))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1f23a4728c9)) (.fork (leaf 0x114197) (leaf 0x12d82a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11562326a)) (leaf 0x16a2b4528a3)) (.fork (leaf 0xee15c29847) (leaf 0x1f23d474879))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x149e8c288)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xf21a432849) (leaf 0x12223c0880f))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1d639c71863)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xec5d1254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x12ce52278)) (leaf 0x1762bc5582b)) (.fork (leaf 0x10c15f) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f236464899)) (.fork (leaf 0x1021c430841) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x17aeee2a4)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1e21c437831) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17626c4981b) (leaf 0x130830)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨(up h 40 [38, 48, 56] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 38 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(forced h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(inc h 32 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 43 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 17 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 64 [56, 48, 32] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 57 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x10fe18268)) (leaf 0x10e1a1)) (.fork (leaf 0x1a616c29813) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d633c668cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1428d4)) (leaf 0x1762d459893)) (.fork (leaf 0xd219c31847) (leaf 0x3205404805))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1c237c50861)) (.fork (leaf 0x11718d) (leaf 0xe65c5388))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13b8c6)) (leaf 0x1d22c454889)) (.fork (leaf 0xc217c2d84f) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021fc3c871) (leaf 0xd3da0246)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x16c6d129c)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1de1fc3886f) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b226444819) (leaf 0xfb5ef25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c63126e)) (leaf 0x348390560a814a28842024)) (.fork (leaf 0x1b21842c849) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xda0f416825) (leaf 0x1a233464851)) (.fork (leaf 0x1fa2043e85d) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x15369f28e)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xde1ac3184b) (leaf 0xc21741081d))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13a25442815) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x13165b4b4)) (leaf 0x1da2b45288d)) (.fork (leaf 0xc216428821) (leaf 0x2023f47c8c1))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1c23746d89d)) (.fork (leaf 0x12e23c43883) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15787e)) (leaf 0x1aa32462885)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x119802))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x13a2544681d) (leaf 0x106605408)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [63, 60, 56] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 30 7 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [64, 46, 126] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(inc h 46 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(prev h 36 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x108609264)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0xde13c2580f) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2b3)) (leaf 0x1ca33462845)) (.fork (leaf 0xf21d432855) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x133e6027c)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1c220430821) (leaf 0x2023e4708c1))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x15226444885) (leaf 0x12689c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x11e635270)) (leaf 0x16e2a453887)) (.fork (leaf 0xbe1742d853) (leaf 0x1fe3ec5d87b))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e234464851)) (.fork (leaf 0x1fa1f43683d) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x156ea6290)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1c43686b) (leaf 0xe21a418829))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13225c49817) (leaf 0xf3de0258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1358ba)) (leaf 0x1c629451883)) (.fork (leaf 0xea15429845) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f21e43a859) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1438d6)) (leaf 0x10f1b3)) (.fork (leaf 0xce18c23827) (leaf 0x9a11406805))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1c236468861)) (.fork (leaf 0x1a625c4a893) (leaf 0x129822))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x12964b494)) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xfe1842f84f) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (leaf 0xe210418811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc30841) (leaf 0xd55a3344)))) (.fork (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1706d95b0)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x108a0f) (leaf 0x1021fc3e87b))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xfcdf225c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 25 2 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 55, 7] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(start h 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 37 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 48 [64, 16, 112] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(inc h 31 4 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 42 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(prev h 34 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨(up h 24 [32, 8, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(prev h 54 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0x10ce12266)) (leaf 0x1822844e891)) (.fork (leaf 0x1a218428849) (leaf 0x1f23d4728b5))) (.fork (.fork (leaf 0x1521a414809) (leaf 0x1b232462889)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x13a66d280)) (leaf 0x3603c0588ae1582a048030)) (.fork (leaf 0xd219431845) (leaf 0x7f07e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xe2dbe24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x13a8c4)) (leaf 0x1d22c4548a7)) (.fork (leaf 0xc21742681d) (leaf 0x2023f4768dd))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c698c7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x14c868)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe1c43786b) (leaf 0xc21742884d))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b22644b819) (leaf 0xf7de83ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x117e2826c)) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xc21642b819) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x10117b) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x14d69328a)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe21a424829) (leaf 0x1a624c29813))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13a2644a885) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x13d84a)) (leaf 0x1da2c4568ab)) (.fork (leaf 0x1c21842f859) (leaf 0x2023fc7e8f1))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63746d8d3)) (.fork (leaf 0x18a25444885) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1816fb2a8)) (leaf 0x20230450841)) (.fork (leaf 0x1e21c436831) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1422744d88d) (leaf 0x1035ff260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(inc h 26 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨(up h 40 [36, 48, 104] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 39 4 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(filled h 62 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 29 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 44 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 66 [68, 74, 98] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x10a60d418)) (leaf 0x1be2fc4f88f)) (.fork (leaf 0xc214426849) (leaf 0x1e23a468871))) (.fork (.fork (leaf 0x105127) (leaf 0x1ce32463887)) (.fork (leaf 0x10c175) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x13666527e)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1c619c32863) (leaf 0x5d03a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746685d)) (.fork (leaf 0x1922a44c889) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x139842)) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xfa1842e85b) (leaf 0x1161fb))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x14a864)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xfa1c43684d) (leaf 0x820fc1e83b))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf5de4258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x114e2226a)) (leaf 0x16a2a4528a3)) (.fork (leaf 0xee17c2b853) (leaf 0x1f23dc6c879))) (.fork (.fork (leaf 0x10712b) (leaf 0x1da374668c5)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x148e8a288)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xe21a432849) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1d639471863)) (.fork (leaf 0x1a62cc4d893) (leaf 0x12a824))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x12c651278)) (leaf 0x1d62b45582b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1f23846c899)) (.fork (leaf 0x1021e438841) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1528f4)) (leaf 0x1822fc588a1)) (.fork (leaf 0xe21bc28831) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1762744d81b) (leaf 0xffdf825e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩⟩,⟨⟨(bitC h 18 0 2 (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 38 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 28 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 43 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 35 4 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 64 [60, 56, 32] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1348b8)) (leaf 0x1c230450821)) (.fork (leaf 0x1a616c2b853) (leaf 0x1fe3e47b8b7))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x360680c918c31044048)) (.fork (leaf 0xf21dc3a869) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x13f6774ec)) (leaf 0x16e2d459833)) (.fork (leaf 0xde1a433863) (leaf 0x2a04c02803))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1c237c6c861)) (.fork (leaf 0x19a2b44e88d) (leaf 0xe5dc4386))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x126e4648a)) (leaf 0x15229444829)) (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1ee35c69897)) (.fork (leaf 0x1021fc3e861) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x14e86c)) (leaf 0x1822fc5d83f)) (.fork (leaf 0xfe1c43784f) (leaf 0x1021f43085d))) (.fork (.fork (leaf 0x107147) (leaf 0x1f63bc758e3)) (.fork (leaf 0x14226444819) (leaf 0xfadee25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x11b62f26e)) (leaf 0x16a29442825)) (.fork (leaf 0xf21842c849) (leaf 0x1fe3f47d8bb))) (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1478de)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xda1ac3182b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x18220420831) (leaf 0x1d239c718c7)) (.fork (leaf 0x16a2744a885) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x130e5a4b2)) (leaf 0x1da2c45688d)) (.fork (leaf 0x1c21842e851) (leaf 0x2023f47c8f1))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x188f0a2ac)) (leaf 0x19a32462885)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1422744681d) (leaf 0x105e04406)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 80 [96, 112, 16] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 40 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 33 7 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(cycle h [46, 48, 62, 64] (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 30 5 (by decide))⟩,(up h 82 [90, 66, 18] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 36 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 61 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x10960b414)) (leaf 0x14227c4b88f)) (.fork (leaf 0xe21442784d) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x2bb)) (leaf 0x19e32463847)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x134e6227c)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x4e01c))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15222442809) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x11f637270)) (leaf 0x1ce2a453827)) (.fork (leaf 0xf617c2d853) (leaf 0x10f1fb))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1aa34c49853)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x157ea8290)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe21b41882d))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf4de2258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x113e2026a)) (leaf 0x1c62cc558a3)) (.fork (leaf 0xbe1642b853) (leaf 0x1181f7))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3346588d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x146685286)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0xf21a433849) (leaf 0xd212414809))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1c234450861)) (.fork (leaf 0x1a626c4b893) (leaf 0xe9dcc252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x12a64d498)) (leaf 0x1762b4558a3)) (.fork (leaf 0x1be1842f81f) (leaf 0x1fe3ec5f87f))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1b235464899)) (.fork (leaf 0x1021f438861) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x151872)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xe21bc36851) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13a26c4981b) (leaf 0xfddf425e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(start h 5 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 37 7 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 47 7 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 28 4 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 42 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 34 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 64 [62, 56, 48] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x10de14266)) (leaf 0x1822844c891)) (.fork (leaf 0x1a21c430851) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x13be704de)) (leaf 0x1161b1)) (.fork (leaf 0xda19431825) (leaf 0x790da1ac35061092))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10d1df)) (.fork (leaf 0x15a27446885) (leaf 0x128820))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x125643274)) (leaf 0x1622a452889)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3d47687d))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xd259d244)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x14d86a)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe1c437867) (leaf 0x1ae34c2b853))) (.fork (.fork (leaf 0xae12423807) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22644a889) (leaf 0xf8dea3d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1378be)) (leaf 0x16a2b452885)) (.fork (leaf 0xf21842c855) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de33c6588f)) (.fork (leaf 0x1fa2043e87b) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x14fe9828c)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1d21a424829) (leaf 0x13225c0c817))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1ca38c628a5)) (.fork (leaf 0x16a2644a885) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12fe584ae)) (leaf 0x15a2ac4682d)) (.fork (leaf 0xc21742c851) (leaf 0x2023fc7c8e1))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1be36c6989b)) (.fork (leaf 0x3105209411822042804) (leaf 0xdadae24a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e220438831) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1422744a88d) (leaf 0x104e02262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(inc h 26 6 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨(up h 40 [48, 56, 104] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(prev h 39 7 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 52 [36, 20, 116] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 36 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 56 [64, 24, 120] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1338b6)) (leaf 0x1422744c891)) (.fork (leaf 0x1a21842884d) (leaf 0x1fa3e47a8e5))) (.fork (.fork (leaf 0xd20a413809) (leaf 0x1131c7)) (.fork (leaf 0xf21dc33837) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x13866927e)) (leaf 0x1e2304588a9)) (.fork (leaf 0x1c619c31823) (leaf 0x64048))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19623c4688b) (leaf 0x12781e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x12263d272)) (leaf 0x1622a4538a5)) (.fork (leaf 0xc21742a84d) (leaf 0x1fa3ec7687d))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba35469895)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x14b866)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xfa1b43284d) (leaf 0x19231c24847))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1f23a472869)) (.fork (leaf 0x13225c4a889) (leaf 0xf6de625a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1368bc)) (leaf 0x16a2b4548a5)) (.fork (leaf 0xee15c29817) (leaf 0x2023e4748d9))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1458da)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0xd219424829) (leaf 0x15e23c1780f))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1d638c51863)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd23a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12d653278)) (leaf 0x1d62ec5588b)) (.fork (leaf 0xc217c2e851) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1b23244c859)) (.fork (leaf 0x14621441803) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1538f6)) (leaf 0x2023045f841)) (.fork (leaf 0x1e21c436869) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x10614b) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1015fb260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 38 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(filled h 35 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 20 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 35 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x110e1a268)) (leaf 0x1151a1)) (.fork (leaf 0xb215429815) (leaf 0x1f23dc6b8b7))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1d636c668cb)) (.fork (leaf 0x1f21e43b869) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x141e7c284)) (leaf 0x16a2cc51893)) (.fork (leaf 0xee1bc33863) (leaf 0x9211404805))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1c23746c861)) (.fork (leaf 0x19e27c4780f) (leaf 0xe75c7250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x128649490)) (leaf 0x1d22c454829)) (.fork (leaf 0xc217c2d81f) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (leaf 0x820c414811) (leaf 0x1c23646b899)) (.fork (leaf 0x1021fc3c841) (leaf 0xd45a1340)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x14f86e)) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1de1c43782f) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0x19216428849) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xfbdf025c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1388c0)) (leaf 0x1131a5)) (.fork (leaf 0x1b21e430859) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1c234466851)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x153ea053e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf61ac3184b) (leaf 0x1c228430821))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1de39c718a7)) (.fork (leaf 0x1aa2d44a885) (leaf 0xf25dd3b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x13e8cc)) (leaf 0x1da2b45282d)) (.fork (leaf 0x1021842c821) (leaf 0x2023f4788c1))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x18e23c43883) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x18c7112ae)) (leaf 0x1ca32462845)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xb0559232))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10d1ef)) (.fork (leaf 0x1ba2744681d) (leaf 0x106e0640a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 27 5 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 41 5 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(prev h 34 3 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(pinD h 31 1 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨(up h 44 [48, 60, 108] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 46 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(prev h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x132834)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0xbe13c2580f) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x18ff182b0)) (leaf 0x1ca33462885)) (.fork (leaf 0x1ea1f43c875) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13365f4bc)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1c218428821) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1922a444887) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109109) (leaf 0x11de34466)) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1b216424819) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c234464851)) (.fork (leaf 0x1fa1f43685d) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1488e0)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x15229c14827))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16e2644b893) (leaf 0xf35df258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x13583a)) (leaf 0x1c62cc528a3)) (.fork (leaf 0xba15429815) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d63346584b)) (.fork (leaf 0x1f21e43a869) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x143856)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xee19c31827) (leaf 0x5a09406805))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1c237450861)) (.fork (leaf 0x340580a012223044010) (leaf 0xe7dc838e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x12964b276)) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0x1be1842f857) (leaf 0x1fe3ec7b8df))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1f23646b899)) (.fork (leaf 0x2022043f871) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1706d929e)) (leaf 0x1fe3045f83f)) (.fork (leaf 0x10716f) (leaf 0x1021f43c875))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x3605009912c25044018) (leaf 0xfc5f13e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 25 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 39 [37, 47, 7] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 63 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 37 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 4 (by decide)),(prev h 31 3 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(inc h 34 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x10c611420)) (leaf 0x1422744c821)) (.fork (leaf 0xc214424811) (leaf 0x1fa3e47a875))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x1a232462889)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x139e6c280)) (leaf 0x1e230458831)) (.fork (leaf 0xea1a432863) (leaf 0xf3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6b85f)) (.fork (leaf 0x1962ac4788b) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13a844)) (leaf 0x1622a453889)) (.fork (leaf 0xfa1842e84d) (leaf 0x2023f47a87d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd0599244)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1626bd296)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfa1b42682d) (leaf 0x19a32c2684b))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22644b889) (leaf 0xf7de825a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x11762726c)) (leaf 0x16a2a452885)) (.fork (leaf 0xf21842c857) (leaf 0x1f23a46c879))) (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x14ce9228a)) (leaf 0x17e2dc59897)) (.fork (leaf 0x1d21e438869) (leaf 0x3a06c0a813))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1d2394718a5)) (.fork (leaf 0x16a25449885) (leaf 0xee5d5254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x12de544a6)) (leaf 0x1622b4558a5)) (.fork (leaf 0xc217c2c821) (leaf 0x2023fc7e8f9))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x14a23444885) (leaf 0xd95ab354)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x154878)) (leaf 0x20230458841)) (.fork (leaf 0x1e21c436851) (leaf 0x2023fc608bf))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1422744d895) (leaf 0x102dfe260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(prev h 26 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [36, 48, 8] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 39 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(forced h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 50 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 29 4 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 44 6 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 35 7 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x10a60d264)) (leaf 0x17e27c4b88f)) (.fork (leaf 0xe21842884f) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x63e)) (leaf 0x1ae32463847)) (.fork (leaf 0x10a175) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13f8ce)) (leaf 0x1822c4568a9)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x5b036))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fa3746689d)) (.fork (leaf 0x1922a448889) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x11fe3846e)) (leaf 0x34c3985b0ae14e28843026)) (.fork (leaf 0xc21742d84d) (leaf 0x1141fb))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x15b6af55c)) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xe21b43282d) (leaf 0xfe1dc1f837))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e25c49817) (leaf 0xf55e33c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x114621440)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xbe15c29847) (leaf 0x1f23dc74879))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1a23344684d)) (.fork (leaf 0xfe1f43d83b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x148689288)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xf21c434865) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ce39471863)) (.fork (leaf 0x1a626c49883) (leaf 0xeb5cf252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x12be50278)) (leaf 0x1762b45582b)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1fe3dc5f87f))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1c236464899)) (.fork (leaf 0x1021e438861) (leaf 0xd75a7248)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x152874)) (leaf 0x118a2f)) (.fork (leaf 0xe21bc34831) (leaf 0x1b23244c889))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xff5f725e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(inc h 25 6 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨(up h 40 [39, 48, 56] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(finish h)⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 31 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 48 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 19 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(prev h 28 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 43 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 35 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 64 [60, 56, 48] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 57 0 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x10e615428)) (leaf 0x1c230450891)) (.fork (leaf 0x1a615429813) (leaf 0x1fe3e47b8d7))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0x10c177) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x13ee764ea)) (leaf 0x16e2d459893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1201c02803))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1c237c6e861)) (.fork (leaf 0x19a2b446885) (leaf 0xe5dc4250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x126e46274)) (leaf 0x1d22a452889)) (.fork (leaf 0xfa1742681d) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021fc3e871) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1696cb29a)) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1de1c437867) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1b22844c889) (leaf 0xfa5ed25c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x11ae2e26e)) (leaf 0x1ca2d452885)) (.fork (leaf 0xf21642a819) (leaf 0x1fe3f47d8db))) (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x14785e)) (leaf 0x17e2dc53897)) (.fork (leaf 0xda1ac3184b) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf0dda3b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x130e5a27a)) (leaf 0x1622b45282d)) (.fork (leaf 0xc217428821) (leaf 0x2023fc708c1))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f636c6989b)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x15687c)) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x105e04262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 26 7 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(prev h 40 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 33 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 64 [63, 62, 56] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 21 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 36 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩,⟨(up h 48 [46, 40, 16] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x10960b264)) (leaf 0x14227c4d88f)) (.fork (leaf 0xc21442784d) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2b9)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1346614c0)) (leaf 0x17e2bc5388f)) (.fork (leaf 0x380400610bc17028020) (leaf 0x4c018))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1922a444885) (leaf 0xdedb636a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11ee3646a)) (leaf 0x1ce2a453887)) (.fork (leaf 0xbe16c2984b) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635469853)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1576a754c)) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1b43582d) (leaf 0x820f41882d))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13225c43817) (leaf 0xf45e13c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11361f43c)) (leaf 0x1c629c51883)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x112a23))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ba3346588d)) (.fork (leaf 0x1f21e434859) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x145e84286)) (leaf 0x16a2cc52895)) (.fork (leaf 0xe21a433829) (leaf 0x1322240c809))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x20238468861)) (.fork (leaf 0x1a62cc4a893) (leaf 0xe95cb252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x12a64d276)) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f43c841) (leaf 0xd65a5246)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x173ee02a0)) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xe21bc36869) (leaf 0x19231444885))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x12f8ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 25 4 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(start h 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 37 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(filled h 11 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 31 5 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 47 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(prev h 19 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 28 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 42 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(inc h 34 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x10d613424)) (leaf 0x1c22844e821)) (.fork (leaf 0xe218428811) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1b234464889)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13be70280)) (leaf 0x1131b1)) (.fork (leaf 0xda19431845) (leaf 0x3905a0ac15021012))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x19a2744888d) (leaf 0xe45c124e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x124e42482)) (leaf 0x1d22a453829)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1fa3d4768dd))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1be35c698c7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x165ec4298)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1de1c43786b) (leaf 0x1aa34c2a853))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1f23a454869)) (.fork (leaf 0x1422644a819) (leaf 0xf8dea25a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x13783e)) (leaf 0x15229442825)) (.fork (leaf 0xc21642a849) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x10c17b) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14f69728c)) (leaf 0x1ee2dc598a7)) (.fork (leaf 0x1d21e434829) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1822042083f) (leaf 0x1ea394718a5)) (.fork (leaf 0x13a2644a815) (leaf 0xefdd8256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x12fe5827a)) (leaf 0x15a2ac5282d)) (.fork (leaf 0x1c21842f821) (leaf 0x2023fc7c8f1))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x18a2944a885) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x15587a)) (leaf 0x400608be1782e058040)) (.fork (leaf 0x1e21c434831) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1ba2744d895) (leaf 0x1318b2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [48, 56, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 33 3 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 82 [84, 66, 18] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 18 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 36 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x133836)) (leaf 0x1c23045089f)) (.fork (leaf 0xc214426811) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (leaf 0xd20c414827) (leaf 0x38c3986b0ce18e30843046)) (.fork (leaf 0xfe1e43b837) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x137e6827e)) (leaf 0x1822c454891)) (.fork (leaf 0x1c61ac33863) (leaf 0xc3))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1922a444809) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x121e3c272)) (leaf 0x1131a7)) (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec7a87d))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x15eeb6294)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1da1c43684d) (leaf 0xa213424845))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644b895) (leaf 0x12d8aa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x115623444)) (leaf 0x16a29451885)) (.fork (leaf 0xae14c23817) (leaf 0x1f23d46c879))) (.fork (.fork (leaf 0x620b415825) (leaf 0x1da3346284d)) (.fork (leaf 0xfe1ec3585b) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x14585a)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xf21a432829) (leaf 0x13e23c0f80f))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1ce38c51863)) (.fork (leaf 0x13a2644a893) (leaf 0xecdd2254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x12ce524a2)) (leaf 0x1762ac5182b)) (.fork (leaf 0xc217c2e859) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f236464859)) (.fork (leaf 0x12621441803) (leaf 0xd85a9350)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x153876)) (leaf 0x1822fc50841)) (.fork (leaf 0xe21b434851) (leaf 0x1c236450899))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17626c4581b) (leaf 0x1308b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 38 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(forced h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 28 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 35 5 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x110619268)) (leaf 0x1141a1)) (.fork (leaf 0xea1642a853) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e3346584b)) (.fork (leaf 0xf21dc34859) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14167b284)) (leaf 0x1762d459833)) (.fork (leaf 0xd219c31827) (leaf 0x5209404805))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19e23c4580f) (leaf 0xe6dc6250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x128649276)) (leaf 0x1622a444829)) (.fork (leaf 0xfe1842f85b) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1021fc3c861) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x16ced229c)) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x1de1c43784f) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xfb5ef3dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x138840)) (leaf 0x10f1a5)) (.fork (leaf 0xf21842c819) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e2384688cd)) (.fork (leaf 0x1fa2043e83d) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x153ea028e)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xde1ac3182b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1de39c718c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf1ddc3b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13e84c)) (leaf 0x15a2944682d)) (.fork (leaf 0x1c21842c851) (leaf 0x2023f4788e1))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1578fe)) (leaf 0x1ca32462885)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x119882))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x1ba2744a81d) (leaf 0x106e06262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 27 4 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 41 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 34 3 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 62 [64, 30, 126] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 46 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x108e0a264)) (leaf 0x2f05009d1342504601c)) (.fork (leaf 0xde13c2380f) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2b5)) (leaf 0x19a31442845)) (.fork (leaf 0xfa1d432855) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x133e604be)) (leaf 0x17e2c45788f)) (.fork (leaf 0x380400610b816028020) (leaf 0x2023c4708c1))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1c23746689d)) (.fork (leaf 0x19226444885) (leaf 0xde5b524c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11e635468)) (leaf 0x1ce2dc548a7)) (.fork (leaf 0xf61742d853) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e238468851)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x156ea654a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe21b43584d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13e2644b817) (leaf 0xf3de03be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x112e1e26a)) (leaf 0x1c62ac538a3)) (.fork (leaf 0xaa14c22815) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ba334658c5)) (.fork (leaf 0x1f22043c869) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x144e82286)) (leaf 0x1111b3)) (.fork (leaf 0xf21c434867) (leaf 0x11e21c07807))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023846c861)) (.fork (leaf 0x1a626c4a893) (leaf 0x1298a2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x129e4c276)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1be1842f84f) (leaf 0x1fe3ec7b87f))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1021f43c871) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1508f0)) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x10a16f) (leaf 0x1fa3ec3e87b))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xfcdf23e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 25 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(start h 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 37 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 31 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 47 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(prev h 19 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(inc h 28 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 42 4 (by decide))⟩,(bitC h 24 1 2 (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 34 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 64 [62, 60, 56] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x10ce12422)) (leaf 0x1c23045089d)) (.fork (leaf 0xe214424811) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1b232462849)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x13ae6e280)) (leaf 0x10e1b1)) (.fork (leaf 0xd219431825) (leaf 0x2702e03c04005006))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a23445885) (leaf 0xe35bf24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x124641274)) (leaf 0x1d22a453889)) (.fork (leaf 0x1ba1842e84d) (leaf 0x2023f47687d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14c8e8)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe21bc3584f) (leaf 0xe21b42884d))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1422644a889) (leaf 0xf85e925a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11862926c)) (leaf 0x16a2a452825)) (.fork (leaf 0xb215c24819) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x102a03) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x14685c)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1d21c434849) (leaf 0x420740c815))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x1da394718c5)) (.fork (leaf 0x16a2744c895) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x13d8ca)) (leaf 0x1622b45582d)) (.fork (leaf 0xc217c28821) (leaf 0x2023fc7e8e1))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ba36c6989b)) (.fork (leaf 0x18a29444885) (leaf 0xd9dac356)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x181efc2a8)) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xe21a428831) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1ba2844e89b) (leaf 0x103e00260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 26 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨(up h 40 [36, 56, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 39 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(inc h 33 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 29 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 59 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x10ae0e264)) (leaf 0x1822844f89d)) (.fork (leaf 0xe214426849) (leaf 0x1e23a458871))) (.fork (.fork (leaf 0xd20a413825) (leaf 0x1ce32463847)) (.fork (leaf 0xfe1e43b867) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x136e6627e)) (leaf 0x1e2304588ad)) (.fork (leaf 0x1c61ac32863) (leaf 0x60040))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3744e85d)) (.fork (leaf 0x15226444809) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x120e3a272)) (leaf 0x34c2d8570a814e28843026)) (.fork (leaf 0xc21742d81d) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1b235469895)) (.fork (leaf 0xfe1dc3783f) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14a8e4)) (leaf 0x1f62ec598ab)) (.fork (leaf 0xfa1c43682d) (leaf 0xfe1ec1f83b))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1e23a4728a9)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0xf5de43c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x114e22442)) (leaf 0x15229451885)) (.fork (leaf 0xbe15c29817) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x10a12b) (leaf 0x1ba3346288d)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x14968b288)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xe21a432829) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a62cc49883) (leaf 0x12a8a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x12c6514a0)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x10aa13) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23846c859)) (.fork (leaf 0x1021e430841) (leaf 0xd7da834e)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x17a6ed2a4)) (leaf 0x1822fc58841)) (.fork (leaf 0x1e21c437851) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b62744d81b) (leaf 0x1005f925e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 25 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 38 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(filled h 31 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 32 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 19 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 28 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(bitC h 20 0 4 (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 43 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 35 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(conC h 4 (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 57 6 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x10f617268)) (leaf 0x3403805089e13826048020)) (.fork (leaf 0x1a615c29813) (leaf 0x1fe3e47b877))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21dc3a859) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x142854)) (leaf 0x1762d4598a3)) (.fork (leaf 0xee1a433863) (leaf 0x10a20c02803))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1c237c688a1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xe65c5250))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13b846)) (leaf 0x1d22a452829)) (.fork (leaf 0x10915d) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1021fc3e841) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x14e8ec)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xfe1c43782f) (leaf 0x1021fc3085f))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b22844c819) (leaf 0xfadee3da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11be3026e)) (leaf 0x1ca2d452825)) (.fork (leaf 0xc216424819) (leaf 0x1fe3f47d87b))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233464891)) (.fork (leaf 0x1fa2043e86d) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x152e9e28e)) (leaf 0x17e2dc53837)) (.fork (leaf 0xf61bc35863) (leaf 0x820f41081d))) (.fork (.fork (leaf 0x18220420821) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2744a885) (leaf 0xf15db3b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x13165b27a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1021842e821) (leaf 0x2023f47c8e1))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3846e8db)) (.fork (leaf 0x12e23c44887) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x188f0a612)) (leaf 0x19a32462845)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2023fc7e8fb))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ba2844e81d) (leaf 0x106605262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 27 2 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨(bitC h 45 0 4 (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 21 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 30 6 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 46 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(prev h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 36 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(prev h 61 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x109e0c264)) (leaf 0x1be2844f88f)) (.fork (leaf 0xc214427849) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x2bd)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x102175) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x134e624c2)) (leaf 0x1822c4578a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x54028))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3546689d)) (.fork (leaf 0x19222442809) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x11f63746c)) (leaf 0x16e29c51827)) (.fork (leaf 0xbe16c2981b) (leaf 0x110a1f))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3785f) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x157ea854e)) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfa1c436865) (leaf 0xfa1b41e82d))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16e2644b817) (leaf 0xf4de23c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x113e2043e)) (leaf 0x1c62ac51883)) (.fork (leaf 0xee1642b853) (leaf 0x1f23dc7a8d9))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1f43d86b) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x144858)) (leaf 0x1ea2d459895)) (.fork (leaf 0xf21a433829) (leaf 0x5a0ac0680b))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x20238450861)) (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13c848)) (leaf 0x15a2ac5182b)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1fe3dc778bf))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f438841) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x176ee62a2)) (leaf 0x1101bf)) (.fork (leaf 0x1021c437869) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d88b) (leaf 0xfe5f525e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 25 5 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(start h 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 37 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 19 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 31 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 47 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 19 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(prev h 28 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [5, 6, 21, 22] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 56 6 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x10de14426)) (leaf 0x1c230450899)) (.fork (leaf 0x1a615c2a853) (leaf 0x1fa3d45a875))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0x106a0b) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x13de744e6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xea19431845) (leaf 0x3906a0cc19021022))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x116a2b)) (.fork (leaf 0x19a27446885) (leaf 0x1288a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x125e44274)) (leaf 0x1d22c4548a5)) (.fork (leaf 0xba1542681d) (leaf 0x1fa3d46e87d))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1be35c69897)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x14d8ea)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21bc3384f) (leaf 0x1b634c2d853))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13225444819) (leaf 0xf95eb3d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x119e2c26e)) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xc21642a819) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1fa1f43d875) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x15069928c)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xde1b435863) (leaf 0xc216410819))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1aa2644a885) (leaf 0xf05d93b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13065927a)) (leaf 0x1622b45288d)) (.fork (leaf 0xc21742c821) (leaf 0x2023fc7c8c1))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f636c698cb)) (.fork (leaf 0x3105209411821441004) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x184f022aa)) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0x1e21c428831) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2844e895) (leaf 0x105603262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 26 6 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(prev h 40 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 33 5 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(prev h 20 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 30 2 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 36 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 48 [46, 44, 16] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 60 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x10be10266)) (leaf 0x1822844e899)) (.fork (leaf 0xe214426811) (leaf 0x1fa3e47a8d5))) (.fork (.fork (leaf 0x1520a413809) (leaf 0x1b2324638c5)) (.fork (leaf 0xf21dc2b837) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x140850)) (leaf 0x1822c454831)) (.fork (leaf 0x1c61ac31823) (leaf 0x6604c))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x13623c45883) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x122e3e272)) (leaf 0x1d22a4538a5)) (.fork (leaf 0xfa1842e855) (leaf 0x1fa3ec6e87d))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fe1fc3783f) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x14b8e6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xfa1b43282d) (leaf 0xc216428849))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1d2394648a9)) (.fork (leaf 0x1422644b889) (leaf 0xf75e725a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x11662526c)) (leaf 0x15a2a452885)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023e474879))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1da3344684d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14be9028a)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21c434849) (leaf 0x19e23c2780f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1da3a4728e3)) (.fork (leaf 0x13a25449885) (leaf 0xed5d3254))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x12d6534a4)) (leaf 0x1762ac4582b)) (.fork (leaf 0x1021842f85d) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23644c859)) (.fork (leaf 0x3043085109211421841802) (leaf 0xd8daa352)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17def42a6)) (leaf 0x202304588a1)) (.fork (leaf 0x1e22043886d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x10714b) (leaf 0x1da394668ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x101dfc260)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 26 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 29 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 44 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 35 6 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 58 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 56 [54, 64, 120] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x11161b268)) (leaf 0x1c629c528a3)) (.fork (leaf 0xba15429845) (leaf 0x1f23dc5b877))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1b63346584b)) (.fork (leaf 0x1f21e43b859) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x14267d284)) (leaf 0x1762dc598a3)) (.fork (leaf 0xde19c31847) (leaf 0x11221404805))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x1c2374688a1)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe75c738c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x128e4a276)) (leaf 0x1d22a444829)) (.fork (leaf 0x1be1842f85b) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc38861) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x14f8ee)) (leaf 0x1fe3045f8af)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x19214424809) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xfbdf03de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x11d633270)) (leaf 0x16e2a4538a3)) (.fork (leaf 0x1b21842c819) (leaf 0x1fa3ec5d87b))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e234466851)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1546a128e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf61ac3182b) (leaf 0x1c628c31823))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x132e5e27c)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1c220430859) (leaf 0x2023f4708c1))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x18e29c47887) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x158880)) (leaf 0x19231442845)) (.fork (leaf 0xfa1e43a865) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1131ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x107607262)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 27 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 42 [41, 46, 34] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 41 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 34 4 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 56, 48] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(inc h 31 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 37 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 48 [44, 64, 112] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ee775813b9dba04ee762813b826e04ee732813b9cee04ee743813b9d2e04ee753813b9d3e04ee0b5813b8fc6343209bceeb026f3ba409bcf2f026f3cb409bce5d026f397c09bc16d026f1f94686401d821a007600e8f2a821b3c74086c10d1e3d007600e8137826a04de00f81379e3204de78d81379e0604de7828137826e04ee754813b9d9204ee04e813b9df604e677481399aea3baa04ec09d1dc104de78281379e0604de74f8d6a803f04d400fc01f1d5d04d609a813780063a6209ac135026f04bc7444135826204d609a8e78803b04b400e4131825a04c60988e66825b04b409bc1331ca504b60968137820e04de09481379c7a04de71f81379c6604de71a81379c4a04de70881379c1604de69f8e0c803b007409bc131026f04d409bc01f026f000c09bc12f026f3c0409bc09d026f3b8409bceff026f3bac09bcee9026f399c09bce79026f3a2409bce99026f3abc09bcec9026f3aa409bceab026f3a7c09bce97026f3a1c09bce77026f399409bce5d026f397c09bc16f026f1fa4686409d803e0276096809d82660276098809d826a0276097809d80060276013809d813a04de09581379d5a04de71e81379d8e04de72981379dc604de73381379d8604de73c81379d5204de7448e98803f007c09bc0031d35007e00f8137825e3a2a00fc135003f007c73d4135826204d609a8e6a826304c409bc1331ca904c609681318262390a096c107025b04b471341079c3e041e0838e20825704ac767401d803a04de0018137825e04de00f8137826a04de0998137826204de77281379dce04de7678137804e04de7638137813a04de75681379d3604de74581379cf604de73581379caa04de720812b9c6604ae6a58e34813b3b3c04ece9f1ad1009e76780279d6a009e6b68eb6803b009c00ec135003b007c00ec003003b04bc00ec133003b04b400ececb003b3b3400eceb5003b3adc00ec09d003b395400ece6b003b39ec00ece8b003b3a6c00eceaf003b3a6400ece89003b39e400ece67003b394c00ec01d0257389c095ce3d025738d43ce401d9c3e007600e8e20813b04c404ec12d013b390404ece43013b38d404ece27013b027471040278256009e0018027825e009e00f8027826a009e09980278262009e09680278252009e75880279d66009e74f80279d36009e74580279cf6009e73480279cd6009e72e80279caa009e72080279c86009e71980279c52009e01381379c16384209ac133026b04d472b41339c9604ce0848e4c8257000c095c12b1d39000e747800380063a42095c12f025704ac746412f9cfe04be0858e808257007c095c12b1cf9007e09c801f826a007e736801f9cde007e72e801f9cae007e725801f803e3932095c12b025f04e4738412b825e04ae0958e5a825f04cc097c12f1c9104ce09b8133826638c209bc13b026f04dc70e413ba42204ee9078e08827304ac09cc1351cb104ae097812b8256391a097c133025f04bc7174133826e04ce0998e1a826f483c09bd20d1c0d04d6095813582623912095c12f025704ac716412f826604be0978e1882674834099d20b1c0904c60958131825a38aa095c12f025704ac70b412fa41604be9048e02825b04ac096c1291c2904ae904812ba40e3802094d207025348146ff4125a3a2049669091cc8017002c85041238016427a090c00b2139047e84d800b9a324252004c009001736f4005411d801204766dd800a800f0024003cdb90015001600280079b5e001a08bc005022f36b40034113800a044e6d5800682230024088cd7f0015000e00280039aca001a000c0010007357c001410f8002043e6ae8002821b0004086cd5b0005042e000810b9ab2000a084c0010213354400141078002041e6a38002820b348c082cd1b1a61040e69081039a3234ba080cd1b0203348c69640ff9a3203fe6908d2a81fb2ed400540fb975a002a07acb83001503ce5c0800a81e32dfc00540ef96fa002a076cb77001503a65b9800a81cf2dc400540e596da002a071cb65001503865b1800a81bf2d8400540dd96be002a06dc00b01b72d6c00440d995d6001a06bcae7000d0356572800681a32b8400340cf956a001a066cab3000d032e558800681932abc00340c7955a001a062caab000d030e554800681832a9400340bf9546001a05eca99000d02ee54b8006815b212400540ab908e002a054c8450015029e420800a814720fc00540a18e96001a04fc745000d027637b80028137160400440978afe002204ac57b0011024e2bc8008812315dc004408f8aea0022046c56f0011022e2a180088113150400440878a7e0022042c5370011020e29a8008810314bc004407f8a56002203ec529001101ee293800880f3002403cc51d001501de00480778a32002a03ac48f000901ce245800480e31214002406f88a60012036c44d0009019e21e800480cb102400040618806000202ec29f0001016e14c800080b30a5c0004057852a000202ac1dd001101460ed8008809f0764004404d83a60022025c1cd001101260e58008808f066c000404583320002021c193000101060718004807f0384002403d81be001201dc0dd000900d606d8004805b0364002402b81ae0012014c0d50009009604980008047023c0004021811a000200fc08b000100760268000803301140004017807e0002008c03d0001) (ReplayFast.packedGroup 6 0x36668e80d998e203661068cdc817f349405fcd13017f30d405fcd0f017f06fc05fcce3017f308405fcc6f017f036405fc105017f349405fcce3017f344c05fcc35017f31c405fccdd017f2fac05fcbf5017f03ec05fccdb017f02fc0efcc2103bf03b40efcd1d03bf2b2c0efccbf03bf03440efc10103bf24cc0efc981013d036669280d999c6036661080d99a26036661a80d998de036606c81df97de077e5fb81df81da077e68e8ad881db157c10540e79a4a039e67180e7958e077a06ccd1301b3349406ccc3501b3338c06ccc2101b331bc06cccd701b3337406cc0d903dd030e5f180c38b36347a05dc20f0177349405dc211017731cc05dc2070177041405dcd13017702ec061c93301871dcc061cd250187338c061cc210187344c061cc3501870404061c0c301cf31bc073c0e701db03b4104c20919ad030e69280c39a26030e0618213817e084e4be821381de335a0ddc08f037702542fc40c9837603264118d0c8177349405dcce30177308405dcd13017730d405dc9830177260405dc0ef017703b405dccd7017731bc05dc0c90177027c05dc1010175081e692820799c6081e61082079a26081e61a8207837e081e4988207840e084e4c08213813e084e1098215845e085611482159a760856684876c842715ac109c569042731bc109cd1d0427030c109cacb0201084610782119a4a08466718211984208466898211986a084666e82118422084e68f8213842608560828215837e08561038215842a08662b582198ad2086663782199a3a2b6210ac22f042b08a410acd3b042b34243b6421397de084e5fb82138ac2084e2fc82139b4e17ca108cce30423344c108cc3504230844109c983042724c4109c10504272fbc109cbf704271584109c5f904272f8c109c59703a108466898211984208460778211820a084649882118146256a107cd25041f338c107cd13041f30d4107cc71041f3374107cbeb041f03ec107cbf5041f1584107c5f9041f165c0e842099a2608264c1820992fa0826499820981920402102c6d9040b3494102cce3040b3084102cd13040b30d4102cc6b040b31b4102c20504130ad4104cd250413338c104cd13041330d4104ccdd0413379c104cd1d04130824107cd0f041f2eac107c20d03ed08266f382099a3a08266898209986a08262b682098412083e10681f68413379c104cd1d04130824107c069041f34243b6420d97d608365fa820b884217ca104cde704133474104c56d0413039c104cd13041330d4104c2290413081c104c10504132fac104cbf5041310842f942079a26081e4988207911e260a102cd13040b30d4102cc21040b338c102cc6b040b31cc0f741f7837e07de5c7810483df344c0f7cacf03df2b0c0f7c10103df24cc0f7c7831301079e443810483bf04040efcb1903bf31cc66d41dd971e07765cd810483b70cbc0edc34d02c5076615885f083af30fc0ebcc3703af344c0ebc6271a4907562b081d58ac6075668781d58e2a23020e9c86f03a7216408241d1984232ea0e7c4a50a1507360f78284839708f40e5c2450205072668a81c998fa07263ee89a4838f1aac69241c588da071623180fe838701a40e1cd090ed907063548d24837f344c0dfc87f037f24c44c141bd9a2e06f641889e6836b06e40dac1bd0363279c68b41af9a0206be0dc8d16835b31ac0d6cded18d106ae1e68d1c8353480c9094001800244720d2c0012235068e0009118813b02747eb41a1813a3f520cfc09d1fa5067604e8fd0833702747e7401d803a3d9209bc1371ea1066609b8f4e832f04dc7a64195826e3d2a0c9c1371e9104360868f28832304347934183821a3c920c0c10d1e4505fe0868f20803f007c78b417d803e3c52098c1311df105e60988ef6825b04b47604177825a3afa09dc13b1d4905d609d8ea28007000c74a417380063a4a097c12f1d0905c60978e82817302e473a40b5816a398a0b7c0b51cc104ce0998e5082db04cc7274107820e38920b5c1071c4504a60948e1282d304a47084167a40a37f20b2cd0902cb00bc0b2cd330061058e4f58d1682c300e4684415f925e057e49d815d85e6344a0adcc2118d9055e1188d0e82a73084632406d8a0e01b6036850a82a322040a8c88d0209050668e81418716050620a83c4826b31d465b410f855a0a12000d11100030004889409d9f9202760878fca803f04c400fcefd003f007c04e4131825a04c609a8130803f04d400fc01f1d9104b609d812d825a3a9a09ac12d026b04d4755413b9d3e03e607c813b9a1a1daa07cc0f9027734243b841319d8a04c676e81319dbe04c60138ebe825b04b4098c0031d2d04b60968131825e3a1a096c0b9025b04c473b40b9816a02e60968e64816b397405ace5f016b02e405acd0d016b1cc405ac0b51a11007609b801d803a3d4a09bcf45026f04447a3401d803a04de00f81379e8204de7978137827e04de09b813b9dc204ee763813b9d6e1e6a09bc10d026f007409bc12d026f04c409bc12f026f04d409bc003026f3d0409bc13f026f3d0c09bcf29026f04f409bcf15026f3bec09bc1370277399409dce77027704ec0a0ce8702833a5c755413f9e5e04fe796813f9d9e35c209ecf2f027b3cb409ecf03027b35ec782413b825a04ee098813b825e04ee001813b9e5e04ee796813b9df604ee77e813b9dd2)) (q (ReplayFast.packedGroup 6 0xc094c12f025302e4094c0b5025304cc094c107025338e4094ce3502531c24719410d803e0436096810d82760436001810d825e043605c810d816a0436099810d820e043671c810d9c6a04367198716803f043400fc131003f007c094cf3d025304fc76c410d803e043679f810d8322043679e810d827a3c42013c10d004f009c094c1771db50436095810d820e043671c810d8266043605a810d81720436097810d8006043609d810d804e3aea083c107021b04a4086c167021b37ec086cdf9021b05a4086ce0b021b34dc706401f821a007e00f817d82f205f6775817d9dd205f60be830d9e060c366ba8f0486133f64184c1df1fb50c1e18383099a2a0c26184830d9a2e0c36836830d866e41aa183c307061b3494186d06d061b27248354309a0da0c2614f906a860f41b4183c2a120d50c1689b8305822644e2180c301060b3434182d169060b12ac8b34301a2d20c0658b916685ff465417fc007232d0bf68d382fd85ae469217dd1ad05f700248d742f7a3d60bde8f682f785ee0be663f8d1485ef47b417bc27b23d50bd68e982f598464752178d1db05e3075c8ee42ef82060bbe10d82ef8a9617ca0c2c21b038d019e68680678312019e0c280679ac6019e28380678a16019e036806780ce0bbe03a80fe85db014c69342039a1e080e48982ae83f7080c0fdc1fb1a4d0ba685182e993ee4292125c1f30495099613281d485cf260468942e586fa345a171c00502010b3649a82cd859a344a170c1e305c307b410d42dfa3f647f216ec14d05bb05640e240d181a204020fac3171a2907c60fa81f183e2349a16dc5f505b7020c2f842d99ece0b664448f68857b0af414642d78ace0b5e5d48d1c85ab125c16ac4a101fd06ae1e381ab9a7a06aa169c13301690b4636982d188ea141a167d0a3059f281c85242c58a160b1628382c588d60aea15bc783056f1e340804287850e0ade6c6828e83bf0adc0efc1df1a2d0a9666c8d24853f0a9414f42c19a3e0b061f882c19a8a0fda15ecd4305110aee25d82bb898203fa159c0af0567078c14242af9a1e0abe38a82af974e23020eac55f03ab075468e42ab82960aae0aa80fe83e707fc0f9c1f302050aa668b82a9906227a2152c34d054b26d468a42a3903e0a8e254825485430d14150c3570543345c14fc9bd1a250a7605b8184853731d414dcce303a10a665608299959a040214bc1f9052f07f46934295936627a2149cd1305270b34179427f87da347a13ec4c91a4d09ee63b827b8cbe349213acbc3197509ce01582739a7a0582138c1d704e3186c636402b9a1200ae0158271807e00c20c7c18f1a1909be689826f84d209be49d826f859a3452134c2f11a25099e4dd82679366099e68982679a2a099e16682f084cb217468740299a2600a6016802980520bc2087c1e5021d098e48b8263923a098e49182639a1e09860f2828484bf347c12fc39707d9097668f825d882a096e1c583ec84b30a1412cc28f04b3013412cc08f0205095e5d08c6484ab061468642538b320a12128c33d04a30cbc128c33f04a33494128cd1504a331d466e41e790fe079a127c91713cd08a668782298ac208a2126c4170be107a60f4824d90ce343a125c2291a1d092610d85f884870784121c1eb043508ee1768d1280673424019cd45006700cc68442338466452a11bc233229908c611891a28467450c119c117228908c68ce8231823a467a115cd0f0457055c115cd85045508b619e822d9a2608b619e822d866a08b61a2822d9a2a08b649789808417082c8b1422584164592111d1730447132c8ba4221a37a08862dc91be843f077c10fc91d02ad086e2d6821b8b4a040a10cc9b313d508564d28d14842717ec109cd850be9084620c82118d7e142a0d6c1ad04233194108c0e904232e4c082420f99f2054a106caf7041b2c0c080420ba2b6082e002915c841320bc4f34207985e3442102c33d07090246352809181221aa20fbcbe1196507be68781ef83c207be0f9815683bf0acc0efc91f1a1d06fe66d8d2481f7344407dc92f12b5039e07c80e78eda039e3b380e7830a02fe0578d0881772b6405dcadf0177347405dc4210a0d027e497895a811b0294046c0991a4d012619a8049865e012619b80498db2012605d8049800e012604f8049817e01265c98049973a01265cc80499736012668e80499a1e012621080498be601262f88049811a01260e180499a1e012611380498452012602480d98112040a05fc0bf01b306e406ccd0d0ecd02fe69280bf99c602fe61080bf9a2602fe61a80bf98de02fe56a80bf9a4a02fe68980bf986a02fe67180bf984202fe63680bf98de02fe6d980bf83de02fe69280bf98e602fe05f80d999b603665938508817f349405fcc73017f336c05fcb27017f034405fc50d017f32fc05fcda5017f2f6468f409f8db2027e1b2809f857e027e692809f9a26027e61a809f99c6027e610809f817e027e636809f98de027e6d9809f9a1e027e432809f813e036616380d99182036606c80e78e2a039e0f780e79a3a039e63980e799b6039e59380e78842142206ccabb01cd027e689809f9266027e04f8980817f2e6c05fc2bf1a1d02ee19b80bb865e02ee19a80bb8db202ee69280bb99c602ee68980bb986a02ee10280bb856a02ee05d80bf9a1e02fe05f80d99b7e03665d380d983ee) (ReplayFast.packedGroup 6 0xc8e5c68c66863f2c9c080431d970e0bde6188c6e851b0a3468742f3846a040a168c42105a1021e0438102851b07cc117423380d2342210fc1df043f343c10fc21f04673534117406b80d608ce3848d08846303ac118c0f701fd06ee0e2850c82e706ec0b9c5890519047e0b9811e844b401c17b4217a00e0bca05cc0b91fdd082e1198fee832f3e147cf41959eb63db20c0cf5b1ee504be0978196827704bc09d40b98172041e1188107844a041e10b81078416041e083819481772b5405d4107825a0602001c107000505de0838176804f041c013419f820e067a05cc107017108c60838230844b041c1124217820e085a105c1070415065608381948303041c0c0412d820e04b2098c35f09b1009e0138130833f009c779417782ee067a001c0031ddd067e0018ef4825b000c096416982d247d2092d1c3024906760cf91ba833706740cd4001a1f2000218ad0f906290c6e86690e0861f432c870400b801642ca182c30f216505f6182817c86030c040be43199ffe405a178cfff203102767d7809c83533ebc178401d803a3e5a0c8c01d1f2905e60bc8190826304c40d4400380063b520acce0d02b104fe706813e8337066c8c04317833645ea001c0031d75009e001802682d3479c0b44125a39604920cfd18d033d0676896819c8003443c0004315a21a00020d2d10b03490c4e88481a48347441c0d14311a20a068a005d09300150c3e848800a8247423c091430da11a048a090d08b02410c268448120823f421c08f4307a10a047a0bed05902f9064e82a819282ff41440bf4175a09a05d20b9d04902e50c168198310860340c418842ffa05e0c4a17ed02d06250bee815831485f340a418a42f7a04e0c8a17ad02506450bce8108324813b3f1404e42f19f8e02720b8cfc302e10b4e7e0817082df3efc0b742379f7a05ba0b6cfbb02d905ae7dc816c817302e40b542339f6a05aa05ccfb7017302e47ce42319f4202e605c8f82844b3e1c05cc0b91ed5085e7b780b981723d62105c0b91eb9066679d8198832f3ce40cb41ff9e6e065a0cac1ff032904ee7998194817302e409d41ff81723cd20c8cf13032106a6788819083073c340c1418183520602097cf09030102e605c812e83533c2c05cc0b91dd904b605c8ef0804f04b4013417782ee009a05cced3017302e475c4107820e0b4a0d0d1ff0351059e90081a882b337e40b3413f9bf6059a092c13f024b04940ac419f842e067e178819f8462067e8c982f2833b067417a419b83360bda0cec19d0449066e0cd820a833b06748ac419b8336455a0cec19d046d066e0cd8232833b44d417d419ba2660bf20bec30502f9064e18682fe82ff0c3c1804175863a0c6a0b9c31f060d027604e81fe82e3068418b416f833e0c620b6c19d065105ae0cd830882773cc40c9412f9e0e05fa001c003027502e60978174800702e4001412f82d605ca05cc0b9025d05ae0b8816b9ce605ae0b7816b9c6e05b20b3c16b02cf059c707427b84f60be21d1c47907472b7468e40298052344a151c831054504de09b8d0e87370a5468b42a983720aa2133c29f04cd08261048d16813f027c688403980723432019c03302c102460488d2485d70bac68943938d4a34921c7c9a91a290e264f48d16870f268c68a438399ae34921c0ccd51a4900c60188d08845f08bc6874227844e343a1bfc97d1a250df64d38d1486f7261468943799306344a1bbc95b1a2104260848724801300245e04375822e2ada1b7ca311a390db63538d2486d71a8c69243658d5a3492085ca371a39001e0038b6e81a7042c069436386f6345a1b0c3811a2d0d661bc8d1686af0dfc68b43539186343a1a8c8c91a1d0d3e4608d0e869723146874189831234320c5c18b1a1906360c68d0c86930fc468f41138226112a0c3c1871a1900de01b8d08805f00bc6844347946a34721a2ca2f1a390d0e5198d1c868328b468e433f9a2a0cfe055833f815a269a122c289048b0a14122c245067f08f419fc07b02050cee366833b883217c219ccb9f06732e440824073865e01ce19e80739a2a01ce63a8d2480e301c4039c07305810cde68783378ac2089a199c4190a0d0cc6468833197962402083c1071c710c261848fde86530c247f04325a06a40e2191d03520750c7e82e9060863b41748314307860e41c218dc30720e50c661848fe2862f0c247f24315a06a40f2189d035207d0c4681a9040861f4174832430da0ba419a182d05d20d10c06183907485ff0c1c83b42fd860a44fa17dc30522810bde180916e85eb0c048b842f385fe466a178c2fd2355085e17d91b283ff0c247f3417d860e41e20b4c2f723e1007e00f8f6282b30bd48ec413f85e2478200ec01d1ef904f648b813d923217c209bc54f026f07fc1174133815e096205bc0b70267168c142412b804a349a094c91d1181028668880a192b60282077c0ef020901d65d18075975617c201ecbd11a3d00ee19f803b9396344a01cc071007301d40c64029805200e66848039807a00e601d803985e600e610b8039843a00e2086c50f021b36a428640b582b203fa013c0271db1007600e801f826e007e00f80b5825a02d609d80b5800602d609780b5817202d605a810d82660436083810d9c72043671a810d821a04a66878129825204ae684812b80d638ca094c01f025304b4094c13b0253))) (q (q (ReplayFast.packedGroup 6 0x10540ffc50f03ff36dc0ffcd2503ff33e40ffcd1103ff03e40ffc76d03ff34240ffc0b103ff09540ffc18d03ff0dc40ffcd730651076667c81d983b207fe69281ff8d7e0cca0ecc1d903ff1b4c19941d99842076607481d998d607661df81d9998a07420bccd01049d05060a08d1c82bf16640ec408b86f2022e067837a8113022c044c089038d056667483c082a30d440a8c0ad03b903be0bc80ef9a2203be42e80ef9a2603be69280ef8c3603be19e80ef97a603be36a80ef97c203be68f80ef97ca03be5ed80ef979203be0ac80ef984203be0af80ef82a203be15a80ef81de07fe68e81ff8e2a07fe5d388ca82b334440acc17902b30b1c0acc91302b30d840accd0d0ecd006e684801b82b2006e00d813e839f07fc1f8415f9a22057e42e815f82be0dda0cecf9b033b234c7cc419ba252066e0cd819d862e06720bccbe102f3347c0bccbd302f32f940bccd0f02f30e340bcc179039f33dc0e7c6d9039f338c0e7ccf9039f084c0e7cd25039f073c1b1cd0d06c734443b341cf857e073e0dc81cf839e0d8e34d836282f31b640bc43c38db205e61f0817997a605e65f281799a1e05e61c6817982f20f0e15f83c397c20f0e68f83c3878610162f884059a3a101616b840598ca2b621f0cc211a2101c668f807180e20f821c6cbe1071b106468f425184a20e361c68d08833b46240ce440387fe100e5c68403987631ba1ffcd1107ff0ffc0824401987231ba149cd1105273084149c29302a508067f482019fd60806100840192763452149c29306ed0ffe0e98221926e0dda0bcc2bf02f31b540bc4125a38e0496110812487fb2e7c1fecc2b000d0d861b083fd9aee0d8a08ac78502290a0e13b8283850617c2171c0f905c71d9c171c0e705c702fc171c2e3031d0fee23183fb898214221fccd1507f324bc0e443f783ce0d2a1fac2b307eb0b2414443f398420f4a1f6c4a504a90b8e25082aa822b1e4408ac2e302290f86249850a87a72e9c1e9cad918c90ebe4d683af93660ebe68983af8c36349219dc5910677154c2f842538be6094e2f882538b22086a025c25300970a24025c04b0591025606185f0809b013404a41a98b2a0cea0cfc913033f15846874107851e041e1f68284813b067c04ec3af020d007600e809c833300740d44003833e000a0bbc19f02ed04b60cf812c83030ebc0c04027804e06620cdc3e1033506561d78194833b0f4c0ce431787c20c5a05cc19f01730ebc05c43f1875e3d7a1f7c3af1ec1007e00f8f7a807b129401ec03d07d10fb604783ed809e040a1f5c85d1a210fa625583e9895232ca1f3c0d702010b2616485f087cb2f4c1f2cbd50509076e15081db9a4a076e4dd81db9366076e68981db83b634521dcc2bf05e710640bc40d99a4a036661a8382812b025406c422d856e08b6080822d987a08b20c8c23905e5008e018802382ca008e0118d2682f315842f8413998fa32da059c3b90165007600f801d832200767c0801d9efe007600e81399ece04e66c18f68804f067c013c02702733c1409ccf03027304e40bc43d5a1f60f561ea90fc87c3453c1f0c3a322a10f4e8db83d3818646d200fc01f075f3d541d7c1e91ead067e71a819f9c66067e1d7819f8e2e343a00ecf79003905e60cf8178871b0e341e9c3d31a390f7e20b825b84b6347a1cad0a3072b0e54852425b8162096a0c2c1851a490f7601a826887b72b64633438b9a120e2e1c5802e87b310541ecc4a50a0d0f5e25480ba87970b6c1e5c3cb0be90f4600b8d268667129419943bb8abe0cfe21085f081c717d4071cda10bf100ee150803a81bb0374071429d89660a72197c55b07a10b2616d82c98bea0b262a983ca849b3454126c2c9077503be2af824c80e701cc077c32f01dd09468518251873a4292077c0ef04a30cfc128c25107af03cc08243d5a1ce0f566d190e487a7428c1e9c9ff21490f462a78102879f2e2c1e7cb9702090f3619e8d128797025408140ef867e03ba1e4cc7519710f1e58b83c7962a0f1e68683c7894a347a1e2c11702010f0e2b2824c878331d465d43bf97920efe5ed8104807700ec69243bd9a4a0ef619a8d14877708f40fa43b98b32347a1c6d0a3071b0e3485242479f36091e1238f98876f31ec1dbcbc719750c7e5d3831e876b34441dac931076b21541bb4293926e0ea20afc15f05270a4c68a40e781ce0ed63b38d0c876723841d9c8db020907a60f48d1081c7038c632426f8e0a09be38a826f9a1209be0598d1c835706ac68e40b39a3e02ce20b80b2828301a40a041c39746070a133c26f04cf099c1d8c2a11a49092e69d824b83d6092a1b9c373036102fe3b380bf8eda02fe05f8d0c875f38cc1d7c06b1c6908067f48201859a3faa0e1c2d703872e840e1c2270387070c68e411b9ed2046e1008f66822b046c08ac11501fd01d65d38075863e01d2059cd1f016702cc12d43ad984a0eb65cd8c6484b7096c68f41bb837634421bfc0ad06fd08ee0f9823a875730d417343a9971a0ea65cc8104874f30941d3cb99074f27cc00343a58a8e0e962a9810281d33194074c0e918d50d7e57d835f97c232fa12bcad904ad0c7e2108d1c83f72ca418f41bb906206ee40f81bb9a1a06ee25480e6828714340a1cd9f0a15011e0238143828606ea0f8c1f103f707ec081432984323452192c041064b00d417543239862) (ReplayFast.packedGroup 6 0xb6686802d906200b663e802d9a2a00b6016811f97c2047e68f811f894a047e04e811f849e3422016c0d5005b33e4016ccb3005b30846884005800a00b667c802d823e00b6016812199f204860e88d10823f035408fc02d023f32cc08fcc211a2100b6478802d82c600b61f583c2800b0014016c06f005b3494016c003005b2b64016c82f005b207c016cd0d005b20c4016ccf9005b3444016cc21005b21b4016c859005b3424016c02d023f03ac08fc0d5023f31f408fcc79023f32cc08fcd15023f074c08fcbe1023f03a408fcd1f023f1afc08fc333023f118c08fc46d023f129408fc0b1023f08c408fc2ab031903ae61080eb854203ae00280eb95b203ae68680eb99f203ae65d80eb997203ae05a80eb979203ae1df80eb878e03ae68f80eb875203ae07480eb823e03ae0ec80eb816203ae63780eb8c7e03ae0758121831a048661d83dc805b21b4016cd09005b2164016cc21005b0014016cd0d005b33e4016c121005b32ec016ccb9005b02d4016c3bf005b0f1c016cd1f005b03a4016c11f005b02c4016c02d024701040c6412190b204866108121800a048667c812181aa048663e812198f2048665981219a2a04860e98121875204865f0812181d2048663781219a3e048661d8121823e04861658d12823f1aec08fc1c50665037e893819a80df01bc06fcc211a2102e61618162816b2f8405acafb196d01be03780b59a2a02d640f80b59a1a02d641880b599f202d605a80b987d202e206dcd1301b730d406dc37f062d02e668680b9849e02e668480b981f202e6057834e813f027c68840b580de02d640f80b5906202d65f080b59a3e02d668680b5894a02d668a80b5813a02d61278d08813b343404ec0f9013b02c41a7406f800601be56c806f99f201be63a806f80de027665d809d97b602765e4809d813a02d606d83fe81431b4c179409d979202761df809d87520bda037cc211a21006e0a680b480073474001c06f00070274001cd1d0007006c001c00301433494050c06f014311d4050c0a10173308468840a199f2028665980a1997602860ff80a181aa028663880a19a2202860e9809f8142027e3b98100813b11d404ecadf013b33e404ec0e9013b3084688401b9a3a006e037801b9b3e006e40f801b9a1a006e5f0801b9a3e006e252801b97c2006e5f2801b9a1a006e12d801b849e3422001cd1d000701bc001cd9f0007207c001cd0d0007000c00dcbe500372f8400dcd1f0037129400dc25b0037093c6844003903e000e686800399f2000e001801b87d2006e6108d108007000c00dcc211a21000e40f8003905e000e418800380de000e56f80039a3a000e23a80039b3e000e230800388d6000e0a080038312000e23b80039d9e000e8f18003a1a2000e782800399f2000e0b38003a3e6000e65980039976000e0ac800381aa000e16f8003800605a2005c1490319000e63d800398ca000e635800381d2000e0ce80038446000e88f80039e5a000e013800387de000e00f8003a306000e6888003a006000e127800382a2000e1008003875a000e0e980039726000e06f80039f02000e04f800386ee000e0508003824a000e85280039f22000e6898003a03a000e3b980038f36000e4ce80039332000e35f80039f56000e08d80038202000e75b8003a086000e7758003858a000e0cc80039eea000e065800382ee000e001800b8036002e18c800b9f1a002e85c800b8306002e097800b813a002e05c800b8602002e7d3800b87e2002e10b800b82e2002e7b8800b9ff6002e7c4800ba026002e7d1800b85fa002e0b7800b82da002e0c9800b9fee002e7f9800b8016047e807811fa016047e187811f85f2047e17a811f82fe047e0ba811f8246047e090811f823e0a0e8588283a15e0a0e8568283a18e0a0e8618283a17e0a0e86e8283a1b20a0e86a8283a1ea0a0e878828380020a0e0d2828383360a0e893828386220a0e0d1828387aa43aa0c4cd0d031333e40c4c18905070fa4141cc211a21062668681899a2a06261558189849e06266848189815e06261908188828311ac0a0c4610283367c0a0c47502832b7c0a0cd0d028333e40a0cd0f02830504141c3e9050732ec141c0e905073194141c2d705072e6c141cba305071afc141c15105073454141c2ab050703e4141c283031905066108d1080df3474037c82f00df207c037c83100df0504037cd1f00df2f84037c35100dd0d862b28d0e82732bec09c43519a1a0d4667c83519a220d46610835187d20d4621080f6869f06341a7cd7304a9054663d83fe81ef143c07bcdb70a0d01be0a0806f9a3e01be5f0806f99f201be692806f9a2201be610806f83a201be638806f80de03de68780f790ba03de48980f786ee03de3d380f782a20d3a037c14100df347c037cbe100df3444037cd2500df0a6c037cd1500df20bc037c81f00df3434037c24f00df3424037c83100df0c84037ccf900df3084037cd0d00df0fa4037c06f01ef02bc12a406f9a1a01be1f4806f9a3a01be07b806f9a8201be0c4806f855601be086806f884201be2b2806f80de06aa0ffcc3303ff2b0c63541419a3a05060ff81419226050668781418aca05060a08351849e3422194c3e7070d0c5e1d58d12858f31cc080424f9a221db20ffc83103ff207c0ffcd0d03ff20bc0ffcd1d03ff0f640ffc4a503ff)) (q (ReplayFast.packedGroup 6 0xb3c174c3951a110b2e67c82cb83720b92157cd0f055f0abc165c3d30597278c165c1b906ad0b1630b818485871664161c41900950afe19582bf83720afe25480e6829b1db40a6cd09029b1dcc0a6c767029b1d740a6c0f9029b02bc0a6c0e7029b05340c742ad9a1e0ab668882ad823e0ab65e382ad876a0ab619c83f681ff055407fc2bb01ff03fc150c619038105360a682a183920a861e282d4834b31f40d2cc730779068e1a481a381360a2a06fd0ef01bf43ac06fc1a501bf068c06f429da2420a76216911e8507345c141c389050702f4141c9b502b9087e65c821f9bd232ea077cd0f01df087c077c0ef045d09c668b827199d20e6a134ccff196508b619e822d845a344a119c2330715099e0b082679a7a00c212fcc7306bd096e2cb80e284b3032412cc1df06e5093e125824f849e0ec20eccd0f03b301a40ec42539a1e094e19b82538826094e21582ec83ef0f1c0fbc4a503ef12a40fbc1f71a3d093e1b4824f8192093e677824f8736093e125824f9a2a093e4e5824f869a344a0edc36703b7077c0edc1db02c5092e064824b86d20e2211dc6bb1a4908c6288823187461ef200acd25002b06fc00acdf10701003e0078015802a349a115ccff0361087e0ef821f855a06c210bccf1042f06c410bc39b042f077c10bcd15042f072c1474213826e084e0f98213820e0572102c2051a290846155821181fe084668a8211829a081663a8205936608520ecc569044d007e00f8f928313007c7c84027804e0fba064c8310193032468b4073807601ca023c24b1a1d010e021804682f3247410f417190ca0ff20b7c6bd040905b60bc8d1682cf0cb414e415199d60c7208fc865023d0506136814184f2050617085f8827b26cc037408b9a26022e4d6808a81830d0c060c0c1068104be13383768247344c091c36d0247364c1b2408b925e022a090c6d3077503de07b8d16823f2f6408fc9f307f903de48e81b081e30944078c2e91a3d03be12c80ef80fa0a1206acd1701ab20bc05ecd17017b26b41c4409f83ae027e13d809f998a01be692806f85420702020cd17008326ec1c4403783be00de15f81b0806b349401ac1c1006b37041b5402b805617c2019c23b1a2500ae6e085f6800f0744003c0d5196500165f0800595f632ca001ccf90007207c001c82f000720c4001c003000b2b64002c06f000b0014003cd11000f093c003cc21000f3424003c035000f0744003ccb3000f03e4003c81f000f20bc003c831000f03bc003cad9000f093c003cd09000f00d4003cd25000f03dc003ccf9000f3444003cc21000f0104003c82f000f207c003cd0d000f0fa4003c24f000f3424003cad9000f20c4003c937000f24e4003c3a9000f31bc003cc65000f1aec003c033000f080c003c09f000f02bc003cc39000f032c003c7a7000f0634003c3ff000f001c015c3a7005727f4015cd1f00570ccc015c47500570d14015c42d00570294015c02b006f00fc01bcd3b006d00ce35d803395b200ce686803390e200ce0e98033987200ce0788033820200ce05e8033961a00ce68f8033816200ce1998033831a00ce23a8033821600ce1b78033885a00ce019811f807e029207bc0f71a2903be67c80ef9a2203be61080ef9a1a03be56c80ef849e03be68480ef806a03be1f480ef98f603be68a80ef81f203ba07bccf901ef344407bcc2101ef343407bcad901ef093c07bcd0901ef00d407bc3e901dd02661a78d0c802f131400bc4c9002f343c00bcd09002f092c00bc227002f08bc00bc28d002f005c04cc05f013307e404cc09901ef002c15d40ef9a1a03be07780f7815e0952077c3211a19019e1d48c6e80833444020cad900830ddc020c8590083074c020c75d00831dcc020c3a90083100408040359a2200d661080359a4a00d6686803599f200d65ed803597ca00d65e4803597c200d668f80358d7e00d62528035842200d620c8035816200d625d8035898200d607b803584be00d60338035846200d607f8035831a00d60208035806a03be6b980ef9a2a03be1ff80ef880603be5c680ef81d203be68980ef84e203be077811f82c6047e150826881ef04f407bc2d701ef067c632407780ee03de2ab825281d71694075c587042500ce38380338e3200ca05ccd250173132405cc3550381026668780999a1202661cf809880173434005cd270017023400540b5898a349a052c3fb014b0b54052c0f7014b142c052c4bb0389026668680999a12026601080998132029605280b5811a02d614b80b580a608aa010c021031902761b7809d9bca0d12010cd0900430594010c02f004300c4010c05f00430084693402d80820f72002c06f000b3494002c003000b207c002c831000b20bc002c005005b00b404ecd0d013b33e404ecd11013b308404ec0b5013b035404ecc7d013b32cc04ecd15013b2f8404ecd1f013b129404e40b59a2202d661080b586ee02d612780b59a1202d667c80b5816a02e665c80b99a3e02e61e380b9813a02e668a80b9927602e649b80ea805b000c016c005005b080c016c06f005b3494016cad9005b207c016c831005b33e4016c02d017302d405ccd1f0173047c05ccd150173048405ccbd301732f9405ccbc901731afc05cc29301730ee405cc0b90141048667c812183a2344208fcd0d023f129404ec24f013b0274684402d903e) (q (ReplayFast.packedGroup 6 0x253c062c205018b0b74062c01b018b044c062c391018b0e84062cd1d018b29d4062c0c1018b0d1c062cc07018b031409dc0cb0705019609d8065857e019667a806582760196032816b82d605d66928175866a05d668a817597a205d63b981758eba05d609c822c82d72f440b5c16b02eb0a6c68a416b827605ae02480648277019409dcd1702770a7c09dccfd0277092c09dc0e70277308401e4133988a0b9a032c13300cb12a4032c065027706bc073406580ca04ee099813b895204ee3b6813b9a1204ee15f813b815e04ee073813b9a2e04ee0de813b8ce2098a099c065026709ec099cbd1026733d40e8412985d2073a07fc2e9027503ae0f080eb83d6040a06fc05502b9022669280898942022609482d4810b3424042c03f04e501fe001816c80cb01fc032c2bf00cb037c032ccfd00cb02fc032c065010b03ac042c07f010b12a4042c0df010b1db4042cd09010b1d9c042c773010b1d74042c0f9010b0a8c042c255010b03dc042c1b1010b05b4042c259010b343c042c263010b0794042c59f010b0a3c042c08f010b0214044c1cb011304cc044c10701133454044c179011308bc044c28301133474044c2d70113075c1ed40858112021611780858106021604281c680cb02fc03240ef85a23472032c0eb00cb01fc032c4a900cb037c032c76d00cb3424032c76700cb03e4032c2a300cb0954032c18700cb06dc032c1a700cb06d4032c2a900cb0964032c0f700cb245c032c26300cb343c032c59f00cb162c032c1e500cb0a3c032c02500cb03bc032cd2500cb019407fcd1501ff055407fc14b01ff08f407fc1cb01ff03fc0b5c1c502d70cbc0b5c61702d7180432640ef81ee03be02080ef842e03be09b8d1281d71b3403f408f99e2023e610808f83fe023e080808f95f6023e63980ea80ff037c03fcbd100ff01fc047c1b9011f023c077c3c701cd023e67e808f984232ca03fc0df00ff2f4403fccfd00ff1db403fcd0900ff1d9c03fc77300ff1d7403fc0f900ff03bc03fc17500ff0f1c03fcafb00ff040403fc17d00ff032403fc1b300ff06dc03fc1a700ff06d403fc2a900ff096403fc0f700ff245c03fcd0f00ff079403fc0af00ff061c03fc16b00ff02bc03fccfd00ff03dc03fcd0f00ff079403fc28f00ff009403fc28500ff023c03fc11700ff076403fcd1d00ff0a6403fc07f02ff01940bfcd1502ff08f40bfc32f02ff30840bfcba102ff089c0bfcc6f02ff01ac0bfc0cf0f7901966878065817a01961d780659a2601960e38065838201960f7806580ca05fe02d82ec80ff0a1403fc28f00ff023c03fccfd00ff03dc03fcd0f00ff0a5403fc04100ff345403fcd1300ff055403fc14b00ff0aac03fc23d00ff04dc03fc1c500ff0cbc03fc07f042d05f60ba817d878e039a0baccfd02eb308465940ff9a4a03fe0a580fe82530aec15040ef81be03be5e880ef8ee603be3ae80ef825203be1e380ef95f603be08080ef81de05d606480e681df045c077ccfd01df1db4077cd0901df1d9c077c0f901df03dc077c1b101df343c077c1df01df245c077c0af01df0794077c0e701df061c077c26301df13f4077c0ef02d730840b5cac302d7070c63240ef836203be0ef80ef851e03be04780ef9a1e03be35d80ef9a4a03be14a80ef808203be68a80ef9a2603be15580ef847a03be09b80ef865e03be0e5807f81de01fe03f8112825333f4094cc211965046e300811b8556046e68a811b8736046e1c4811b875e0702075cbd1197d037e07580de81e307fc08040eb8db2345a06fcd1701bf06e41ab402783d20dda00acd25002b271400acc450029007e20c801f8d7e03aa00ec1291a1d00060138001803a000600f8001840200060788001853a00067d5800185a600067fd8001a0260006178800182fa000618280019f0200067bb80019f1a00067d38001846e00067fb8001a01e000617f8001832600061868001a162000618d8001830200067c480019f4600060b580019fe60006805800185f600060bf8001861200068578001a192000686e80019a1e000608d800182ea00061838001a15a00068628001a1b2000687a80018002037e0c480dfa17e037e1ea80dfa1aa037a08dc201023506260138189803e062600e8189853a062607881898402062618c81899f56062616981899ff60626809818982fa06261828189861e06267c081899eee06267c681899f4e062611b81899fee0626807818985fe06260c98189861a06268588189a18e062686e8189862a06266878189830206267c481899f4606260b581899fe60626805818985f606260bf8189861206268578189a186062686c8189a1ea06261898189833606268938189862206268788189a1aa062685f8189a15a0626183818982ea046e17a811b844a046e80d811b8416046e08d8189832a065a00ec01f003b066400ec189003b345400ec01d033b06747d84189803e06261238198803f009c00fc01f03133dd40c4c2510313344c0c4c189059f046c7bf4251804e094600f82519eea09460c4825185b23e02100c2011a2103c607882519a3a094612882cf859e347a0cccfab033107be11381ef83de0cba14ac2951a2d0be645d82f980d6089a17bc1b905ef345c17bc9130369059613f816582ca0bce20582f38836349a033cad900cd009e01382e99e5e0ba60648f2c859f) (ReplayFast.packedGroup 6 0x1d663a80759a2a01d63b980758eba01d6638807584f601d60178075827201d63b680759a1201d6056807587d201d608e807582e601d603a80bf8ac202fe2a380bf8aa602fe68780bf817e05d60a18175849a04ea0b9cd1702e733a40b9cd1302e726ec0b9c2a901cd050e3b3814381f2050e05f814385ee095203ec07d0be1021e6878087845e021e69d822880eb00bc03ac75d00eb1dcc03acd1700eb04e403acd2500eb33a403ac21f00eb1db403acd0900eb31c403acc7500eb345403acc7300eb040403ac76700eb02b403ac3e900eb047403ac27b00eb03e403ac0af00eb093403ac0e700eb061c03ac1a700eb06d403ac2a900eb055403ac14f00eb052c03accc500eb071403ac075010f244c043c8f3010f343c043c377010f0794043c2cd010f08bc043c1f5010f07e4043c26b010f094c2f84075815e01d6561807598de01d603a80879a1e021e0f28087850a021e0b980878b26021e09b810280eb0c7c03ac075010f2e9c043c5f3010f06ac043c589010f164c043413b839604ee081813b8b120a2208ecd25023b345c08ecce9023b0a7c08ec2a901cd02b606180ad97b202b65f080ad824202b615e80ad856602b668e80ad859202b605780ad839a02b614280ad83ca02b60f680ad9a1e02b61bb80ad839602b638a80ad823a02b608280ad815a04ee18f834a82731b4c09cc6bf0273349409cccf9026b3084089c1ff02270b1c10f410b856a03d2084c2671a1103d606180f597c203d62fc80f585c203d60578284819b10b404a40c583da0a12032c0e300cb17e4032cd1d00cb151c1e9402f80ca00be196802e802f169400b402f80ca00be193802e818331f4060cafb1969023e689808f856e023e62382e6807b283c04e402f97a200be032802f8eda00be684802f8ee600be3ae802f9a2e00be67e802f805e00f6064803d836600f612c803d81ee00f6687803d864200f60f2803d9a2a00f609c803d820200f6085803d9a1e00f6064803d83b200f668e803d853200f60e1803d807a023e0358336807b347401ec7bd007b033404e402f8ee600be3ae802f97a200be68b802f99fa00be0a1802f9a2a00be09c802f820200be047802f818a00be3b6802f9a1200be3b3802f81f200be057802f805e00f60d8803d82c600f63d4803d8f4e00f63cd803d905e00f6416803d903200f601e80c183ca030661080c19a2e030667e80c197a203061f480c1996603061db80c182d603060c680c1818203d612b80f59a3a03d635f813a818326bc060c6bb018304ec060cd1d018329d4060cba1018100f63b9803d8eba00f65e8803d99fa00f609c803d820200f6610803d9a1e00f64d9803d99fa00f610f803d876e00f60b5803d84f600f6432803d90aa00f60d6803d879e00f6082803d8d7600f61d7803d86a600f607a803d81e600f60e0803d89960dd2017cc21005f03e4017c76d005f1d74017c767005f050c017cd15005f1dcc017cbd1005f345c017ccfd005f04e4017c101005f3424017c0af005f2474017cd0f005f0794017c1df005f00f4017c18d005f00bc084c7a902130424089c1530227095c089c2d7022704d468e41099a2e042648e81099a1e04260a181099a2a042667e8109876e04265e881099966042607c81098eda04263ae81098ece042604781098ee6042609c8109820204266848109815e04260f28109807a04260c68109805e04264178109903204263d381098f52042649081099222042635d81098276042668e81098226042653a8108805f345c017c91d005f343c017c1df005f33f4017c02f02173084085cac30217070c632402f9a2e00be67e802f923a00be687802f871200be4d8802f924200be488802f83be00be5e8802f827200be684802f83b200be68e802f94ea00be14c802f984200be659802f876e00be0b5802f838600be637802f818200be065802f80d600be085802f93ee00ba0b5c21f02d726341bb403d9a2e00f667e803d984200f20a1c32100c9023e68b808f99fa023e692808f8286023e68a808f8736023e4d9808f8f52023e3d3808f811e058a0a1c32100c9031668b80c599fa03163b680c59a12031614f80c583b603161c480c582c603163d480c5923a031668780c583ca0316062814382a6050e16b81439742050e68e813580d2089a062c76d018b3424062c0af018b1d9c062c0f9018b031409ac135031904ee684813b80d204ee042813b828604ee017813b87220aea09ac773026b1d7409ac065026b2f4409acd17026b33f409ac29f026b058c09ac321026b345409ac139026b040409ac76d026b342409ac91d026b343c09ac1e5026b0e2409ac911026b206409ac82d026b1e9c09ac7a9026b076c09ac1d9026b347409aca75026b308409accb3026b0edc09ac11302132e84060c13501833474060c09d01830304084ca0f02132824084ca110213295c084ca4702130414084cd290213029c084c0a902131f6c084413581c204d607280c082273474089cd17022733f4089c3b702270ddc089c93702272e84089c0670227032c04e40c59a2e031667e80c5984200f2047c773011f1d74047c065011f2f44047ccfd011f0c84047cd15011f04e4047c101011f045c047c76d011f3424047c0af011f1d9c047c0f9011f3494047c08f018b04d4062cc75018b0f1c062ccbb018b0634062c207018b))))) (q (q (q (ReplayFast.packedGroup 6 0x160dc800599f200160028073845a0e1201dcce300770014078401b8022006e36c801b8372006e3b6801b9a12006e3b3801b8ee6006e3ae801b81f2006e03a801b85ae006e2b0801b8a8e006e2a9801b8abe006e687801b9a3a006e38a801b856a006e1ac801b870a006e028801b8076006e057801b81ce006e05f801b815a006e1e3801b8942006e68a801b803601ce4a88073929e01ce055834a8037151c00dc5610037343c00dc2d70037157c00dcd1d00371c5400dc2b50037014400dc0af0037154c00dc0bf0037345400dc03b0037047c00dc01b00e7030c039cbc700e70734039c0fb00e70754039c34b00e7344c039c9e300e501d60088075856a01d600880758db201d60dc807586b201d66108075805e01d600880758db201d60dc80758eda01d668480758ee601d63ae807580ea02166928085821602160b780859a26021604280899a2a02260608089935a022649780898202022615b8089987a0b9a042cd25010b0044042c6d9010b06e4042c335070901d60088075837201d63b980758eba01d66748075843e01d663a807598e601d668a8075820201d608b82e280231db4008cd0900231dcc008c75d0023345c008c139002301d4008c011010b33e4042cc21010b087c042c27b010b0214044c08901eb0b5c07ac15301eb056c07ac7a901eb2b6407acac301eb075c07accc701eb0e2407acd1d01eb040407ac29f01eb155407ac00701eb001407ac18501eb030c159408584f6021661080859a2e021667c80858eda021668480858ece021607c808583be02160ed808584b202160d8808582c602163d48085999a0216635808583ae021604f8085815e0216158808581ce02160e380858982021605680859a1e0216170808585aa02161e98085810a3472044c01101133084044cd17011333e4044c21f011309ec044c07501131d74044c773011300bc044c13901131db4044cd09011303d4044c00701130fa4044c101011307fc044cac30113054c044cc6b0113033c044c0e701130324044c1b3011306f4044c24f0113022407fc7bd01ff22e407fcd0f01ff090c17c401198420042055c0f901571d9c055c76d01573424055c0af015702b4055cd1d01571c54055c77301571d74055c14d01570724055c38f01570854055c10101570a64055c0ab01ff31ec01e40119a2e004667c8010811f344c047c9ad011d000607f8000813b3ad404ec7911d6d025e687809780a6089a021c147008500f668e803d823e00f203ec2b3049101e615e8079856601e604b83a48037343c00dcd1d00371c5400dc11f0037030400dccb50037040400dc299003731ec00dc1170037027400dc01b00f3283c03cc10500f324dc03cc85500f30e3c03cc0ab069500f619c803d807a041200cc053003101462b08051833e099201ac5b5006b104c2f9401180ea00463ae80118ee6004668b8011827200463b380118eda004607c8011843e004613d801180f2004663a8011802200d60ef803583b600d612c8035836200d60b18035905e00d61d78035935a00d60e38035806a01462ea80518992014605280518b6e01462da80519a1201460578051857201461708051815a014601f805182920146192805187a20582013cd0f004f1584013cd17004f0324013c2a9004f02f4013c29f004f2634013c3af004f344c013c089004f009c028c03500a31694028c4e300a3139c028c64d00a301f4146401180f20046008805183ee01460738051836a0146154805191e605aa008c0f900231d9c008c76d00233424008c0af002302b4008c21f002301e4008cc75002309ec008c07500231d74008c773002300bc008cd17002304e4008c11d0023039c008c0c9002306dc008c1a700230aa4008c0bd00230a7c008c3af0023071c008c5b5002316dc008c5ad00230b84008c28500230a3c008c59300230094008c21b00230134008c1070023349c008c05100230bac008c01102c10476057811d87d20476061811d81ea04761fa811d839a04762e8811d89ba047607d81228033055c00cc01902c102262f9808989ce0db203ccd1500f3047403cc21f00f309ec03cc75d00f31dcc03ccd1700f304e403cc76d00f3342403cc76700f303e403cc0af00f302b403cc14b00f301e4044c1db01130964044c08901cd01e63b680799a1201e605780799a2a01e603c812f8ac204be2a3812f8aa604be687812f817e04be0fb814280f31db403ccd0900f302bc03ccd1500f3047403cc21f00f309ec03cc07500f31d7403cc77300f300bc03ccd1700f304e403cc0f500f332cc03cc3e900f32bec03cc0e700f3040403cc0c900f306cc03cc1b500f30aa403cc29f00f301e4097c143025f23cc097cd0f025f04ec097c135025f1e34097c791025f344c097c61b025d04ee684813b9a1e04ee0f28226826b01a409ac06b026b347409ac2990f7901e603c81358b26031203cc0bf00f301e4162411d843e047603a811d8eba04763b9811d999a0476639811d85520476080811d822e0b8a03acd1700eb1dcc03ac75d00eb349403acce900eb04d403acc2100e902b6056818e817f072c05fc13b017f078c14340ad9af2061a03acd1700eb349403acce900eb1dcc03ac75d00eb087c03acc7500eb31cc03acd1500eb040403ac11700eb01d4056c25905c501d669280759a2e01d66748075843e) (ReplayFast.packedGroup 6 0x6e07c801b9a1e006e158801b806a006e2cb801b8bf2006e015801b815e006e073801b83ca006e148801b8b6e006e215801b815a006e0d3801b844e006e01282ec802f09dc00bc2a3006d004e12f810080230cb4000cc210001003620c815e8013345c004ccff01a90016417822a80030014000c02f00031d9c000cf0500031db4000c77300031d74000c009000300ec000cd250003088c000c6bf00030c9c000c3210003410c000cd15000300ec000cd25000347cc000d1e300030684000c2df000305a4000c1250003345c000ccf90003087c000c3b7000331f4000c10100030274000cac30003054c000cc6b0003031c000c0cb000342e4000c001001b01240ee40039226003a000cd0f00030ac4000cd17000333e4000c15300030b5c000c0010007460c001cb05000720bc001c075000703345a840019a1e000668b800199f200060a9800185ae00060748001876e000683d80019a1200068018001800600067d8800182820006113800180d2000603180019a3a000686780019d9e00061d48001852600060bb8001814e00060548001830600067cd8001827e00060948001825a0002001cd17000733e4001c3b70007000c006c1d3001b05ac1c44009800a00261938009805e002600280098eda002668480098ee600263ae800981f2002668b800980120036057800d84da0036158800d85720036153800d9b1a0036190800d9a1e003668a800d80220036692800d802e00365e3800d801a004e63e801399f2087a006c1df001b004c006c6d3001b3424006c101001b00f4006c421001b157c006c109001b17ec006c5b50019004e68b801399fe0822006c421001b11d4006c117001b345c006c6d3001b0034009c2d1002733e412c400d82f6003616a800d8a1200360068013802609f200bcd17002f001400bc321002f345400bc011002f349400bc009002f0ac400bcd0f002f0a9c00bc2b9002f09b400bc76d002f342400bc0af002f077c00bc773002f1d7400bc0f9002f01d400bc017003733e400dc1bd00370b4400d40178182005e0808017822e005e36980179a12005e1e3801782f6005e16a8017996a005e63d8017807a005e23a80178842005e08480178a12005e00680178026005e26480b4801f345c007ccf9001f000c0d84009805e002600280098ee600263ae8009801e00260398009802e002668b8009922600265f0800982b20026692800980a2002636980098012009e140812080132174004cbe100130304004c03d00132f84004cc7b00132344004c331001332d4004ca4b00130a04004c009004f16e42fc4017801e005e0398017805e005e3b380178eda005e07c80179a2e005e5f0801782b2005e692801780a2005e369801799f2005e0018017843e005e0fb8017817a005e1c4801784f6005e01380179a26005e14f8017875e005e09e8017802e071a03acb0504d101ce002807386423452037c6d300df106419d40199a1e006600c8d08801f345c007c005001f1dcc007c75d001f0c84007cd15001f003c037c56100df157c037cd0f00df33e400dc21f00370edc00dcc7d0079003e68b800f99f2003e3b9800f8eba003e002800f8642003e68a800f80de003e060800f8202003e017800f8da6003e3b6800f9a12003e68b800f8022003e692800f8282003e01a800f815e003e3b3800f81f2003e10f800f9966003e1f4800f876e003e13d800f960a003e007801b9a3a006e01e801b8532006e013801b812e006e0c6801b8086006e039801b8b12006e2c9801b851a006e689801b803601d607d8075935a01d64978075817a01d615b807581ca01d607080758f4e01d6173807581960dba039c03500e700ac039c5f900e70a2c039c42b00e716dc095400f9a12003e057800f8da6003e076800f8242003e168800f8212003e2db800f8b26003e0db800f834e003e007821a80df0014037c02f00df1b4c037cd1700df0c84037cd1500df0254037c07300df139c037ccf900dd00f668e803d820200f614c803c80df0044037c21f00df0aa4037c27b00df0ebc0374073805e01ce68b8073800a01ce19080739a2a01ce00880739a4a01ce3698073818601ce2fc80738b4a01ce3b680739a1201ce0a08073815e01ce145807380b601ce09080739a3a01ce04a8073885601ce5e3807397b201ce01a80738ece01ce3b980738eba01ce07c807399f201ce56c8073843e01ce13d807398fa01ce0808073803601ce01e80738c3601ce05c8073812e01ce1468073804601ce6938073810201ce01280738c9a01ce276818c807b347401ec715007b00f4024c8550441006e689801b8116006e07d801b925e006e051801b811e0412008cce9002331d410f40058ee600163ae8005802200160dc80058db2001600d80059842001615a800580760016692800580e600165f08005800a01261728049845a0126024807581823452039c75d00e71dcc039c01b00e73084039c03b00e73494039c76d00e700bc039c01100e70ad4039c6d900e706e4039cd0900e7039c039c3c700e701cc03ac3e900eb32d403ac2cb00eb06941164073815e01ce6108073818601ce0878073850a01ce0e680739a1e01ce170807381c601ce68e8073855e01ce38a8073855a0f3201dcce3022500163ae80058ee6001600d80059842001601d80059a4a001600880058db2)) (q (ReplayFast.packedGroup 6 0xae059802b84de00ae68e802b8056013e56c804f974e013e0ef804f84b2013e637804f86a6013e002804f802e013e0b1804f92ea013e0168d248007000c68b404d800200fe2b0803f801a347a005c18d0017010c005cd090017142c005c0a500171314005c03f0017002c026c05302c1012e1ef8d1e808f1b24023c1a9008f1064023c595008f0144023c32d00950106196804183ca02da014cd0f0053153c014cd09005303ac014403d84c606f2002c0051a2d005e00b8d16805b344c016c61b005b0634016c02d014900ce2c680338b420a32010cd0900430794010c0b100430634010c043004300cc010c021007b0f8c145401b9a1e006e689801b9a12006e0f2801b806a006e01d801b8ac2006a01dcd1f0077168401dc39904fd00c616b80319a1e00c66898031846600c6684803183de00c60358031865e00c610e8031868200c60ae8031873a00c602a8030806f102c01bc41b006f342401bc0b1006f343c01bc1e5006f006401bcd25006f1aec01bc4a5006f344c01bc61b006f00bc01bc28b006f064401bc033006f063401bc1a7006f139c01bcd27006f024401bc23f020500ce021812a805f344c017cd09005f0794017c58d005f0f8c017c103005f07cc017c0df006100a668780298ab600a635d8029894a00a66848029816200a668980298c3600a60198029805e00a601480378192029201acd1f006b16340d1402f9a2600be30d802f9a1e00be2ad802f8a9e00be35d802f9a1200be081802f83e600be019802f83de00be0ae802f824e00be014802f80d600be02a802f806200be1cb802f822a00be15d82308027347c009c349002709fc009c09b002500ae68f802b9a1200ae058802b805600be2cc802f9a2e00be252802f80de00be008802f883200be369802f824200be1a4802f84fe00be190802f8bea00be16d802f9a3a00be049802f873a00be081802f822200be0f1802f851600be026802f848200be027802f805e00d6692803584e200d64d9803598ea00d60648035905e00d61c38035831a00d616e8332805f1b4c017c4a5005f345c017c035005f0324017c82f005f0634017c333005f00bc01bc2dd006f26b401bc92f071d00d601780359a2e00d64d68035925e00d605e803586fa00d664b803598fa00d663d803582e200d60808035856e00d60f38035820a00d66238986805f344c017c61b02b900ae2cc802b8142343a00bcce90431004e1cc801a80231b4c16140018002004615f80118026004668b80118022005e692801799d2005e0008017805e005e3b680179a12005e3b3801781f2005e25480178d9a005e0158017815e005e19680178b2e005e07380178546005e0568017804e005e12c801784e2005e6878017857a005e68a80178616005e12280178d12005e0418017840e0192009cd1700270044009cd25002733a4009c001002700bc009c76d00273424009c767002703e4009c4a900271b34009c0350027004c00bc0af002f165c00bc0e7002f0a8c00bc0ad002f009c00bc1b7002f069c00bc259002f0aa400bc271002f010400bcd0f002f0af400bc285002f0cfc00bc5f9002f17c400bc29f002f345400bcd13002f009400bc05b002f0c0c00bc30b002f07b400bcd1d002f104c00bc4e7002f02fc00bc689002f013400bc3f3002f349c00bc11b002f18a400bc11905d5004e68b80138022004e692801399d2004e3b980138eba004e00b80139842004e0ff8012802f345c00bc001002f12a400bc011002f349400bcce9002f00d400bc143002f343c00bc0f9002f005c01bcd17006f000401bc4a9006f004401bcd25006f33a401bc035006f050c01bc02f006f1b3401bc76d006f342401bc767006f03e401bc037007717c401dc42b0077104c01dc03b007b345401ec271037500ee254803b9a2e00ee674803b807600f6689803d808206ea01dcd0f0077021c01dc1f9007707f401dc03b007b069c01ec297007b023401ec14f015900ee12a803b831600ee0a2808c806f00d401bc001006f12a401bcd17006f004401bcd25006f33a401bc76d006f342401bc767006f1dcc01bc75d006f03e401bc58f006f161401bc01b006f344c01bc041006f26ec01bc0c9006f1e6c01bc82f006f062c01bc0370077345401dc3f9007724bc01dc133020100de254803785a200de68e80379a2600de692803782aa00de0a58037838a00de086803783f600de6108037986a00de06d803781b200de0df803781fa019a01ac32d000100460088035800200d601780359a2e00d63b680359a1200d607c8035895200d60578035865a00d60738035854600d601a803799f2096201acd17006b1acc01ac02b006b0cb401ac0af006b165c01ac027006b343c01ac4a9006b0a1401ac2bd006b0acc01ac07b006b0b8401ac3cb006b096c01ac4e7006b347401accf9006b0fcc01ac389006b01e401ac29f006b1a2401ac6350d5d00ae16b802b80a200ae107802b99f200ae1eb802b95b200ae17b802b86c23472008c001002300bc008c6b30023345c008c76d00233424008c4a900230044015c32d0057165c015c0e7005700ac01accf904b100ae057802b818a01f2013c2b104c1006e023828c8023004400dc001003712a400dcd170037006c013ccf90285006e008801b8002006e254801b805e006e359801b8eda006e684801b8ece) (ReplayFast.packedGroup 6 0x2e058800b8ece002e3b9800b8eba002e07c800b8712002e0b1800b83b6002e125800b905e002e009800b922e002e48e800b9a1e002e252800b8642002e0f2800b831a002e00c800b808a002e00e800b8516002e02c800b804a002e0b2800b872e002e179800b9a3e002e687800b9a12002e058800b83ca002e00c800b8016005668a8015894a00560c68015802e00566d880159a2a0056692801598ea00562878015803600560fd801587f2005600a8100802f347c00bcd0f002f342400bc0b1002f079400bc019002f002c00bc4a5002f063400bc01700433494010cd1f00431294010cd09004302c4010c06d004301c4010c01b004324bc108400b9a12002e0f2800b894a002e058800b8d76002e00580178836005a005c6bb00173424005c00b0043017c069401d800200762cc8d1e802f102c0104011800a004667e8d16800b0014008c0030023345c008c29f00231db4008cd0900230004008cd1f002302c4008c76700231dcc008c75d002303e4008c3890023076c008c24b002320bc008c4a500231b4c008c41900230264008c18d002301b4008c50b00230114008c03900231664008cd1700230a7c008c2c1002317d4008c06100230174008c69b00233494008c35b002307ec008c35d002304c426a400599f2345a001c76d00073424001c0010007347c001c0b100071d9c001c77300071d74001c0f900070014001c00300230024008ccf500233424008c0b10023005c008c013002303dc008c16d0023343c008c0410021004e064801280230134008cd09002302c4008ccf50023005c008cc2100230794008c23300230f94008c28500233474008c00700231634008c5a100232e84008cad900231294008c101002331bc008c2550023075c008cc3d00230324008cd13002303dc1094003800a000e3b680039a12000e00080039a3e000e05880038ece000e07c8003800600260dc83ec80073424001cd1f000702c4001cd17000733e4001c0170007000c004cd09001302c4004c0471a2d000e68f80039a12000e05880039a2e000e67c8003802e000e00480039a1e000e0018010802f345c00bc2590027129412a40098da600fa002c001000b347c002c773000b1d74002c76d000b03e4002c02b000b0014004c327001319ec004ccf500133084004cd09001302c4004cd1700130c84004cd150013004c004c91d0013343c004c1e5001308cc004cd1d00132e84004cad9001300246374013802e08ea004c6bb001333d4004cc2100133494004c29b00130f24004c9b3001331d4004cc3300133014004c0d1054900161938005865a001668b80058056001667a80059842001619080059a2a001600280099a1e002607b8009923a00260248009974600263d480098f4e00266378009803a00261a9800990ca00260798009820a002663d8274800b00ac002ccf5000b03e4002c76d000b3424002c001000b347c002c0b1000b0134002c1e5000b08cc002cd1d000b2b64002cc21000b2e84002cc6f000b075c002c321000b3454002cd17000b1d74002c4a5000b008c002c005001320bc004c00900272a04009c1df00272474009c38900270a54009cd130027004c014c4e90053027c014c091005332e4014c1ef00532bdc014c20d0053018c014c0cf0269004e68f80138052004e14580139a26004e6848013806a004e01880128053344c014c58d005300c401940238002008e68f8023894a008e015802399ea008e07c80238eda008e68480238162008e19080239a2a008e68b80238ece008e3b980238eba008e0118029837a00a600b802982c600a66928029935a00a620c802c804733d4011cd090047347c011c0b100470134011c1e5004708cc011cd1d00472b64011cc2100472e84011cc6f0047075c011cd150047345c011c1df00472474011c03b00470324011c1b70047069c011c0bd00470a54011cd1300473494011c137004700bc011c28b004700a4011c40b0047139c011c03700470e4c011c3990047016c01140299a1200a668f8029816200a614580299a2600a62528029806a00a60148012805f344c017cd09005f0794017c137005f02c4017c58d005f1684017c033005f00bc014403b923a00ee0ef803b9a3e00ee252803b99ea00ee610803b9a1200ee058803b83ca00ee119803b9a3a00ee5d0803b98de00ee68a803b809e00ee145803b8076010e14d80438792010e4d9804398ea010e0a880439866010e5e6804387660ca201dcd090077347c01dc0b10077129401dc18d0077077c01dc1e500770a2c01dc0250077010c01dc91d0077006401dcd25007700ec028c41b00a3102c028c02100a308e4028c23500a3015c028c32f045d00ee0f2803b8076014601a80518a0e014628580518c9601462628051845e0146113805180be07c2027c1d7009f3424027c1e5009f02c4027c0c3009f1684027c007009f0a6c027c101009f3494027cc3d009f344c027c137009f00bc016404d80fe345a015c6d300570c9c015c0010057347c015cd17005733e4015c04d0057343c015c02b009f2174027c913009f000c027c203009f06f4027c005009f12cc077402b809a00ae3b6802b800200ae3b3802b8ee600ae3ae802b81f200ae190802b9a2a00ae68f802b8b3200ae687802b9a2e00ae67c802b984200ae684802b816200ae252802b8832))) (q (q (ReplayFast.packedGroup 4 0x160588005801a00160098005800a002e001800b9842002e005801181ee004612b80119a1e004668e801183ca08ca005c00300170014005c0f900171d9c005c00100171db4005c00d0017347c005cd09001702c4005c013001706c4005c1df00171294005c41900171afc005c00b0023343c008c01f002301dc008c2ef00230784008c23300233474008cad9002300440a9400d800a00360068015865a005600180158eda005668480158002005668f8015816200563b980158eba005607c80159842005612b80159a3a005600a80179a3e005e0588017894a097200acc21002b030c00ac279002b001c00ac233002b040400acd0f002b2b0c00acba302a50036002800d80060036000800d8eda003607c800d9a12003600a800d9a2e003612c800d8d7e003668f800d88320036252800d9a120036058800d80160036687800d803e003603b800d85de00360f0800d8466003668e800d95b200360a9800d85ae003200ac6bf002b347c00ac4a5002b02ec00ac15300230b5c008c6bf0023347c008c00b00230034687400b87e6002e0598d1c800b33e468b4003800600163b680059a12001600080059a3e001605880058ece001607c80058012001619380038022000e00280038006002e68b800b853e002e3b6800b9a12002e000800b9a3e) (ReplayFast.packedGroup 3 0x2e058800b8b2a002e025800b9a3a002e56c800b8016003612a800d84b200360d4800d85ae083a005c00300170014005cd2500171db4005c001001703e4005c75d00171dcc005c76700170cb4003cd17000f33bc003cd09000f347c003c0b1000f3084003c1ff000f0404003cc73000f001c005ccb90017030c005c0d70017005c005cd1d00172b64005c3d300170c8c005c0dd0017343c005c00b001b004c006c027001b23dc0d8400b9a2e002e061800b9a12002e005800d864200360f2800d8562003668a800d851600364d9800d87660e1a005c8f7001d001607c80058ece001600080059a3e00163b680059a12)) (q (ReplayFast.packedGroup 2 0x3424002c001000b347c002c0b1000b1d9c002c773000b1d74002c0f9000b345c002c005000f3494003ccef000f001c005c00b001b0cb4006c5a3001b00f40b3400b8002002e68f800b81f2002e3b6800b8eba002e3b9800b8ece002e001800b800a002e692800b9a2e002e677800b800e002e259800b9a12) (q (ReplayFast.packedGroup 1 0x60008d0c800734443b340019a22000600180018eda000668480018002001668f8005816200163b3800581f2001619380088007000c002c76d000b) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2200000000000000110000000220000000020002000000000110200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2200000000000000110000000220000000020002000000000110200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2200000000000000110000000220000000020002000000000110200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 56, 97, 113, 149, 153, 184, 188, 249, 253] 0x2200000000000000110000000220000000020002000000000110200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 74 ≠ false
    have hv : Q7.OrbitH7.ext p d 74 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
