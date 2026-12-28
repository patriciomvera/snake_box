import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd4da2342)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1318b2)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x12a824)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11a62d26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13625449883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17a2b45288d) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x79072)) (.fork (leaf 0x17e2844f897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12e82c)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xc658523e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b8c6)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 10 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xdbdb024a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xce19431823) (leaf 0x109e0c416)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf1ddc3b6)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11d88a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x121e3c272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe5dc4250)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17e2c45788f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744c821) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xcdd94242)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x12fe5827a)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 18 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xd7da8248)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x107607262)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xee5d53a8)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb9d6c236)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11e635270)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x11161b434)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x12620c09803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc9d8c240)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x12be50278)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2023c4778d1)) (.fork (leaf 0x14224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12681c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3544e895)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ce12266)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x5b036)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149862))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf5de4258)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc2d7e23c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x125643484)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe7dc838e)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb1d5c2b6)) (.fork (leaf 0x17e2bc5382f) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x116e2626c)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x4207c0e81b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1025fd3f8)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd1d9c244)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c64869)) (.fork (leaf 0x13623c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca12422843) (leaf 0xd5da4346)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xba15426845)) (.fork (leaf 0x15e2a4538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x106605262)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xed5d33a4)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb7d68236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11c63126e)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12789e)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619430)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef3dc)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x129e4c276)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 17 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x141852))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0xdcdb224a)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ae0e41a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x4e01c)) (.fork (leaf 0x1ba2744d895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf3de0258)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc0d7a2f2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x13a844)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe6dc638a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x1de2bc558a7) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11562326a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844e821) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x130830)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x122814)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x13e84c)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd9dac248)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x108e0a264)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf05d9256)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbcd722e2)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11fe3846e)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe45c124e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1322240c809)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12de54278)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16228448889) (leaf 0x142854))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdf5b736c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762bc558a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x6b056)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf7de825a)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc4581300)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x126645488)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xe9dcc252)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11a804)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11862926c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1035ff3fc)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x123816)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x1346614c0)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 33 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd55a3344)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc1c837)) (.fork (leaf 0x16a2b452825) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x105e04262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xecdd2254)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb6d66234)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11b62f26e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba372)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1da2f45682d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x610a212422843084)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xc758723e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x128e4a276)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 34 4 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x2023e440879)) (.fork (leaf 0x1d22a452889) (leaf 0x175ee42a2))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10a60d418)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7)) (.fork (leaf 0x1ba2844e89b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c828)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbfd782ee)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x122e3e272)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe65c5388)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c45782f) (leaf 0x15787e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x114e2226a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e891) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xced96242)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x130e5a27a)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 56 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 8 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x132834)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x110a1f)) (.fork (leaf 0x17627c4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x12b826)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbbd702de)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11f637270)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xe3dc024e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1622bc558a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c436)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x18620c21803)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdedb624c)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762b45588b) (leaf 0x179eec2a4))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10d613266)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x6604c)) (.fork (leaf 0x17a2744a81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d8aa)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xc357f2fc)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125e44486)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1298a2)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11762744c)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x102dfe3fa)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd259d338)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x133e604be)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 33 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a472869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xca13422843) (leaf 0x124818)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x106e06262)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeddd43a6)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb8d6a236)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1388c0)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe2dbe24e)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x154878))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a432)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120810)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13c848)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1de39c6786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1338b6)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x5602c)) (.fork (leaf 0x13a26c4681d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf4de2258)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11e80c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x124e42274)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe75c738c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x13683c)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c629451883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x101dfc260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd0d9a244)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12589a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xda1ac32863)) (.fork (leaf 0x1622a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10960b414)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x2023f478881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xbdd742e6)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x128820)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x19222424809)) (.fork (leaf 0x1c22844f821) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xfedf63ea)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x121892)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13d8ca)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdfdb836e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc5582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x73066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14a864))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf8dea25a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11f80e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x126e4648a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xeadce252)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb4d62234)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13783e)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x103e003fe)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd45a1246)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 33 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a473869)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xd55a3246)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x16b6cf29c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x105603262)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13e2744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12a8a4)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb6565234)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11ae2e26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da394568a5)) (.fork (leaf 0x1da2b45282d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12e8ac)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xc6d8623e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x128649276)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 53 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023c440871)) (.fork (leaf 0x1722a452889) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10a60d264)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x85)) (.fork (leaf 0x1422744d895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf25dd256)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbf57723a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12263d272)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe65c5250)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1de2fc588af) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x114621440)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e891) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xce595242)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13065927a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10760740c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x17627c4d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeedd63aa)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba56d236)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11ee36270)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16a2744c895) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe35bf37c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x111e1c268)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xca58d240)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x12c651278)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2023c4768b1)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12689c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ce12422)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x5d03a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12d82a)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc357f23c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x125e44274)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x129822)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb255d2b8)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11762726c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x167ec829a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x102dfe260)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd1d9c336)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 52 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c54869)) (.fork (leaf 0x19626c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd65a5348)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xda19426845)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x106605408)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xeddd4254)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb8569236)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x138840)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe25bd24e)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f55e8))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110e1a268)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfbdf025c)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc8589310)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 58 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1de39c678af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x109147) (leaf 0xdcdb2362)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133836)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x4f01e)) (.fork (leaf 0x13a26c4a81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf45e1258)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc157b2f4)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13a8c4)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe75c7250)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x115623444)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2540e815)) (.fork (leaf 0x14e29451883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x122894)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x13e8cc)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12581a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd219c32863)) (.fork (leaf 0x15229c52889) (leaf 0x1726dd2a0))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbd5732e4)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe45c1380)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be35c678c7)) (.fork (leaf 0x17e2c4578a7) (leaf 0x185703604))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x15222414809)) (.fork (leaf 0x1822844f821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfedf625e)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x121812)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13d84a)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 14 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17a6ed5d8))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x72064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf85e925a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc4d82302)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x126e46274)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xea5cd252)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb4561234)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bf))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x118e2a26c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xda19416825)) (.fork (leaf 0x15a29451825) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x103e00260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x123896)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15224444809) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd5da4246)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x20230440841)) (.fork (leaf 0x1ca2d452825) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x105e04406)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xed5d3254)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11b806)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11be3026e)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12781e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def45e6))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110619268)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2402803004003004)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc758730c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x12964b276)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdc5b1360)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023f44087d)) (.fork (leaf 0x1722c454889) (leaf 0x1766e52a2))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ae0e264)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x87)) (.fork (leaf 0x1422744d81d) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12c8a8)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc05792f0)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12363f272)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe6dc6250)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x114e22442)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227448821) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1005f93f0)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xcf597242)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x13165b27a)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 8 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19a2744888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61cc2d853)) (.fork (leaf 0x16e2bc53827) (leaf 0x150870))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1328b4)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12b8a6)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbc5712e0)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11fe38270)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe3dc037e)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1622bc5588f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x12222408809)) (.fork (leaf 0x14227c4c821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xcb58f240)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12d653278)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdf5b724c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b45582b) (leaf 0x179eec5d6))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10d613424)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x6a054)) (.fork (leaf 0x1ba2744681d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf75e725a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc3d802fe)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126645274)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xe95cb252)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb355f2bc)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x117e2826c)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1422741081d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd2d9e33a)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13466127c)) (leaf 0x1de39c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 57 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x124898)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16eed629e))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x106e0640a)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d5254)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb956b236)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11de34270)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x143856))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe2dbe37a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11161b268)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfc5f125c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x120890)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 21 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x12223c46889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa212423809) (leaf 0xdd5b3364)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10c611266)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x5a034)) (.fork (leaf 0x17a2744d81d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf55e3258)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11e88c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x125643274)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe7dc8250)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb155b2b4)) (.fork (leaf 0x17e2bc5388f) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1368bc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x15629c51883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1025fd260)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd159b244)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13365f27c)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdb5af24a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xde1ac33863)) (.fork (leaf 0x1722a453889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c264)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x2023c470881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11d80a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1288a0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233c668cb)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x113e2043e)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e899) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xff5f725e)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcd593242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x12f65727a)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe05b924c)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x17aeee5da))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7506a)) (.fork (leaf 0x14227c4d897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf95eb25a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x11f88e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x13b846)) (leaf 0x1fe37c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xeb5cf252)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0xb5563234)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1378be)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x131832)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f84e)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd32125c24b0665135e28887d909e1134e2c189470af913460888113066d133e43788b8839f1c2c3878334839722c40e788ff0395133645b873b05061cfa265c2a3053e0cca262c28705120cda261cd6d1af9103e2078ba68983103c5d244b5881e2e8a248c40f1741120e2078b9e87cf0f9c558447f87ce2aba23ec3e7155911ee1f38aaa88f30f9c554415782ae2a8a23bc157153d11d60ab8a9c88e7055c54d447182ae2a621f9c3f314fd11b61f98a7c88d70fcc53d446587e629e2230c3f314ed117e0058a6e88b70ffc50b444b87fe2852224c3ff142511161ff8a1088870ff4504444187e227ca21ec3f113e10fde1fb89e088770fdc4ef43f987f2274a201c3f913a10fb64e1840307da26d221cc403136110de4538688886b228c33a4229914a08a20a2c8a102890276452809c8137229404d408d9142023210ec21d0ce622ea219c8bd10de1a143fc44318b0624bc2c0442f8a1a1602213c58509fe153a211c37d08a21c54223441f821222aa207cb9b00022e72205ca810a0a2a0a01ac8ab020a00d4085440983121542203c8b504ce0194137440193d227ac1fdc45b115d0fd623688b887e729cc1c18a7482af2a5454b85170a3222c40ab88bc87df0f9c5698ad515822af45578aa115160fae54088fd15050fa65598ab50a610f9e55283a5154d033624880cd116503e652f8a5d146223dc51940ef948e03bc524400b801629645238a4907c6002c1fe83ff14b203e45038a171452002c1ff83f114b203e452d8a3f148228c45198a25142a101c50143e3943623d450e40f99492291c4fc88ef13f5002e20480f907fe28641fe8a0b07f627dc1fb89e707d20f9c1f583ef07e60f8c0058d7b1af225da005c00b13090f8e1f1899287e70fcc4ce43ef87de26aa1f5c3eb13750f9e1f389ca87d30fd44ec40f987fe0ff41f883f707f228b45178a1b143a285c5038a0913f227ec4f989e113a603e41f683e9136626d44d789a3034e268207cc9c3137a26fc07c840088130ffc1fe83f1148629145188a33080a28a450b8a09080f27c44f488eb13d510165198a31143623cc50e44038806267c1a889a088070fa44d14401898622aa1ffca0d0716283a1fec3f107f627d21f8c3fd07fe0fc41f683e9138a271c4df89b3136a26bc4d181a313410ffe1fc89d487fb0fdc4f143fb87f60fe41fa89d687f70fdc4f243f9939a000c4e743f793b60df44ee43f587ce0fc44e443e787d60f9c4dc43eb87de0fac4d443ef87e60fbc4cd43f387e60fd46bc8d7712e90fd6005898287e70f8c4c843f187ce0fb44db43e787d60f9c4d343eb87de0fac4cc43ef87de0fc46bb8d7512e50fc6005898087df0f8c4c743ed87ce0fa44d243e787d60f9c4cb43eb87d60fb46ba8d7312e10fb6005897e87d70f8c4c643e987ce26541f483eb1ae235bc4b643eb801625ea1f4c3e313110f9e1f383e91ae635c44b743e9801625f21f3c98b07c722944c3400b914225e2004c0091252002a1eac009124e002a1e9c009124a002a1e0c0091246002a1dcc0091232002a003c009120e002a002c00511ba001a1d2c00511b6001a1c5c00511b2001a001c00511ae001a000c00111aa000a1c1c00111a6000a1bec00111a2000a1a8c001119e000a1a6c8a71146232219bc8a51142231a19ac8a3114e2312199c8a1114a230a18bc89900150c56442800a8627220c00543059102002a16ec83300150ab6418800a854f1f24005428f8f8e002a146c695000d0a0e349800684ff1a44003427d8d1a001a13ac65d000509ce32d800284cb196400142598cae000a121c655000508fe3298002847b14ac003423b8a52001a11cc525000d08de2918006846b148400342338a3a001a118c4ef000508be2768002845b13ac001422188fe001a109c47d000d081e23d8006840711e4003420188ee001a0ffc475000d07f6222800283f3110c00141ef8882000a0e2c437000d06f621a8006837710cc00341b98862001a0dbc42f000d06ce20580028363102400141a7880e000a0d1c4050005065e00384030009065600384010009064e00383ff0009064600383fd0009063e00383fb0009061600383f9000905ce00183f7000105be00183f50001059600183f30001058600183f10001057e00183ef0001057600183ed0001056e1f5800882b30fa4004414387a6002209cc3b9001104de18b8008826b0c5400441218626002208fc23f0009040e11e800481ef08ec00240f584720012078c2370009037611a800481b708cc00240d384620012068c22f000903261168004818b080c00040b184020002057c1ff000102b60fe8000815707e400440a982c20012053c15f000902960ae80048147056c00240a182b2001203fc139000101f6058800480f702bc00240798156001203ac0a7000901ce052800480e3028c002406f80fe0002036c07b000101ae03a800480d301cc002406780e20012032c06f0009015e036800480a701ac002404f80d20012025c067000900d60328004806700d4000403180660002017c031000100b60178000805700b4000402980560002013c029000100960028027000d008e0028025000d00860028023000d007e0028021000d0076002801f000d005e002801d000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a14437809b0a7d16f62c3858b119916ae1e085aa8b6f337c1b38ce08b570e441af83a70775169e6b48d511aae35822c7cd31079634ca2b7c6eb125e1ba22aac6850ea9151e45a86cf12be1b32237cd4d07a6353a04fc8ab085611ba04ec6b10d7a1b92047c5150bc5006e39185468033006c01c8017001a0062046c8b50de62054368401991560fd445483fb011a023c00c809f013911be4558645090a1322220ccff1046340200dc01b117d07f60fe8334803700e445480530052009c220803911520fec1ef88c10036026445c822d0f8600ac01c88a907f600ec01e88b5007e00b41a8800d07ca0f7c18588b31182156423786b10d7a15bc4a385548adf22f404883b10b7d110622088ed116219342afc3e5116618a42978616888322a41f288b30c5214bc2d3422d91721f0c01d803d116a00e4454803f005600b41a8800d07ca22cc31485590a5e1104185853f117a02441d8822d116622e434d867f0dc215bc30b422d866a08b430b855b0aa114fe29f88b88aab1a1437544418f8622a431484bb06161554116852f091611042a5455d845a15222a3c721066914fe288886f0d0a0cd4390875488df0d4400686290a5e15642aa854b045a11062af855d0b6e0cd21f7c207046e0d3219cc6f10de6233200dc01b07ca22ca0e1c5491292151a0e0c8b9117a20ac342886f0b1e026e39187548037006c01c88a907f6026400b800d0136027c00c808f0119006e01c803f007a22d401d88a907f618a45b7852f00ae2ba40158ab300a6297422f83f30052286c01389bd07da0fe41fb84410886116c5148a31147e10044f78a050896289451d8a5714d611b4549815707ce2afc4d784391382100c21d89ed140211245108a3714a6299c2358a9107de2b0423b847f157a2b3c5738afb013227ec4fe8445143e28d45278a6308ca2a3423a847d15762b2c5728af71626006c5408a8708e611ec55c8ac715c22bcc5878b2900ca304c00f8bcd0006005c0168351001a23b445c8b7d0b4e0404186830b061e0c1c5248a4b14c21184542847108f22adc5628add15de2c2c5928b3f0382009c02b802b0b3611ba0e0cad715b22bb45838b2116762d542d581c3166a2cdc5968b1d03822bfc58141c396a22dac5bd8b8907ca0f7c17182e716ae23046468c2916ca15645bc8b871732103c0e18815104202441d8891f0b7e12e419c881b1176208c4108815117214bc3148351001e161c2c2853f0b7619fc33d8335069a13c426f8213040e185c2dc875b0c8e1c3441b88cd116e0f4c2d98367110d0ce621885510c8e18ec153867f066a13dc45741c3916a22a41fd854107ae35746aa83df1a4623041f28b57194a326c5ff8d6516fa313c45c8c7b0c522dbc2978be917b634042a4854b0b0e162c2c28cf1171a34645ca84c1177a120425c8593117632fc18d8cb1038622d445c86290a5e0ec445784f70c2e0cd42b085b68387342c1c7828318ce16bc342867f0cf61a1c6688335069a2efc27b820717962c5c580861716862f6458d8b030c7e2d2c5f38b19165a2d845fd8b33165e2ddc6078b47168a2e146128b5d16b62e4c61b8b7316e212d45c18b8117722e445c78bc90922120c5eb8bb517622f945e38bc517ee2f545e98c0b17c62f846108bf317de30d46038c03189a307460c8c61186630bc63b8c49188a322462e8c59192e31cc6378ca3190a32046578c95192632ec6508c9f199632b46558cdb197232dc6638cc319ae33546778ceb19f633dc6848d071a2a344c6908d1f1a5a34a469f81c3067234c469c8d4b0b790a9e46088b90b5e0a9c2dc88cd0eaa0c1439088470b8308bc19a45bf8a5e18a435886bd0dca1bac33f83350c2e15842a884f7115d070e1ac81c306b916f61b083671a9a33846a98ce51ab233d46b18d051ad634442618d1d1ad2349c6b08d351aae351c6a84283916a084c276834d05061b32240c8c111721e9c3d885b90b7619fc33d8335069a08bc3088617108e20fc25286470e8e2334189c313090116ee30b85630ac216622dcc86b10da23322dbc69b0b6b19fc37045b3868e24341a445b185060d322b4c21f0ad116be45c875d12ca1d5a2d6cb4103a62d0a2d5c46f1171169e454841f0c8a12141f286128b3705541d7819e8b331b8c4af86e08a8322a431485408123206c41180911175165633688570fd9133626688b68b2722d427c83350d361994367458f917a13bc219401b807200ec00e8017003515562a485550a8d160e32286128ae722c443885e28adb1c9c19a4569916e1c343d584d90cde1d02237c8bd105622f401c88a9117e0d4400683df11821564277843281330264458846f11711566391848b088d155e1918329086623022a0c8a90f42123c25d409186360e3a00dc8a907f6003c00688af011a141404881450036051a22ec34d09da19ec374408b8116117445b453791760d0c1a580a506c60cda125c251049514ae20c85890aa109fe3aa827f0eb514a645888730bc5149e1c184f709e114960aa83548a472304290c85b1081147e2cd85a109b114763ae895d0eb5146e42a8821112d146645786f10de617542ed885510a223342fd85178bf213b2283c85b10be0b3a277c7d70fb20cd2276c6f50dde0d32275c8b9054a0a843aa84dd90de230225ec4bd115113663b284d889b71e6c3ca88cc899b133439f84d98ed2) (ReplayFast.packedGroup 6 0x337c1b68ce08b87170c2fd83388b8b1ce445b42338af608cc2be45c38bfe180c27645c1853a0a4c19b45bf918220fc4b18846878b0f1445d85bb90ce22ba2d3c8b504de101c45d834b0686040c2d345b189a2012407145a990ae1f3442445a7814a0cda2d2c0b91155168e1b18365066d168626282688b271cec45b458f8fda22ea2c0ccdf0ffe33822b6c7810f0a0d321ccc399117d15a60a085b28abb22ec1b28141068d156645d836502820d220edcb4103b62d0a2aac44f097515062d285a1119914fe2d185a911991206394856c845b22cc299861080731a8c19a400d917e00e4454800d07ca04264598629090100a66988d330b1e217445b400d917e00e44548029004e014c006810d1156042447688b1045a157a006c8bf07ca00e400688a9116618a424044fb9166190430a400d917e0f94014802700a600e4454800d1156043c45986290a5e192430b44b38c521842254c7790ee60d32240c8b30a5e1214322861888df200440288cc88a7006c41f44438eb222e2220caef1609043608688aa87eb22cc297861887df1d0c45b43138d0a20ac2cc423184621572182c53309f213c2171cd1707823462169ccdf19c22024405834c807722e4342886f00750a9e455828383ee043a13ac10f115508d61a686690e8508b6325864d083d084e45588ed0211026604c83f51155081e61b8c4a838332941dc8ca6813f351404f415b8cda22ea080c8ab03e6042207fc46f1aa5027e2378d50813b0b4c45b409b8f8a22e2047c52d0a22149a032c2750b81015e10f8671117500fe2a582350a9100f64378554801b22fc00688b90f8a04041fa803911520f9404f88b28077006c3aa402d8cf61d72006c00d117e0f7c460401990f6023a006c03b007200fc4558099003200f41a8800d117e22e43e188b51152000c01684b309520f94459852f0c2100b61f288b30c5214bc016881b1176015c33d867f0c22122c19a8305069a114c45740578b5e080c2d7852f11720b8c17380570b0a154427f88ae80af1364240834c805b22cc297862911721f0c0e1854b0a8e08d418985af0cf60d3422988ae801b015c574803b158200ac559805314ba117c1f98039146200a450d88a9080210f4221845b145228fc01389bd07da0fe41fb89ef140a112c5128a3b14ae29ac2368a9302ae0f9c55f8ad3007e26bc21c89c1080610ec4f68a010892288451b8a5314ce11ac548847708fe2af45678ae715f629245268a6308ca2a3423a847d15762b2c5728af7162622ac04c89fb13fa111450f8a35149629842308a8908e611ec55c8ac715c22bcc5878b2901fe22fc23788b90f86326c0ad8d6516fa313c01e88b5007611045f480651826015c5748039115200ac559802d17b600fc00f8bcd00060d4400683df1a46026c04e8c8f045a0f944598b570c5215042ac852f16de12e463d8d5506160c1c17383d717fe32946148d5d05062054410881b0122346467888bb197e0ebc1d8891f0b6e2b5c6868cb115b62bbc5858b25167e07045c682a70cf61a1433f868719a20cd45df8b010c2e2c1431f8b21165a2cec59a8b5516a22da45b28b7b16f22e245c38b97172a103c2608bbd17962f645f38bfb181e309461b8305069a137c103821307de16e45a18c670e1a350c5a588b718762d842c78c4b16ee31845c28c771726322425a8c971772328c5e48caf17ae32ec5f28ccb17ee336c6058ced184233ec61a8d09188e345462e8d2118e634b46428d3d192a35246508d53195a356465c8d63198e35ac66b84c319d235a467b8d611a0e355c6898d511a3e35146948d3887df22e426f82130b721d6a153c8b30a5e16ec2a884310c8e0a9a141c46f1aaa22cc3148b6f0a5e2d5c647809b1936313c45c88b508822b045f4801f179a000c2a381c30a96164c6788587046a162c45d8cbf171a0a0c68c831b0b6e15a463385af19622ea433d86850cfe1a1c1f78cd1066a2efc5a18b010c2e13dc27d8b090c7e158c2b28b1715022c945968d0d15ae2c7c5428b3f16722b6c59a847116a62d3c5778b4b08f22da45b28b0516c22adc5bd8b7916362ddc5628b89170e2cc45c28ad9172e2e545a38b9315da103c2608b5d096a2c0c5dd8bb716e62ecc58c8bcb17922e0c5e38b2f17b22f5c5c88bd5168a2f9c5f2849117c62d6c5fd8bf7175e2fcc5b88c0f18162f146038b81184a30845e98c1d171e30dc61a8be11866120c6268bef18922eb46308c0318ba2f0c63b8c1918e62f446448c2f190a2f7c64b8c45192a2fb46518c59194230046578c6f195a305c65d8c81197230b46658c93198e310466d8c9f19ae31546768cab19d231ac67d8cb719ee31f46848cc31a0e324468a8cd51a2632746908ce51a3e32a46968cf51a5232d46828d3f198234446698d1d19c6349c6798d3b1a06352c6878d531a3635646928d631a6e35ac6a385a70985120645b877305a70b4c48682d48627080c2d843058b0a13cc2a841c18a5e18ec2c38580813b0d4445c87c3013600e401f803d116a00ec1ef88a9005600b40018017001a1e9c3d8830b07ca22cc31485590a5e070440a86b10d7a02442b783b10cf619fc04e83350c2e1844323863b0ac212942dc88cd0aa20c143a3822f09e6211c189834c860b22e43ad830510890706459852f0c52000c00b81c30a96161c11a858b0901026e45c88bd0382))) (q (ReplayFast.packedGroup 6 0x124404d8ca089230704656447d88fa026c64e447d838232a223dc47b08fa17ec5e5447d861e2f6223dc24f17cd11d623a847b0bf62f2223dc30f17ad11d61278be488e711cc23a85fb178d11d61878bd488e7093c5f1446588ca11cc2fd8bc488e70c3c5e94465849e2f82207c40f08ca12fc5c444658bfe2e5a222c4c1088a12fc5c344458bfe2e5221dc4b5087612fc5c2443b8bfe2e4a21cc491087212fc5c144398bfe2e4220ec41d08fa02ec5458474883b0fa455d4403880611ec2398465150d100e1f48ab8880311142f484010876100c21c86028663107402888a886530cc445e83290fa222ea34bcd0b0762343234ac7d509fa1972202cc8f05fa32320a8c7c3117104ee1c1817502a204ea1f8c8b30c8a10121a5c8591176217c42d83f1069517662c485d887cf21641f345c786fa171a2b4c8bb06ca15a22d4c5a911811556454848b0aa9149643788bd10e621d429288b08aaf0c6c2ab4693918221643e9884089af0e0c26b4423893a108a087c8ab00ce012c08742138426043213fc27f117116ce2d988ba811f1f6404746198c3222ca059c38b01650d561aa88bc8baf175c45745db8bb622ba167c2cf116d197e000865e87830f0441a46918ff622f21e9c3d3110d039607288a8897712ec45444b9897222a230ac6151165184630888b28d1f1d0445b468d8eba22e2344c75711711a0e3af88b88cf31cf445b42058002081233ac73f116d10fe001843e87730ee43e546738dae22d2338c6d511690d0e1a188ba859b0b3445b42d185a222da16bc2d7116d0c661dc831885ab0b5445b408186fa0202074c0e91151038607088a881c7038c45440e781ce22a2133c267116900de1a88036848300141204661869622ea1a0c34111750d1e1a388ba868b0d1445d4349869222ea1aec35d11790d6e1ad88bc86b30d6445e4163874a058a1ddc3c1077501de0018076871f0e3c45f465d870613c20e4c1c91161071e0e388b083f7001c0fd41cd839a22c2137c26f116909b613688b484d309a445a465b8d9a22d232cc6cf1169195e1ea88968cab1d6c45c46538eaa22e2328c8431181193e42388c08013002444d4641907e230230bc617116517562ea88ae8a3b1fac45d44c9908a2302235c8411181041e08388aa820b041445544498a3a22e2223c37d088d108626488aa87f31864459436f8c1e22ca1b4c36906de232a028c051116a108205dc46b0176299c5348a5f14ba03e422480bb14ce03e452e8a5f14d213544558a49149a28dc1fc8a1b019a2872224c8a90232291c5268a3707f20f8e50d80c3143902ee32084491492291c1f18449148e193c32080bb07f228e450f84450bd2100421d84030c0610e44d688e3135d193e2248a470c8222a45198a3701760fe21f1ca31146e0f8c1fc40bb943602ec50e44a998ca12a4633464d916618444a6861484b7095412d8332818f032c06383328b372ba42c68aea8b2b165445d44d3864e0cca035c06b009e166a085c10b115510361a8869f08521032217c585085d08ce26982330b120d32325c8bf12260e3a301c603138111262248a50805300a469e4649805234e2320c44914a5100620089ec8bd317a44fe463d916e19b43d6873a8c6f19b43a1462798260a2c60a4435968217dc5a1421f916e22ec10f823f04fa10d2309cc650ed6319a306c8b504ce0374134460b89960be417946098b2e06d41a6857b800a0cda25fcb7f03e22df222fcb4f16a22d045a18b35120a2cb2225cc130dee3052135c26b1169037e45480e111e2037a21ec6450c1d101624b860e87ff188430843b1905a0ec445e43fd916a09bc470826a87e7086416743f1843222da1f5c85510a223321f3c8bb10b6217c45b821906850d5e3b38763119907d645d821506c60d1a0f8c649116607c40fa88b10c9e22aa0abc5150af503be16d876b116d03b61ab88bc819f0d44206400b87d618241f3815707ee2a4c1f9844b087a002c1f883fd07fe29bc52e8a71143610140768a1d1436297c52e89e913d6033c25188a881db27c450480ef143a286c52f8a5d13f227ec07684bf115503be50b8a03142a28ac51f80ef14a910f621e8a2508be03e451d444b88be03e42258a3f14ae002c538460987d22afa1f5cad515a6182456083ea8c130fdc547847708fe11b61f48abc87ef11b4304844914ae0fdc2258a408c1329b42248a51148e29245358a5f11f22972224c3f7147a28ec20283f987da28821fbc3ed087a289a1f6c4490c12182c1fb83f90c060fb2305c40113dd18262f489fe8c0726f421689be8bff2e2c0038b8c861f2f340028bce849f2f6c1878bdb049e2f72187c8b50d422f7204dc09b115632641878c9a8137326404d8c9a878b0f1445d8cff103e34021e2ccff07323402014c0291a6616ec6984029917600a469983c51a6100a601488c08bfb35741ea8d5e88b735940048d66889710f4515845b0bd20ff4503443d889617f4200843c8bfb17a4501440193d222bc4f58401011622a22fdc8b9177e1a1c5e045f991760c6c29b45ed915e21642f5c5030ba917a64fc809913f5179e52e8a5f09ce13841a645739162145431f85728bcb0d342f1c38b066d176620a85508ba31ea43d288cc8b9b000412485cc8b931be42e445cd841a08122e5c5d9115d172637e834c8b8f1c64227844685370a6c37b88b486db) (q (ReplayFast.packedGroup 6 0xa3445a405f80be222a162c2c505960392445c041006d222645b821d08b2164a420c6850ff9207640e83988c6b206c28181c287330e6445d462d8c5a18d419c47b3841e1eba11bc5d5046e175a3d7c22704090c063d787b3060222d23d7c7af116d142e08f82e1066d10c62c2850b086119ce4208672906b0ec437244038b0a13fc213892b0aa10fb62c2834c83ff194c41a868303fe0d3207cc3ed01f2100a443c859115d22165f98c068b3f2ba42cf8aea9107337c4088ce083532ba40d48aea9103119c19a4879917a03b4487835a90eb330c66a486995d2165c5754867962e2c7a431c113115515b6632856d18cd080611082010ce9080e1f782030b250d86331865e83a322f40e3835b06c2168c1af81d1119502ce04a80b290bf1b944ad86e690bb13dc19a48499752015c5d5484790de0f4445e4831906222e2181cc8d0606323a422cba9043a2eaa406c3611019210e34181ff0ca513ce279865c851b19a4339828d07dd21064958670907f10ac455413381161164070412d94be29740968133066d20f632e8334847308e42e5483b915607cc082483998ba31ca41bcba904362eaa41ac8b90cf61a0c14686ea906320c426c8654906713b41a6867b0dd520c645c893708c61fb20e2c549038a153a416c9410a95208e6638cd719d103be0778336901b0d7c46548058be60d323fdcb1f16691fe622884468fe310ac18947ef88ae1d123f6c8b909b20d3433d8682899b11342234235916e133426c845704691fae45b866d10ca164a3f2c8a90f56106c45484590c5e12ea3eec6290f8d0f2e43483cb116d18f62ea82010b9502fe45b88650c7902f605e80bf0665086e10e821b116d1f461d883b50dc11f3e45a839d009a099a3e5c3350f6a033a3e4c6210f8f14bc30d478587861e123e2c3b1075a1b823e1c36f129618523ddc411019d1ed629d853906691eb60b583328f4b14d4299833486430c8418f83328f4709a4485826c8f3b22dc2288865116e19b43b6479b8cca197a3cbc8b708ae175c11086748f2b0f2c1e184c88f230ca418d832b11761e1e42c846a87f70fec45441ed83e207b430a4785879611aa269c24d017e1e02192c32509a5082e1058204808b22d402285ba83cf083c10241e183c2079c30a47838342069419b45bb916a08641d1826687e722dc1e58859117622dc26582f707e50f2e2dd83cb11751e060218179006d1dfe249844686070c0c3d688b68efb1f4c3ea83348ef71f4c33f865e8cdf19bc3ce8301116d19be3d188b4843b087433788b48423083c108876d916e1e642c94631916614bc31086168a3722cc29d849f06dd0f563cf83d50c62146a3b5c8a901d223a40714761872a091c1c74149917a0cdc2d1814906b11d7e04480e488fb32d4648847c8ebb31ac63e46d1987e316a366cc3f18a91af660c8c2e8d6f093c60146b197de300a25fcbef18110c3e25f830e8d432d1c5ae4699968e2d8a345c5b11661183e58d8b308c132c6c59b447988f22c121f4c3e915c117fe5638ae08bf70fa456d4483958e2b6a232c4390bfe306a21cc24f0bf63012127c24f087211942418bb0849f093c5f844398c1210e435e8b748c13180c35b8b5e8c0717943588b488bcb16c43508b328b6316c434c8b1c8b6311e43018b0688f311c423c8af088e30fa42388adc87d311841f48ac887ff05dc459817b07fd0a7600f801d115202e42d84091812222fa149c29d0df61bfc14985e48bfb16440d7860889e322cc29d8645092a183a261c5390f9e0e0c28884fd09e10c161c187d5060911de31883d50f522084431889686232254345422b862208aa1f6c3ed08ed100e1f68a4d080617f4532446187da11842618a4e80531b3401442e385c61b423adc6cd0da11d6666e8cee8eaf336c677475599ba33b23a3ccdb19d91d0e65d8ccc8e8332ec665473f9912124239ecc6318f11cee6308c788e73318c63b473198c231da396cc3718991ca66078c248e17304461247079822309a380c47b17f5103e5b4840e8dfb2dac20746f9967e2d4a36ecb3d16a51b5e59f8b548dab2c44593400b80162bf223fc00b15f511de526846087db11dc1f68a2288ef287c51c43c59aaa0f12236cd551ab102ee05d8ae4883b02ec571400b8176002c57343f7883a2b2a05dc6d508da11fc23b80bb07ee2a4236ac41d15a11b4e20e8acc878b355c1e240ff9a9203fa014cd2f00511b4669680288c9334ac32446cf9a521922171ccfd05c51b3667d82e28bd333e42f444c199ee17a225accf50981124664b84b483833254248409b9926070404d8c9e8383070465545ff980217ee1278bec88f72eec23d4475976e11d2239cbb308e50c3e5d78464849f120c127830f175a17ec5e1430f861e2f42127c24f17bd103e5bd840e888b2de4222443b96ee10ea25fcb730871120e35e84830bfe2dc425f8b808bff17fc5c746bd96b61ade5a286b1965e1a8658c86999606180e576847995b211c61f48ac488c3298c20143e98bfa0fa423c8471150a298423043e987d22ada2feca4b0987287c51a4401935e100222dc9ad08010f161e2845b0bfa358a22dc45b1ad50f1626183c50bfa35821e2c45b1ad10b8e1718d15078a3422171c2e31a4117a62f48d13078a341a2f4c2e31a3d13062608d11078a3412260c2e31a3912d625a809b194512d60e08cae8923) (ReplayFast.packedGroup 6 0x1226061848911550f4645c887f07a222c224dc0c3093622aa319c633115d12660618499115504c60b281308167008c05947b39152044c48580e688ff11fc45d47978f2e22ba1f9c85b07e5094e129829f0f651e0649388be87f30f2c44341b5879e06d207dc1f30f8503ce459864507f1009e07d802701e61daa02fc0b700bd0d8634d83608eff0e5445f477b8e421dea3b0c4510efd1b4e3b088be865b09443c0425584aa0cb20b3c05d02cd0dce37d85c10dfe1b4a0e6c72703990db666f8ce106da0dca404c3871011234646888b68f471e8c45a45ff880217fa3afc75f115125be4558095021525b61c1833292cf216c264496390e613224afc32f0665257627b85d48f5f22bc22c862f0bd90cb619687ae92b332140e049579152010c073495591760e841af86608aff106c19882668a131c3446044f38b1215fa066c50909e5030e06180cd11512396455810b11ca04324a9c3010e81222e5f58bf282cf02dc0b3888a92a3160445e494f852e0a6c46548a5914a22e430988b691cf22ac08588e704e9252e637894991b2320404d453f95d214fc57544d5823a135445541019156018c08043ed8b120fb2452cc6505c2319a096c0230042297c52e812d023a22a445388aa912b22ec65e8cc319b21d643ad80ff112a027c36788a509810a061408bfe8537304c14d8c14852f30546098297122b112c45a475d9826245460a445b8eba116a4a3c8b30a5e250e31f86168d4b22fc1ce894280731a9401c49438a7a0e3a4a0c8ab0f7a108249dc2f7116d1fe6459836f1276185a270c11909c222a21e5c3cb115d1a0645e8365029e21e20e7c681115104c60e787f88257203409581310b4503de07b8336927f22c4595843511472cd45a548898836228a411c8a9146622222d6c4c111ae208a0edc1db0b5a232a059c4d1016524de1aa80db06b5006600c88b0926b1c6c38f83349263010c1334369822a045c1b484d088bf2d4422f8b2b166916a643785a886e70dcc46545838b0622ca497cb410c022d0a496c8b5072a1682485c0b5016e0cca404c367070a22f419b88091215221e42d88869253235c66348178c4a205c32b4927876a1d82492c8bd075e0d6a3ffc3750ffe22f2491c49f093a0cd248fc8b7042e0b42478c10511e2041a48cc0990ca523a6459849f121d086e3dc865280af086c02b88b485a322dc16b88e905a1221e45b89190432221c45d44b391661e942594919916e0bfc16b490f82c2057448788b29223016c10943fb8c46116425d408b81160fea487c6210f4a18422d0c8b5048e1682486c85b0ba9242e001834c91db22d445d82190b4d218e42c884a8d471ee418944a1891e12844318908839b1f4c35141c99162073447681c88f3722d417f87ce8d471a8c3cd49099152012417f80e6920f0bfc47048fd8a620e3a47cc8b30c4219323e1c8b303e21f0a219c82b086523de297858291d723ac45948f58f6a0dba479c497115523be3e6886f1095218e247849710c622a2475c63f0c61120620f80710209099624f848083fb06cc13281fc91c72ffc60e8c1f08962fac35841b59182211c45c871d099101d6070807501c506be5748aeb035e06d419b450790b2141c10c88ba91c322d410c839504cd237608a811711951f2632287c8911303e4230888f148d1cfe1f288be8b07125c2c146d3874a0d3225ac8b710b6222223ec8270de6217a202c8b3091e19321fcc48507f100a6202802886030c0439f445b88b60c0423e440b880a12d204dc3010135100620586d2861f0c0c187424f88160c0c200824f181111ce18184728c07102c200860316c511d618184748e030c0c380441d881610721fbc40b07ed0fa6200840b07d102ee20580ba8873102c181840108711ade200840b06061ada345c40b08021a2a2f2c40b08021792232c40108160c0c2328c2e8bf7100420585fa91b71004205860316b911e6205840108f111c6205840108e11186205840108c103e6205840101f116c620584010b622cda36ac00b0da91d6e202875a85c7101417145e9880a17a2260c40509811d0e22d87428e83116c3a041c186020702248c3011916124246cc45b196d235e22d8cb88f63122c2468334843b1ec432b4057843a015c45b443d887a22ca423c8471171235618d88bc91a722dc19a87190cc6164a463c45f162a2c7a2ecc5d9082a162446346018c0a18041a6468181ce237c07243618d020d82468c67912b219d238cc7170e320cd2467c8ab0172042a464c551118f250c2a548c598260a4c60a426d916a0a24024826c8117022c45748c3918221cc32048ad916e0be404e48a794be135452e43e3943628741f18489115111fe3be847f066922966748ceb0b02334466a48a38c5e1522450ccdf1022338244fc401081611c42cd8440913b1aa444dc7b90f25226645f839d02d20e3a44bc627180e224e5f48bf2909303fc367809f1129211634d869f066920de3ff837711791a5e31088ae88ff22ec42b86670b1d002e205847f0d2e2b5c0d4889300151a5e20e800a835306a4560445b917e32c41948cb28817102c45744058d2e22fa200c4010662116a181c845116e20dc42488b48603323c6468301080a0c0c45a4301860222a244acd5b0789224e1fb80ba91230eb41aa48119022203c1a6488f94be046452e488d83de069c19a428d916e)))) (q (q (ReplayFast.packedGroup 6 0xbec138415982b2050e0a188ca886f1a1c21b46e585ee0bca0d7c441000a265c0d7467194be048c52e43459176198447d83448cd319a437786708c5b297409289d08a2f22bc28b862d0bad1a8619c86e48bc7216c4604387886a2cb21c2c6a1061d0b4e66f8ce105a60e1c1c285e283af2d045a181d7112921a65968b4b12ee21a449749ed870a19820eccb41168624bc0ec81d70af5238e23a8cd68d4319243504743982630544bc874290d321a422044bd897a12ea3aec9bb0eba238a4f5cc07133d04be097812a93d32d9422249e799be1ffc67049e5916a01344e149e395e626da4cfcc1d137520464088ce08e07110459046498882183a23dcc13182a11ec38188cc813f192404f46bd933e1af24f0c6b106e61af24efcbf5180d1b8e34386e293bb30744dd8c4293b7188c326459195d22bac0d7838b0b21276662c894a93af2d8421d49d588822c8459a49d3898221224e8c127119520461c28387066d0cb666f881119c1017602e80b7065907ae0f5841e939f025426249cd8c4222ba4e5c49508791d8623387609393189c5f4494f929e271e35886bc938b1da446849c3916a0bec13348f191e222aa4e0c8c110b611aa146c28d069926fe26882128bd722bc43285ea937b2d042fb8b428013191c00449b385ee23b20f4c661068e0f2c0f4489f8b0a13fc2a844158b1210542a5459795ae165a25ec1bd0979165e2fd85968bd317a442445c388b2170a44ac5f7066d165e220859a8b2316442cb834c8ccf199c3bd480796822d2a401c85b115d003600689b28d6f1adc35e41b9837212e23c2c803100e23323a1c6fb06991b3e367809e8e231e1444a40c39602030c44f46bd8e221af2127cb0101861d0c127460381862c04301472d8e221cb2103c711040d0fa606183e88d6f030c58086b68d17030c580868a8bcb030c58085e48bf7030c2fd48db81862c0446d447981862c0423c4471818611c207cc0c301f1110658084408b632c0406185b08dab2c0436a400b9602002c5888b2881ff1e1407f409f8f0a027a4ddc711186526e65808b0c936f2c0458449b58e2230d23f5c58b0781170e3d587ea8a2f170c28b83389367015401b48058be22012083c095020d07a628285d4823707a408d896e88cb22d417d87ce88732c0438880c308721af44d5846490931e14171884890231ffc1c58810800f001c46546998d3210ea4d8c8c110b211aa4d7c4c912d2240a07bc11f01520cda03dc07b00d203da4d6c8c10e26259a4d5c75d17fd1e1645c8785117a350443e8d428f0b35041e88d428e2330a43c28c2911721c446154785916e0a94615445f9676117a11ec3c311820f2c3c2896b099108e611e82388bef17dc0ec88b0918f22c45968b39118d26a61ef88c0934f0bec49a45ad98e616b24d2c92919ad268e35386a90669268626d83ee92630bfc498499b85fe266a3d6c1710f59267e358899d8d420c3a496c8b5066e0124496499b809209c233ec67d0dcd0d0610c834093332d040eb8b42932f076458a8b43163e228a49dc91305e524d618580b905e5208e06188ab1492223c238465f866a24d432f44618e4a1c74386893b05e50f8e06184611045030e50d8a1d07c6030c45548a796422cd44bb46ad8f86302a2e2c8b70f5611642e245ad92b216b2230c46101f2229c52446ab916e1e641f74293852615ba135c6ab0d5a12ea029c05300d209aa4cac8bb066e085c29b49939152044c34a49919166188c326498f9826170460a498d88762d2c5b0437398260dcc60a498b827e0d0a16bc2cf00f20b5a4c4c8b708b2261a21dc74308750c3e3a1830e888b1d0c22246fd8e861bf2207c743081d10e63a184388d6f1d0c35b44658e8611924c3c8b710b6164a190c8bb0642168c2d94835875a20d22a2c8af08b2151234ac8a9008e1daa287c50f0d29261645f831b13070e5c1c749819182216c38686508a432304389852092ff23044bec71d0c8125ee3098c5090cf2d3c22f843510cd1ffe3ff8837066d0ca619488be89e7109427946018c0222ba4bccc130dfe30524bbcb4d162a183a4bac6a908521b821cfc39f103a22d23ddccdf19c2202c3dd492b8aa224ac2a745058a0a22ba4b9c8af08a217522bec4250b1215f2448c8bd11220eb4050835c814b0294330442188ce1082448c891117925c604a88e68cbb187431d86168a27144c32e490391821c9432044e587960f0c32744179152139420b84b88e872dbc3198b6c81771d0c05d880915bd02ee05d8af690132ba4575890315ad1eee66f880919c10b5624687ba81a7032406982d4924f047c07a82d48447088c102405f82e2017a485c8a905fe013406f44958926125419a4905916a0bdc10c84068a8b22bc42d862f12b9150e2a185450ba923666748c5d19ae31cc4ac892885fb19d446882fd1169235e6378c710c26314436646878d0e22e2395c68511711c9639288b88b1f1cac2c746f987ca22fa36bc6f90dae2d045a18b39165a241459548878f321c4c3c94741915e216431e40c181821c1624c861088f7304c60a86270e0a22d20e8c1d111610c06180847a8923124423d447389221d0221dc43b08e5107620e8af68e8702ec57c447b91ae1d0a23ac8d71991026e04d8c6b19050c0e23a830308f62ff243fc47517f11f0e23a8bf68137026c46c41c1990e0702204c3310811) (q (ReplayFast.packedGroup 6 0x1d8e3be846a8e7f081c398465b879a2372315c1690f06067a02fc05f066508b6315822c8bbb1884281854e8a03115c2ee40c59156149443980c50a0108ee453823b07c516fe670832d0fbe07122a6c5890a99165642d82348a0322c40fb889482871d9c0a1432f844a0cda160c48514650986343835c80c3095c030423b821228ca106c8c1037f216c4b541079156041c4fe413b90de16fa053c629014d032645d881b09f21f542ca40618a5e0182058c8c112c502b645e8155124901861ef88c1117202b40308329063622f443785be80c303240568a1d0162018445483e5021102c645581f700c6083418588950f0102b603088b907be22ec46088a90c521c34460885708d61be43ea87d3014f1ec430840a38df227fa030c3df118222e4386806110de04d44574061917a032450e83df118222e438683b500c2029c45580a300c607dc185826111e2025c05688af026a1494510838e815b02c44af40a7915e1cfc50240a3915607dc03188bd02aa0ed405c830b11e228241428097015a134c199819f065e029c0518925037e04ea116c7a910a503261ef88c111721c340648329138222ba0a1c76309b2106450640c980ae0f7c46088b9019222a431483b5143a14044558063116a1eac185814303ee106c2aa83e50476123c509822d112a00e450a865884770f7c46088b90e1a032445488b50a0222ac185862900ae22bc1e28705056a0b0417940c7818e0bca0a1c8b508361eac38688bb10ae206c0a1865b09da08ec45d450191520f9408441eb8072221a064c3df118222e438680c910de04d445740c9942214040648a1c826b23044b340c9826a22f40aa88ab03ee018c1da83d707b602e418582130192284c08b81eb140d04d645e8155115607dc03183b507ae0f6c05c830b0426032408a8117140e04d40f54a1187ca27fc31088ae8b5305a44c24501943a0f7c45c88bb0a0222f40aa83b507ae0f6c50883e50b512846455806303ee02e418582130192045c5088a1f124a02b40f5c3cd112a07ac0d5819e8b5327fc31088ae8a03230438685a88477140428e823b0aa5214e4298656944302b42694a1f917a05541ac48e783e2239a50ec8b907be230445888730e1a22bc42d84c89437265c0824135917a02b4057828506b20bcc09a880c943318a424286189427015c056820d116a1e645094a1782ee185a4c1c1691305134e0bc84d2942b0e7c1c74a13916a0a1434e86f70ce719cc45a459d8b3a0d5a508c36b06e207aa31cc6390c2d0c6608b8318941f33c4260414d829a2492506c5410a95282e31086109147228c4eb48a78bfe166c4f140c9915603244534a09915603244df40dd8d0e194a064c0c901ba0a124b8c8ab022225c2503c8bd029a0d9443c4895915605e40ba8333018e2252269c1750665018603084d2940b18844ff4a038e1a22e21b0c7d706c125ae264896b08d52806455811112dd27fe308893d0c2d1c160ef87049023123c308462d96961112091ca5f14ba048c09688110c59272e3e189ca87f722a424683fa93fb048c19b495b87c6256a4b0c04d05f6038a0ccc199083d0ec61d888be904722a451988228b8b25842e249fb98421cb24fcc99d086a22ba4e9c44b17d5256e2ff89e292832ffc22589c6907f18fc31986168adb06142b647f18f62264232ac83f12810f163d5898881ff03fc1e241fb8caa256c22141d383a607ea3f7c9d311651bbe3f788ae8dcf13b4373462d8c5a297a34cc7c10fe110ee1ce86ee870f1a641c3843a8843191429c87b5092a1082377c04d0ddd0b5621482d4938b115c4e249f798de07024fac87f181524fe63881c08dcf109437347ef88b2188c11b47698ed21fba41ec4ed1066109442f44558f6a20f20a1c4550ed21d1209bc1370285055e3da815706691bfe21286ff10bd055e214863f02ad119645a824d08c9201640285dc900f22cc31184048a1b143434841af835e201a208c93f13ad0fee45487ab08220fea4e9c0f907c6292451980f38c4603ca4e8c0f90905272e60589b5984226da4bccc4f0d9925de04b808089d313a452e476b933e26ec4bc86b1125e2672074c00d066502fe07480e30ed6022c05f493391ba073a434cc5f18e51d6625f844b133d1aae24e89f08d1f1e6435589330d1d1c460f1880c835f2cb44588869035e25da37ec4750e22335c2db8ce90eb2274a181c6fd0605103e20783028e031bf4380446d881e1c0207fc0ff08d91cb64da872c937326d462449b7936a311a20ec41d137102ee05d89b8888b2d9c22249af95ea26da498c9cb1165170e49888b48a8f26bc460415b873a22d41cf839702b6151a296c4970f9104c60ae81308167008405944098b8622da066c52d01990c7e282840884a70c7c12942298d0e08a20a2c505028903de03e80f6861f274418749f38c3a0ce22d6cc5d0b590e061bf838109a127c63cc889a83d722ac46e81eb1195233e45588dd119d006645884690c7e0062488c8ab022624423c2c78519c1236e02d8123083d229e268841e912b025c082487791b60c3a408c38106fe0cda26ac81119bd041e45584d5020d002643b80088237046c4554609912a229a301cc4f18b110ee301843a87f70fec4544441888218224f7c60f0b2211024bac7b912e9274658a88da9377307c4dd499783e2185a47dc63f0ff122561c38b4a8ddf) (ReplayFast.packedGroup 6 0x15e4350472b90a622da1c3c387115d1c3e0af88468d5720fc45946098e1e1aaa23cc30b02a21cac2cc41c988f21822054c8bd1162053c0e480a910f10f860af83e092ff11e44bf47dd8fba22ca506c053117d029e05388b28dcf063c3734421884222aa3f8c7f1116516963dc85a4940b1a5c5064849909222fa490c9211155226644c88be8b530ebc2d449ff940a22ca2c7c4850b1d031606288b28cb31c2432c496192c222a24e2ca1911650b5629d82d481e703cc459443b849a10ea414c9c5116d0f161e288b6801320a400449659182193c4b2846a89af14e426b44c783e2131a116c8210459246e4ff88b286c31c5c1b047618e1e1d82077c0ef18c9011645a82f70089114e0b08173118221bc22943e787be22fa1a0c3cb10b60f9c45b891b068123ce02880e083db07dc47981ec92cf13dc4b3468f8d1e22da50dc3a50ad215641a683cb0405020e45481110106073a509c3eb0991197632e88b294170e54203496b838231bc638861318761b32444c3cb059d1d7e50588b284570e9425441478456051a341c96b1181133e26786828e2322cc3f845e986ce284a1aecce51a4617a21acc8bd06ba23fc1ac469591520d8c268869503ca1c42350c63b0aee1a820e3c257126901f603e8073038d16960a887c10b4a24ea2a7c217068903be63388a501dd13e642c864e86630cc413443059176022c04482bf8b4607a215ec4f9060a156c2a7412f89be0d32095c2bd057e1982094c12b025e04a42d146958d2a1d7c2d1418389ee22220c0c1830302038250ac8bb063620342d9492782221d7a069c92701a60d62344c8b705f2021c167446388c61a22509c5050b65031e18580c683ab13440ea88dc926b0be449a48c3918623022ecc6290a5e1762508c8c10e3a230e05889691185194642c86508e8322bc28186210e81283604585ec9413317c39e89530e8e1d6c07f86cf098233a466b892912b2207e3018c748733207c1cc41f383e207cc3fc4a03916612144c849fd93c6166a4f8c3a7075623724d0c76f0eee23324cbc62f113d262e3098c3a80e322f40388336930722ec19b82150a6d25fe30489d692e722bc4b3c621121924663dc803c829b22f419b85a3029909d648c82748b6b1ee42da496398e225224afc05101cd250604586970ba924860fb8970921b24344574783924222ba1f8c8b312820fc20d0c8a903421e0c268825b8112073a02fc25b00bd250629e838e927b262c45d492590b21df442549218c4217b2483c087039d23ee45d83970a6d169e16b85a691df12743da4899876a260a27ec8591131115619a877d09fa115244cc71d11dd21de45987b507e1219e31d864706ad214e1ab89a090930ebc44c48478a2211522fbc69d110d08e631e8239069902ce2fb80b290772c7c4638b3b10cd204622c87ab0e8918261f1840115be278c59085b10c1222ba3efc08b01c91f763da88fa8f5f33a43d4c4c110911e762978402870f17941c34785965a21da0cdc78519bd06660cd81988ecf22ac524888f0bf5155645487ab0aa91c661d780908e2b2fa44a046fd916e1c543ce44c78132131c08240a1815202840e346f98c4622ba2f5c8b505ee23822d7c8c110de25fa113c9071169061e45f83b3064a192a083c2a1120504061cb88be81f71c3445c40a399a21bf445e405384ae0f7c46088af00a60ca44e0870d1171014e1ef88c1115e014c501820c80a722bc05183b500a60ffc0838053117a0f7c46088af01460ed43f280fb115e014c3e440fb9156018c07d830b140604d41e88a0701720402083c6d31169040645588bd0902107c08984d100e3168c112835c80c31e945024053917a22bc31080a300c20ed424c82271152121422c88ab00c60c2c029822711521214455830b09320f7c45780a3076a041c45c40538a2622d41ca88fd0202061c02980710b4617ac0f4451391521eac20d84b8820f22ac03188bd1182216c38680b1026a22c41e8815503ee084c5038937020d089e24c88bd115e18841ef88c101460ed428988b102aa22e43868135108e14945038937124a1a1c11385af115e24f437c86308b5f22ac03181f709a225c410982a70b4618ac0a88099012e000c2d784d309b2285429784268a270f7c46088af10b6144c05888b888ff230442b847e8cb31a744f8458f8c8a1f72139c8b50f56106c2c7866304e5163e24586290f4a1ec4117854884e709cc32c451387be280c460447f8efa11aa09dc8c109de04ea1bcc37906fe2372052c0a506850f862778512830f20ec50d41019156018c0808997083d03163148810806f02dc01b40a3917622bc310850310ca028c45583df118217b44b987af1152163c19487d30f4a22ec45783df11821ebc45480a31156018c43283b5030e0e7c40d838f116a0ffc23f87d30faa248c4d3830b0e4a151c06288b8830f22ec45783df118218842f688650a06028c4558063076a0f843e688bd0e32061c2b2854e8e331be430b458f9176219428183e108fe206c45a447f918214842358725134d0f862c7846a830f07c40b4838f030e067c31f81551161028e45d88af10ca140c310876712e60f8405185350a661e9438c8692814722bc31080a287c322bc31088bb10ca140c3b38973076a0f8429a85330f5211fa1f0c8af07c228123d4c39f124223f23b3c3df118116fe67087db0b7d))) (q (q (ReplayFast.packedGroup 6 0x218651d88be89f313e44604817924e22a2373c861102d143628688bc8a7705bc29d425f830a1b9a065c0cb04bd16a62d488be85ab1a7c16a4601831e18022d8c8ab1492223c2d8489b8a5e0fb451a48418d3a226a2a9c3ed09fe154a3f7c40f147e23022e7c48d121d0b061608a48807b00f445c45718c4228aa2a3cadf0b36278a207c8bf162a287c459852f0fde100405d800b16ae151c5f58b230dae103c4f4883b13fa2104459852f0fde229c5608401145a05a4310841b049a18c447588f90aca15c4596848d09162ce44658b4f0a4e2d0c05383df1172259422985cf117a1c642a94841946621044ff46198dae186250fc3e5117d232e19484ef143d18a64f4840e8c33232c2074547944e02ec20080f907c6292451985471166121431486450a5e1862513c00b162a2c8c36b846d0a8e2d5a4fcc0f90801151e1f288be8a6722c45958435144d0f860b2853309ee0f82132c6210a8e023c1328871124615f43eb8640923b08541fe48419156292444783e8904b22f418d82248fd322e434284ce8f0b22bc22c890c8bcf17942f347158e2a22d2016c02d11711bae1f287f88aaf135c28884330a0a21042ab8a5a8b8724742e183248afb0f7c45f44338a2210ca0dcc339119a209437541b7836e06e20ffc7e9149906ee0dd81fe885f20ac2be842f06990a8645d88b5116e086415085a684eb107c0a882748bcf27e43c245c3916a08642e1457b825a19c42bd85e694c3173c2954a5b86ce0d2246bc6d111ad055e415815694b301641534a5783e218c202ac8ab066e134402a821292cf259c4574a5587be0832529c0570cda11922fbc4970bed29461f6852f0c42100c1a684190a56293e2a58505073e0d0a526c051009a1522483c39702d2192a35fcc3b0da21afa05ec8a9017a241a0ddc1bb0dc1097634e883c84130c6c12e820904451d763ae899e943b0ebc50e453d8a7a192a034c04f00d2084a4ddc72511811ac64cf89bb13561ac225ac8b70e1a12d24e6c8c10e46230a328c86f0ca1251628289cd0aa103b645e814f06ca03b2279c57d128a13ca3dec16102ba206c20987bc89c3297c52e812d09c20dca525c8bb04320e5418d80a50a6e13144cd4601832e1802022c8bb074622dc10c893d05ee011426585a6948f230438681349133085419b47af92521eba401c899117519d645b88030ce9183645a804d073a0bec126860c945b2b5c2cd88f6919720ec4f443ab874e0eac465455d91760c6c2ae45978b2e183a115c22b01dd1c2e5168c64843722e4342821a844b22f4112836306b11c1e383870b1356302a241c3e3090519a633488b4948b09643704a4380c60c2c4784a41917e0e741c741af835e275a47bcadf13c5121e2438a328f8f23dc45945478c7e1f1a128c8b504a2170a1dfc3d10e4a0efc2a34a3f87be22fa51ec3e5117d28ee0b8898494730f5419c49398cf2234449c4a0b941622d21fac8b30c8a0fd21f7c8b70e120fba51bc7b90cfe194a3b5c4bf0ed5289e59c8b4e93d72ffc22589ea8ed7289c3b5497987a2194a16cc9791181001e6328c6705b2001c4d047598eb2310a0ddc1bb0dd528d6281855294430ca446085af0e3a2882517cb15070d28b64d08c66937b0f2c1e1896492bb08f445e45bb916a0bfc02685ba830714cc0c1463589de25e22cec41b0a91147e4ae88ae8a3b147c2ce4371903614721b5c6210c690da61b4836b06e2237232ac8ab0c8a125c32a4605866a211416a45fd95d62ba45a08b43137a18142fe49ed9176085c4f64a2b8a061ef2514c14f06b5289e4d5899e944b1e4c4ce4a238b5e22f2510c7911179287e42488bc8df7301c4cf86fb18291e4e4de879280c301844594a1d8636192a3d7ccd70eaa1eba156c6e1055a1ba21afc8bd074e0d7c1ac497d91820d6c45c83d112f928662b483bb0046096a2dac6a70b6924e602b8464923322a43f2862f08b224e4289486391821f344d8480b883618d23c9c435125e22c40018999066d1436405850c861b0c3446e43818702237232fc3350cfe197a0fdc1fb11711c5e254800301dd1bb645d821706c607a21dec3bd11811aa63be89b08cdf13bc2d7453b91821c5c23f43cf91821c3423f425f84be00321dec77d10b22592049c4ed0add021617c825a810302140498080877715a42a741a587960f0c058416787a21e5203bc25f02cd01ae0d280590226011c035807687671234245877c86630ea41d988ca85eb0c1c17a893a81a303441dd431d91821c4c23f428b87960ef432741a3917a0f3c18e8680819f1aa43dc89190e3a1e4c14581a30f9a22ec21480ce8517068c437871d0852033c45d8863115d068e45f853b07ca22ca067c1a3116a246435488bf049a19bc34287b9072a20ac45a86e10dda033c145833092f321bc32046fb933e1dac37d8c129233127c45983e5117d22764a486bf92f231c20d1c1a3117e0f94459440d88520c4a0d1c49f1232103438e849f113a1aa434287b90d7e068c41586ec923305840ae87b4920b0f1c46e49018fce1f4c3f187bc8a9f22ec19b85a30a9d1ef63d285488bef1ef42fb419f83ee018c0cf487d91760e5c2b4425b9152134412d833690a722d41268904908f22d412685ea87a30f4445e887d11710bf617e805704cd20fe04c89191171107620e8ae901760fdc560890115d51a561b286948d43) (ReplayFast.packedGroup 6 0x22cc2988a6d118218440b9892316ae05c40bc8ac107ee28b44a28947118e27a43148ad70b0629242cd80c5146622ac454888f12fe1c1c4588a6717ea28745318617165a00c4017802b00660d4445c8a6b03460af465f859b115228cc0f8844b117608fc45e85b719e2334462788b90f161e3c3c688ab111e18ec3238a491a460a144608351093a33c42258cd1117a22a462788b90f121e2c3c7878d146622ac691859b0022003c18e86130192213c39885b7063608fc43f8c5d18e611cc3a387a919d2335c49481c118de31646218c4518720be42f5865f0e2a19cc4b888250e6a1ecc19b4285916e30ec17c89b518ba1cf4621828514e20e5410c82710dee197c001828917fe15bc33d88af162a24bc35b428599a222f40f888ab0b6e0c6c538871512e220941d6830b05060ff419b84c7050a1a043438978834714c41a8817d14da22cc0bc858302e2251c06288a9117229ac66888bd189e18443c68b5715820fdc5168945118e27a43148ad71492166c51988ab111e25fc3838a6717ea2874531849d005600cc5f584bf0d6226e462e873d034632f465f822708fe22da0d1ccf11152127469181a311761aa445742bd90360af23d9c1b50d01197e45482f9117a0c6c4558395043209c418280e702220ff432f8219072a22f418d88a90b4614dc182835907920f1c4f880e68cbf1a1c2b745eb8f66022c4b343fd917a0c6c14182770b4628ea11fca491156223c4bf8bf5133e301c5ff8971104a0c2c02a8999162a093a0d1c5b7044e22dc61c8613188629ba0b9c17d16ae05c40bc8ac107ee28b44a288c1116629b44a388c713d218a456b85310b0629242cd80c5146622ac454888f12fe1c1c4588a6717ea287453186171a4600c4017802b006605cc19487d70fa6096445e8cd1117632fc67885b703461a9c46087270c76191c455823f104a0c2c45c81f112e222ac263805514e61c6a11fc44b117a16dc6688d2317fe301c4cf89b911721ee42b786f7109e22dc61d82f91886317c39e8a7107fa1c520d1cbeb044e12fc35888b7187226e46218c5f0e7a22e4627861314dd05ce353817302fa2d5c0b8817915820fdc5168945118222cc5368947118e27a43148ad70a62160c524859b018a28cc45588a9111e25fc3838a6717ea28745318611093a348c018803306a2068c5ff8c070bd6112c678899f10fe08fc53588b8847f22e432f8665117622f42db8cbf19a208fc3318c3b1886317c39e8a710f161c5435d856e8bd72304019872708d600ac2f588c10e4e1a4c45745eb8bd6216c4574a6f98b231cc6378a6e94e70f44340484f8de61bc4460822d067216e442784c887fb0e540e6c21904e1068e4608727116605cc2c180c51152184424e861703e2251c4588971117229ac33f865f00ae0ff445e83ad039a22ec14181a287fb29cc45a88bd075a068c1ca828907f929ce45d8693115d17ae45d85eb116d29c636886bf18ea29be0e084730f5d209645e83ad104929b60be88b30c4222ba511c3290636288a535c8b30cde127430845959166125c21e40b78b2a22da02ac8ab016e0152354c6a9118114ce2998b17107529a65f98a1694cf22a4455888f146629245ab859b158222bc18788eb16590dc61b888ba8f3b18843ce4841890619244ce8bff138e138421c42a1916a22ec45b83c305ee0a823d0c7a11081263e2cd830e91af2fd425f46bf91ae1afa3c3c78711811dee45b80870599088e19984cb04451996332877a922b263c48a4a65916a09342dd4a6393f625f439647a3916a0cdc26282fb0f45296e2cd89d10c91292e2cd8648935f26d44db897d9356301a141c8ab0616244205ac8ab012e018c26880b50505247645a82871239207e381859a8b3b206c2ce41a3917a0c6c41285a3066e053c0d1897c82df05940b780a690070ca43e6880290130f9445f43e387c6278c4d788090905028e65e8c5d0e7a254c45d8cd118b2207c504895919be338444180a3106e292a2acc5591305275e58a88af131a275c21a8b2d0c910f9e3e683e711811e8e02487a29497252438b8c6e9487278c0d480f8947f006c16c40c38c9206a40614a3b917a0eb41ac423b81f208ec5244a2f917e014a3bac81b145d1dc64a288c687a70f4c3ba8771069928de317880a945f104c2b8471f91721c7c10d425d8f72097227dc8b3092e13ea515c3af0c55289e59a862c943f0f7c1de48a397d622d44da89b7118a301c2cd899917e61c0c45140f981f2278c4d7880913a1256e4fc8a2c8813102445b46d59582166c4ad45c58e06166a204c66d10ca171420446198daa1862314c60f128a1b5c463862887d327e41f449b7984626da4dccc2313711cb6611872c90ff30844dc470790fe1c1a50ec87f18191f0e3e18706942f1f0c6064445969a11124ebcb4d13ad27f659d8b4e883b107459149a3883a2c92005c41d001502ee05d8b22928b02ec592460f8176002a061c0c30c1d17fe0618b2087c70f8c2ff440187c6100207cc0f90bfd1a8632386a08aa7064c2a9470f848e292a0e4c1c9145d02f60bd8a16802b005405e4045808a22d231ac635118119be33788c08cbf268c32f4341868222ea1c3c1c9070d187e0b9870e8c131a7430445cf8b9e22ca30dc52f0c76187c30d44338fb210ca483c907117d249e0a089449197287445f471b8e3628da453ca431155)) (q (ReplayFast.packedGroup 6 0x28c03584950ec22822035c8b907be230442c896506520f9c01780a3148e0f4405688bd02aa0ebc386881f14de1f4c3ea83e512260f5c1ed88ab017207dc1b480fd02d22124035864b116a1af405f80b9117a0be43f88085039e096c51582bb01d6028205fc409031a062c05f40fd91720f7c460885912ca0ca41f388bd075e0f9448986210a0603f40bd81a71256159430b41a787ca22e41ef80a3116a0bec4608859005e25941f388bd148e0f4428188ab0c420ca405683d707b60da405c87d30faa05ec30b80a7140a039c02885650aa103f61cc8a6b0c6103ae07e82f2814722e41ef88c110b225943ea87d3014612543e440a3916e0be445c83df118221644b283e7117a0ebc3e9832907ca00bc051876b0fc61f9c27c81a712821c8c26483d1015a0cec19f833d0c960b3c14f84d2814722ac05c88b705f222e41ef88c110b225941f388bd075e0ca401780a302d20e4c325818d0316281407540a3949227e401788ab050a112c45b82f918762ffc45c83df118221644b283e7117a0ebc1948cf107ca2d5c69183d707b62b043108503140a10d407c87bd18f61ebc3cf84c90c521dc41e8872913d202b410383690b36313c051881b0a0602e4131817b063a293407342638c96098c40580e681472fa44e580a3188627ac5f980331016208a142c8b907be230442c89650fa61f5414284950f910a1645c83df118221644b288ab0a921f8c65e891311720f7c460885912ca0f9c45e8329116a212421a8c7b15820fdc52480f9128a22ac02e802f111e22dc28186210fde2fac17c8c3b075e33443e987d519e20f945ab8d23073e0e643ed88fd02ea338430b80a7099628cc41185ff08be27a43e182070c4222d445b82850bbe0d422a4c02f017222dc1ef88c1122622e442c896507ce22f419488b510922814281862105f21f4c3ea83e507ae0f6c0d3872309920f4405683690a91069e50f8571034e243a2a4c1c30fe2257a133c8b502f60e24526826689f30f7c460885912ca1f4c3ea83e506fa287c2b88783111a243a21ac3df118222e442c89650fa61f541f2892311f10e6e4d081fa872705a445e83af0c960e6c1c983db0cb6292a0e5c09700de072a06ec3d101ba0d62035c16903ee01aa017c8b911620f7c1f2879f14e20f7c45c88b1118221cc27c832914de22dc17c873d117a0ebc61d88c30e4a1e7c0b08cd1142231ec1f289cd1a46244c4478935189e29b4194816119e22d5c458843511721fbc4248ac10c42140c030890f0b9e14d41fb8a49034e28cc30b863901f217fc46485491202190c4a289fd1292104416e88190fb632f43858ce1005d29b645a877502d2192c2e78a6c94e313c44554a6f918221cc5234a6d940a06340c580de919f0264467475f92461d7a535c52f14d50e661cc838e94d715942ee458388d2194a1a8cb2d18762ffc5f58b1506a22fcc2058582944f10cc30246e587be0af2122c2450dc925264588b2b086a289a420c48b026109465ff8a491156252442040db916a086412840d181b603421bcc8bb042e0de433047a987be348c67887a894b308f44764a4b87b605a41d780ad0c960e6c1b44a4380161b5c58a841c94131ed421e49cb97d222d45ff844b1395281e5198766936f292c4ce498197e627aa4bec395119525e64c685fb0ce2139c0ec4949938e18044cc88c4925f21fc4be89b8810b008c0108017115202e404244e794be139c52e402f8e0e2374103802e8cfb13b433e834c91bb2ffc4fa87a0914719244ce875d97ea301c3ae46398c3a18e243dc743138d18065a1860116810096012802312291d0e0c2818f0e8506560ca81970e85213e00b801d1229194646087cd0ca1207e45e88c109921e441e889368f6722ac10983db06d11ebe460872307791e864da89d308151e7e4e683bc8ed722fc1d7831b120d1cf6460887105791b9e3cf86e68e6b192409685fa87df1e641f7471f91ba09d235fc87b08d21c7a35ec9230cb11ade4ce876a8cf72304437898082c705040b1466591821f3400d8650888311044eb431d8a6205a418e456b8aee22fc2b586ea8cbf26743ac46158d62310a2facadf148517ae40a854a80672cb4019446f87ca18521e1c7030785118e46084ef07c228fa1e9cc3b13690c564cf89b8843b188c42a821c837322e434281b910a217d41e9846f062a118c1a64067891e019a05bc8b70e1a02da0efc49903be1842124ca0700e1082e124820a8b07160c5044173918a05ca2c1c583188511162e385ff16690f0e5968b3507861112064c9f501910b7e63282df18cd171e2cd89d686a32cb41a8459f83ae2672205cbf30815167659688b117d61ab445189af0b3e275c5f9458397d61bec2cd86488a03096434640338e0600ca227c7030881074604a81d0881728744d74351962a1fec1a843fd803618d21e1cb150c910d464eb859a863b140c2ce42bd91821f3427c409f813e33c42054289916e08641e182ce850b176c2e5808b0a0d080645b82010a0108fe00f801d1156134405c8a5883831a6c33241a38b8e113c3a7874480cf1c743d0404b8096019c109417d95ae256c2fd881e801f0f7c00741738f261af20b8c8c7107623ac58b40c9936a225c4db40c58b361c0c2cd8b57115e23ac5968033966a275a018c505125500be62e873918e6254c4ac87ae80231afc4a4400f82fa) (ReplayFast.packedGroup 6 0x33c465f814516ae292456080f913f2251441d89e9115630ec5ff844b1182103c3948207117622dc10c888f197e025c344823f09ca1f6427780a70362208c13a86e90b32237437a87f708c5051626985cd028a1f6427780a70362208c13a86e90b32237437b86f50fee266c2314145917622dc10c88c110de0a2c14282d1014a0d0c1a9811f028e0512081c64b0aee1f4206cca010c1611841ed83d702ea0c9c0c6823d0c961984052834307520e0419b85050332047c081837f06320b341388331011603640e985da828f051c114446383b20b4c6678540882700bc45f88ab00ba0b9c0a888b900a60ab4460886f0d0a09cc0fb80b9031a133c45d88b704320e5411e826305a21984052850a880f244c45f43e1934a14ea156c3df117d09ce45f88b107ca23aa131c8c106520c9c1928965010e0fca0dccc43199e15c201fc6210d0a230413184130a6a243c30b86390362190c0d982ad0dd21bdc37886f50d861b0421d83eb0cae00fc0dc426391820f8423184690075081641c855283a30adc159893c82f316b41db40eb8eae12542db8cce80cb330c2234053917e014c1f2852f13fd014e45f802f117622f43b58065116e014c45c861318722b041fb85b719a233c463d8cbf1156292444780f9189e0f941ef8b57118229bc314870d165a1dc44e089e901a6081c39889530e8e0f9c07f83b7098233a44d289591072272c46e8275064622dc45c870d07fe12c44c482430a8a1ec2069cbff0e52274c3e1406580ca1884404852f1235019645e802f1176019412988bf075e0c6c45580b90616018c0e383db05460f5c26988cb0722034c14182251242084c32d814c81a7202447588b080cb22fc1f280650c4214bc48d4065917e0f9401788bb117a1dac5608a4901f20fdc03288b9117e034c1a883df14de1dc4596870d026a0f4442d83af02aa0e644e0891307ae22ac4478c4f0c262ffc31085b719a233c463d8cbf16ae18a44f480eb116a2fa422587c30d5a27ec39889530e8e0f9c07f83b7098233a44d28959107221fc4f58bf304ea07440698065117222fc01788bb06a20f7c53788bd115618841eb89130e1a216c1d78155073204d41e880eb116a0c6c2928687017205e40ba85310c16185c0a885770af216620e8c09104e61932075c8bf117a22ac1ed80b905f20c6c1918395043201740ba85310c16185c0a8830701d6081420340eb83ee22f40aa83af063607440a640d380ca22fc45c88b107be29ba032c8bf07ca019429789fe80cb22fc01788bb187622f43b58ac107ee18842db8cd119e231ec65f88b91156292444780f9189e0f941ef8b570bf22cb43b8862913d2034c45f83e516ae00bc45d88bd0ed62b0452480f907ee17e43b889e90c52163445581f702aa30ec17c8621075e0c6c1918395043201740ba84cb01d622fc48988ab0172017401788bb117a0c8c0ba860b02a20f943b586210a62185c2658219072a2d5c56083f7149203e42fc86290b1a07dc0aa8c3b17fe0be41d7831b08961ca41038205060a0192075cbeb10a61f0c182820700c9034e45a8be913961f0c10384350ae2254c621874713d60f9c5f980ff0f3a09d41db841b098233a44d2895910721c5c254801d0a5e18c420a8647104203aa032c06501a602741e8807d029901962fc8b2d005e22ec45e876b1582292407c88ab162a2c7c59a88bf00ba0c8c0ba84cb07fe08641ca83e516ae0fdc3b889e90b1a0d441ef815518762ffc17c86210b6e0ebc18d8cd119e232fc45c8263060a034c28381d70992263439188dd0a82208c2e784ab00c90816455805d02ea132c4cd823f0dee025c26985790aee1b8c102406580ca17522fcc8bf07ca23aa2efcbe9116a20ec58f89e9139615c462189eb17e6166c220458d917e22c41f288ea8ae310d462c89530866154e3a389590a930f9c4d280ff0a7733a429d454198f6313c21a89530e8e0f9c07f83b7098233a44d2895908663164621859b114514ee26083b6813731bc04d447588ea1d5227cc47519b112564948754888f24a466c444598be31d221acc5d0e7510ce62e8c748813183c36e43e98c1e1b5a005c00b0dad0f9e691875a85c7348c17143b79a461b3a1cfc08b088d06e643881b887331a0c40f43938c42226a1baca3f1181065e0cb85528397072c458432392fa22fa0aec323144500560ae87748027004c00a434190b20d021adc1650c3d082e14f820a86a30f7c460433f886622f219ec71b11710cee0b0853a8193032446e431d87c617fa0c7c22b083203ae45d831b18ca319c452822b01de1dbc2d1818f01d6152c49382a7873e16ca06ec0dd06b50a1646089650efe0d2a131c8b7117626f417c831b115607dc05c8219072a098c2fc82e7140109d65248ac101f228cc411844484c722dc45d8219137a1dfc16b85368493166c4bf41cd81e628ca0d3c58d0a950636455811300b209d20c5c8bd076e0922039c8ab017222dc088808911ca01cc456417b91560a9c472842d08f105ce4c98a1881fb016450085a281d7319463384a90eee1502017c02f117d02fe1f489e281470e8c0e640a186ea203c41b817280d722d45f48980805f0f94017852f13fd00be0358053116e22e41ef88c110b225941f388bd06520f5c01788ab086a02e41858063038e1ecc1df80ac80d722e41ef88c110b225943e987d507ca))))) (q (q (q (ReplayFast.packedGroup 6 0xfc31081ed117e0ebc03988b5115600bc45d83951172057445b821905fe1c7429883df03be02f41e581a5036a0e64056836509a202d402c85a3060a280403e82e9013902f601f8621117222fc29881df07fe05d402e81ed117a00bc45d8073116a0e540ae88b704320bfc455866101ee00bc45d88b700e622d410c803f1172036445f815d072a0d0c28286210a620f7c05e805d117a0bfc38e88730bc218e432180b110aa0e34133822714160c7c18282dd07360b3207bc0f7049623b42d382e9140103f607e821281ef22dc17f80870ef6128416780f70395017645e88bf005e22ec03988b50c4201740f880bd0645017601788bb117a01cc45a803f117222fc0ae8395075e192c45e88bf116222ac01788bb116e01cc45a8219007e22e406c815d072a1c740d2866106c60294268887300ba18840ba853103be0f7c26480b500b20c141f940b585d6107a039c0d900e602d4081803f0c4207b4455806311721c74185883f11e1040e01f80d9016a099445840b5915601cc45f83b5007e00bc45d88b901b2057438e8621117a05340f681550a5e077c05a817707b20f740cf817b122206b408781510612026440680dc816b22fc01f802f117622e406c815d00e6053431081ed0a5e077c38e88b70c9a040c01788bb0c4222ac01f88b902ba0ed403188bd0a5e07b40ef8971044a055431588e90c2e193424e816309a602d41b283890aca00c42d9410392e222f41da88ab05060c2c32583d70f16168c1c8810282f725c411288bd1156018c0c585a3066e0f441e6835903561a1c38f416380020cd427b85651255053640488eb1161040e45e83db02aa0ebc05680dd079a233a039c8bf07ca040c0394143872a0d2a081c2ef007d01ce01f88b90206050c45e8155117e0ebc0b180d9007e22e445580b9005e22ec0ae82eb07ae01cc0bd83d1015a24dc0c3814c82f722e434e87b907aa1c74264885102f5061e02c87b282f71a84318416387be22fa0a1c8bf07ca050a0a5cc4f0ae1051e39c886908e6154a0a2c7470a91050e47588b0820b06a447b41038d4615dc31840bf81f206a405f40d9935222fa030c1f10c2d014e45b808905c2027201fc8b9007e014c45f83510c4201843eb87d902060362030c8b9007e22fc1a883e5020a1c8c3908060820b22e445f805307be0b62081c8bf0a6a0f9448d40d98f82220401d403f807e283401f88bf04e622ac185806303ee22dc0e3829f112a00bc45d825701720f7c1a888b900a621bc48183290f022fa44048b57149227e44018ac101f225141f4846d07b6084c08b83d7076a192c1c881db0fae1f6408188b5103a229c04c868509d60a94221828f0d06214442a86211876313c141892109aa33c463d86df0db61efc29f870308be27a43e182070a5e185c1a882a50d062154428853f16ae32fc58a8565128e19742208b2d07d6102c5f986490782200435b87f5037100fe02988b9055a2304437803f148d01de0a184ff0a3a24aa01fc8b705f222e402982ad118221bc45580b9117e00bc45d803f02d20e5c03b83d701b20a9415184cb064a061c1c1813f03a20f9448385b305ce0ea41c0890311ca073c3eb80990f62133425940d9915602e420388b7055a230445f83e50c4222e401f80d90e421c8c3d2861705f20bcc01788bb14ca014c082882b00a504162bb847881b322ac05c8407117e0f6c17c88b90b4a0bcc01788bb07ae29941cb8053055a23044378273007a08f43208099065220ac483847902f60ea42b5837909a207541c081a10296058a01fc8b705f2101c13988ab03ee02e402988bf005e22ec01f88b5072a036415282a305ce170c5008a5881b300fc45a88bf116e00bc45d840705f222ac02e8219072a0ab446086211172014c437868501720bcc2d283e50826098c39187210b4e1e9427286110fb213bc0fe81b110561b8201fcac10c4222fc45588b7189e0be461d84071172014c15688c110de1a1413981f7017231ec01788bb007e041401f88bf055a014c678802f07ca0514460862111721c8439187a50c22185c61d8ac102a2313c63d8cbf162a051c5ff844b17d229244fc80f9128a0fa45ab846d0e52081c46086850fb213bc05381b1104616643fb87f301b1051e4608147011e07f20a3c8c111722594428885502a21a820a2c8bf00a60ab44608151007a22e443786410fb21a1442183e50c4205143ce84ec828b051442281f90c990516342856e820b0f941798a0116ae0a944818683031a1f5c3ec885510a213540818b1517fe112c5f48a4913f22b0407c894507d211b43948207117e22ac0fb8cf1197e20ec58f89e9139610d44a981050f7e1edc29f85df0882333c5f989eb188631642198959092a1ea467484471986252c297818e820b1a142758099020a10b418941038e22208a06ccccf19c2177a01fc621116e0be420388b900a60ab4460886f0d0a09cc45581f7017222fc01788bb072a086402e80d9117e22ac02e802f11760e5431088b7055a230402988b90d0a05441f2826308261c8c39087a50c2e184401f869f03fa1ad435984ef0462149a01fc103117e05d44558407005e22ec45b805d05ce0ab446083e50c4222e420987210e461e943088b5714922b0407c89f9128a09cc58a883b13d2014c0a88219007e2cb41318c3b17fe112c2078729040e0e544378685111e) (q (ReplayFast.packedGroup 6 0x9d417088af18f62fa41f28b5708da1ca40fb88a9054a06c445a808108962ffc518840102d206a44a283e917d20f945ab846d0e522b5c0cc89e90d5a27ec45482e1115e09d45018a491176067445e85b719a2047465f8c7b03562fcc03581f3125e30ec132861312a61d1c67883e701fe0edc2608ce9134a2564627883883ef22c42998a6f13d230ec1568207082207ca0d5cb2d055a2cd44c685fd035507ce0358c43028f2fa45ff86ad17e601ac49788bb117a16dc678814683572cb41568b3515ae2c540d5419d917222d4040844b17fe2fa4518840102d206a44a283e90b362b5c56084830e06117c3808729115209d446082a505c222bc2c78a490a5e106c45d88bd0b6e33443118cbf18f60f9411886eb16ae197459683c30c8e00cc67886ad17e601ac07e892f0296310c0b7cc4518761c5422c80b5045a0c3c28984e9045105a615288b511520b5413a88c105c222bc45c816f001204ec0ce816911760e5c465419d867e0dd43eb83e50fe105be17088bb117a1dac15288a902de22a408e82a50a5e07cc45a88af117a0204048416f836222c209dc8c11152188c20d852f011e0dd400d87d709de1a0c3d8844d10aa214430d84bb0f4e08a2048c58f0a5e106c1d788b90c460f9448986eb02de15e42bb85650aa2152c27b80910c0a21140ce80010cfe1b840a88894823b22a445588af054a188c322848508dd02061528081115206c2040c2a505c222bc45d8275116a22c418280f3117222a413a88c1054a0b8445788b1060a22dc0fb8081117a0f944c8848d091613bc19f837481e722a43f284890c46106c2aa84590a2624641fd830b1172031c1f28a56818f230442d813b148e259441283d106521a0408e408191760e5c12b830b07ca188c1d6831b04a614bc43e80f303be1fe40f8898510c205ac3d684cb12ee031c161808083ef22e41f288a904ea0a9445781f7117a2304047852f1182173c0b783fc83ef22a445a8275054a0b844578305116e0f946788c3b146210045ab86d50c522fa43b889e90f86081c084852f0b36106c5608b2d1162188c65f88bb18f616dc12983db1172018c56b848300662fcc2058155915223040848a490b362d5c2e7816f07ae055404783fc82ab09944a98be9116a28c44548cd1024a0a440a540638616095c0fb8063112a1c640aa430591520a9445588af090a188c322846e829b2fcc1878a1d097e0532179c3e505d30cec38842e1917209d415288af05b622a216ec4c30cc90b6e460885907ca25941d98990824b313c09288b885a325a426442cf916e215c31b42ad946206a415642cd936a102c01281950b2200ca156cb15163d06ae51888a912f211020bbcc3b17e6102c603826502ee052a0a3ccd1197e06ac3098146854b22cc1f288be829b26d40a642739296262c1394291861e1d62142c8a9116e0a1422c87ab09790a3e220859a850f1d0c2544285916e1eac05b427587be22fa0b6c16d04e90a0e331885d0a5509d629887f8812f2cd40d740819156025c0408035132906e60dc8cbc84e71b4444e42678c061112132cc4f086901664fb8059127d098e0a8830b0375092e50b89ae834f0bdc26582f2833f022c33a4155875e055429781a7033d03d645d83a106860d2407a837b066d09161858244848326cc45a423f916a0e541238215050e09ba119c42d046508c631f86ea8457293c495411d823a236c19b411d915604744b742298b7a17ac46641b78e1a22e2097c8a9097206dc0974225804a27ba102c9fb14c6189c44941d397fe27a435687a1136a263430088c480131efc00440a787ca029a0c6c75d188505163db83b8824f33a40c6412594be29740e98125024e20e44ac814483db19242cd41d5998a13e20e9c67109ce08aa0e5c4950eae160466841b98b6e254202cc059045506ae65f88bb117a33442db81aa836314bc31f86ea835b252c4b188a513c21b320d5cc3b02f106a62008a2c834323043938692831f2304439818e828b22f4668836d028906664d188c6831f1c34264418d892a0d720c5c2910481061e4fa80fc829b1ce44cf89530e8e310c1f38869029905e65ff8c4f02f222e20bdc793136d043e6328c6705b61dcc2cd810e82f32fcc46e8c07086a15c40bbc95318861d1c4cf83e7109e1d0c07f822b02f105d645c88730b05058e41c814d81fe25641f0410f8f260e12082c10507c5040e3b88546805b22e43b2802c81fb27ec531844b111502b6260871711b1016643d86cc807f044c484402f80b222e4056803f092e22fc384802f117603f41ef88be81fb230429085f7065208341ff88b5117a0e5412683af071d02b601f88b900b21c24056820d07be22fa07bc92f01b3254c10240bd80a2227a056c8bf005e22ec45e831b075e22ac01f88b900b21c2405c80bd03ee055405683df117d02b646089ad10b60f441cc80ad06ca134417580fc817b016445c88b114de0f7c45f407780ee20541ab40b5918221ac523407d91760e8c2ac4073915602e41414059807e14b402c405d8b72284a02cc0d9007e22e4017807300b21c7445b88bb047a22d410c82ff0f7222fc0ae83950cc202941268a0b11da0224166850b0fd1016601788bb117a01cc45a803f117222fc0ae839500b205dc1d7864a80b322f401f88bf075e00bc45d8073116a0e5445c815d0c9622f402e815501b2) (ReplayFast.packedGroup 6 0x28c4200876b0aba2c5456b81a90356066431489e90e0e061c5ff806b13ea01b40b1852f0b3618c42bf8647015a048c460816f089626d461d845910b602d44b380a70f56150c28b88450345048e4238853031204ba056cc4f1172334451888a904ca254c3a3812507ce165c07f899d076e1804056406d917e0f945ab8a31117a22a445c815505b622ec3b581a902f22b5c0cc89e91182280c52488ab116206ac20086290e0e018c40389db0912061c0358bff162a31ec1ca831b043232fc12683d707b60bdc6788b2d12ca26f442d834b0682255461d8363024623742cb806d18861d744ce818903ae076c14a80a2825f07d409741a384861b620b1c8bd0b6e33445fa875d125e0994036895318861d1c61d83e70c26058a0c3c8bf0636093412983ad048a290415187ac82f322a40aa88bf036105be410821c82db166c1874155947a22ca05fc8a90c5e216c38687ab080608d405f8414828f230442d818e81ef2ffc35688bd117616dc65f8cd100c628c40358bf301ee1cc460389530e8e0f9c07f83b7098233a44d28959107224bc4cf84e108e22c540f640fd85fa19e207bc6ad01fa2fcc39886fb01ed04be59688b103ae0cdc39a899c812f05f42fd8096823b1a9c333411b82f2166c0194101918221cc13540bf80c622a436383c48143337c67088830141023605f81a8810322ec1d1856880d72ffc0c3406380c60f7c45f406380c6046c04081dd00d622e445488af0c4622d446082d502aa193400d848b0c69018e03183df117d018e454811b00d622bc460806310b61bba031c8b5023602040ee88af00d61e7445488b9117e244c16d88bb117a16a45018a49115630ec0d888b500c6112c5ff8be900d618045188401165a10240d48ad703321c043948207023622bc3ce82ad166a18b445488b91182019c63d8205034501ae45c811b00c622bc45a806b011a05b40fb408d917e0f7c035882b023622d445482d5117222bc311808111820b7443788bb03ba0474080864d091613bc1ba89bd0aad01ae45f83df117222a4457811b0c4622d446082d5025e22a445c811b00c622d4460806718f622fc45e81a3115e188c2258bff01022fa45188401011a2b0451b86d5083614bc2cd81dd03621bac5ab81090cba2cb43b8862903e2191c4f48a490e5202443568ad713f6120c019806b03e605bc0a3412f916e0a143d5845910b6122c469890d045e2592046c11b116a018c45488b91182019c63d88bf117a068c457862308962ffc0408be9146210040ee82db16ae193450188bb091622ac524876b055a06a44a283e908be11b44f487290d5a27ec046869b108a1f740d581f318761c344e0822f0f09023645a806308962ffc08d808103ba2d5c5f48a31080222a445c88c1117a22fc45782db11761dac0d4894507d211b43948a0311562924156845f13d21ab44fd82d5049621f42bd8ad70bf6019c63d8623083614bc2cd81b10cba00cc0f98c3b0f5611641168a470a2619a404685b90f6e04bc20b84df08b9092e460831b0f221ebc45d420596ae06ac0f941a3917e22a4458811b0c7e157a0b6c3df117d055627a84d682970ec412e411b91660f9445f407f93322632031c06307be22fa031c8b500c622bc03f8919115622a40a588bf023628dc45880f31175052e45983e5117d01fe03f83df117d01fe03188b9116a22bc03f83fb1152188c22c80811182216c38681dd14de068c4b2820d116222ec19488bd117e0e5c1d68a030c9a192c4558489091605b418581f1018e144a08dc2310a5d01fe45983e5117d018e03188be80db22f466885b70295018e1ef88c1115e22d445488b907ca22cc311864d0916123415288a9115e0f9450188ab07b622cc3118b5711720a4463d8275197e22ec61d88b717d222d451884010b6e094c297823111622cb403188a907ca22cc040825704ea22ec29786eb03e2230411888b1116e094c18d83ad115e280c455830b0c461934246848b09120f5c1ed88b905220e5c4c2886100fe1eb4265806d05ea00d40aa886f09de0dd4145811b09ad05561488c7b04ea32fc45483e51166095c45d852f046228c42008b570ed606a43148be915ae06644f487c3115e22dc0408a03149222ac45881ab17e628741028c3b049609944a9830b0dd607c4311864d0912094c1d689850f5a01b401a8b1519e22cb42db83d707b622d46688825024a052c0eb85970cbd018e56086d50836166c67887710c52018c4f48ad70f86120c103803317e6102c0aa42a5917a13bc2298a2682370eec282811b14290a4646088b5115222e403383e5116509d645788a904ea0b6c45c427587ca22ca0d1c8c10f561c3442b866d079e09ac24581a284d723041688640810322fc45482a5010209d446088b500ce22e20fbc8c1116e0d84454845910b61eac16a86230d0a19ec38687d909de164c46887b103ee210413586b90e9615ba0fbc8a906c21554302419d8836319463384a90ede1ddc2c484250dea10fc2718228827714f433f869b0f89020604082a504ea22a445a82e1115e04ec45c819d118221bc52388b70d0a22ec1cb882b05aa0c6c1f28991091613bc1ba851102d20d6a0cec8c105aa0cfc1ba87d707ca1fc20b4c5e90ff904ee04082a5116a09d445788b9023b22a416a80090275020645c8a31080205a40d4894507d222d4040844b17fe))) (q (ReplayFast.packedGroup 6 0x21e451d814f065d0bce25b889e85c70f1c4f8420380ae080a170c7d50a450b7e5608a5a8103020426241b9965a2b5c560817b13a2171a0cac9dd032a06e20dec1bd07710b6e4558a49111e1a2a156c4190b1220b415642d593a20922168c101034a21f42a742a7917614bc254871708321624493854b06ca0a9a038c68100e1091662782448587044c08883ba84e707b44e389590292269462c81a304e60b0a15bc1a915ae17ec16842b1878e0f2415882b712650b462cd89d4858721d40148ce5013e03fa066c0cd06690ab620c854c854b1e642288744840b0c54102814c85372774102820682f7256c56b8ac10b3627444ea40cf92b205ea063c0c7019e13ba080c8c10e3a04020dfc8c10e2606fa14bc1f90c690a4607a8380851f081c1338c5912b212440d5894b04e60b7c4a7428b87ca22fa012cbff0b8e221401242858f86166c1e1427597fe27d411f426f92b2081c0bdc9d9035500960c689dd004a06540bd425d84ba03fa132cb15165a1fec5ff88b1115e06bc44282648357238c3ab8189035603fa03fc9e900fd09964ee8297053606540ed81b8844b068c1db41b9831a2774112899c83570edc0d181ab037221d212ec1d3076d064e61c818d18b2064a129c95903a726940d1407f91ba01fc0e941b9837232fa005c41d0015093e4d1800a849704144d14249889e275a0f6c83904ce184c0f64245825e099c62c896a832730e40c9423f97fe05bc0bb89d3110907de5ff89df03ed05b6596816d03ed08d60b78177110a0a5c14d81db131908ae0bc840b0b3600ca103c8d70c29058e0b1897b02f9064e1038193035906365ff818c840f30e445b894b0ada06b65ff81ac805700ac1ef88be840b00940ca8a2483ef0c544e9814c83e704bc4e9814883db30ec4ee41dd989e05f20b0c401011a25141f481610e0227a43e18179081609220e4c3870bce2fd41274105880204140d441b192b627e42fa41ab99d6283a0d3cce905c5068e6748a0e833b2fd450e418999e20f9a014ccf10051061e4fd843482fb1cb421a4179840e10d20bbc9fb0e6105be396873082c71cb439c4161863a117a0aac70308bd053635889b882931ac4622412f933e3112096c85b1111049647988a8817f02fc1474123919208aa08dc3df05b5001e16f800681fb0cac12540f791a203f2079c23f1259030e061859681b316c44558a49111e0c72063c6bf117100560b08014817f02342e240a78606034a048c9e90c32034a036c84d10d6212a035c7ad148100ae45788bf115222e40aa802b00da31ec45e806b117616dc65f88c1116e051c61c8cd1146210041f28b571406276c5248cf101222b0436a852f0ee218a405f89e917d61f0c10380c7014e12d42528a5f08e2046a053c0c7005630e41f28b571462100445c88c1116e051c04886d50c521dc44f481550a5e02fc5f587c3040e2b0438689c1115233c44ed8a03149222ac031806b11760e540368c7b117a16dc65f83290c46334405384710235031e0158c3907ca2d5c51884011172230445b814701221b54314877113d2055429780bf17d61f0c103863103e2166c56088a919e2276c246848b0912280c52488ab00da31ec45e806b117616dc65f8b2d1162184c66880630c4e0c2c51780c715ae297c0e4814c8123230445c802b02aa22dc523809101b22fac61c83e516ae28c445e88a900d622ec3b581a9028e2b5c0cc89e9080218a4069820719e2280c52489db00da31ec2db8cbf19a203cc25a84a514be17ec08d40f391820f945ab8a31117a22e401588b70e1a05544e088a900d622ec3b581a9028e2b5c0cc89e90122291c06c8beb1872100431480d3040e33c44ed8a03149222ac031839500da31ec2db8cbf0652188c66880a70bf6046a06cc8b710b622a422c870d00c60f1446880ad8d761abc3a4874d0add02461f28b57146222f445c88c1005622dc3868155115201ac45d876b0352051c56b819913d210043148cf113b61234245848914062924455806300da31ec2db8cbf165a22c422c86131872188c668852f06161bac62781f1018e297c0be85fb166a06bc38382070e62254c3a383e701fe0edc2608ce9134a256441c840b17d60f143d586c9097101b6311840507ca22fa035c8c1116e1c344e087d505e622fa015ccf1117e05e459688b11152055431188b919a222f40318a3108020b6c1f288bb197e2d5c4038a0313b616dc10c831b072a31ec4558a49189e01b456086d50b3618c43b8862903e227a4053806b115222f40aa88b9117e0b6c1f289db00c622ec10c831b072a280c45581790c6207c4403824d09120bdc458830b104a0eb4369802b00c622e44608cf11152055445f82db117632fc1f2880718f6280c455824d13b612246278b57146201b436a81790b362b0445e825306360eb436982450546134c56b8483006629244588b2d0c4608641ca80a7061e10043b889e917ea2874314870714c614bc17b857f132e18c432385b719a203cc0b7819d18761cc44d780d88057211c1378853005609ec13b81a709020522035c47117fe034c01989f500d6058c1878ad701222fac0bb861301ed029e45d8a5f025a19c425182be80db018c45488bf07ca201c0aa8a03115609344ed8489189e122c5248c7b11720b6c45d8395117a0c6c10c85b716ae32fc1eb83db05ee33c40bc8b2d1162) (q (ReplayFast.packedGroup 6 0x22ec65e811b146603343b382b7006608d444289530e8e062407f83b7034626944ac8839040a2c542cb4037860622cc460885b031e2cb43098bff19a222f445a824d05f61fbc5f5802f15ae2d5c560859b0a5e27fc1fb88f7115629240cc888f037227444f48a69110a0a140b780370b6e010c45a8395060622cc310852f1182216c4b2870d0a061a4c17e82e10fc6238421381c50386136444680f6808732fc4a98747031203fc1db81a3134a256441c8205162a192201bc59b165a2ffc66888bd17d622d445d8cbd0236254c519868b061e05b441c8959035626944a581cb18b206240a480ff01420892007c043001e00da014c0290122059a014c029117d01b60f88970805322e401483df118100a60488709117a00a445a82470606216c0da8791023a22ac03688250d020252036c0910052030c0364095860622ac26880df012a1e8a08ec8b30a59037e459852f0c4227fc31881df11cd01b645d830311661c2445e879110b606d41d688b5048e01b4026839d0d4a0fc41ef869305c2248c1b781f101bd01b645d8303116614bc31888f911d2197424e806c81bf22d412382fb04d209e413d827711e222444e74029805222fa066c0b919be33841bb84d112c207940f1836c805300a41ef88c0805302440618029019a0f7c181880701be184c45c40df860622cc01788eb146606a456b824b02e22fac45a87ef17fe18843e38767050a2d5c4f486ad1872166c59689d500fe03144428163117a22ec2db8cbf19a2313c41c84730e8e062407f83b7034626944fb8c5907b60f5c13240cd860622cc048871307be1a4c066809107be00a4061809f11710336455865510ee119c45c409f860622cc389869305c2248c32686250c3a18cc42d84c9116a0e740268807016a21b412682fb0f9e037c02b808b0e5603dc413874d0e9e25d4098847e805322f406688bb0b6e32fc0488303116600bc4758807146606a456b824b02e22fac45a87ef17fe18843e38ac110460a145ab89e90b3600cc5348885018630e446e816314ce081c5968cd1162a0944368844508e61d1c45e88bb0b6e32fc66880290c2622e204dc8bd117616dc65f8cd10c2621a42398747031203fc1db81a3134a27dc6278c58805327dc4d281a3005203fc04f8ce510ea026c62786cc819b024418188b3018623e424e86310a5e197447488b900db1c4c49285030efa191c310852f10b604743dc806d019a11542ad85dd0aa2204c40c872b0b72219c26d866b04020d342e481bc818722fc048816701860f7c46040c3824a030c45c4125917e04941ef88c0835b126424781ce824b22d4092804d035a211c45d41ad81221c4c18188b311f223a424e83df08fd0496092809102cf15f40df4125917e22e40488beb060622cc45a87ef16ae00bc4758ad715820fdc516819913d21f0c5ff86ad0a5e165452481b9110a22ac4478807146605b40b1863103e223e424c8a67117a049445d8395063616dc10c8cbf19a218843098167189e20e20b3c4730e8e0f7c0c480ff076e068c4d2885305d60afc5008373138e0912092c8bf024a0f7c460412581220c0c45988f9117e1c4c474849d07be1aa2048c8bf060622cc04888b7024a071c455864502bb0c0c31841259172049445a8091048e22dc17f815d07be23020aec8b7116a13f438e88bb04320e540ae823d0b4d049645c8091116e06b40928166835b071c455830311661914318416787be2302092c091116e030e18188b3117a1c743c883ad116a091c17f852f0c4218c447c852d11d21c140f8849d12e2287c45d870f0432282c0b34091917e02441ef88c081230c0c4598091105622d445b82ff049a0f7c06188470b760144297808f0c4223e444f88b90b4a06ec0d981fd052e00ea061c3df012222ec3e6885912ca22e2048c8bf01220f7c4604091989e22e418188b3005e2b5c45a80c3162a107445e85b7116e08646688bff18762fac5ab88bf072a0c6c126885308ca2b0429788eb13fe0fdc11d8b2d020629243fd89e90122274403f80250456099c62c812500b231ec4ac84910356252c6328c67021e1de40d64059916614bc4ff88f9189e22e440388e9093a299c02c84910e8e0ef40c48cbf04b9049645a88b705fe0a2450282a0819f22cc42c88f911d212743c68762818722fc1ef8303116600bc56b88bb117221644b287d50fa61c4451981a9080222d445f8c4f197a33445ff88b705fe30ec3f78beb16ae166c297862111d623e450289ff01822cb40818923115629243b389e918f6223c1ed828513aa00cc11583d70b3a254c055860d1216073c58a81e30226030c2cf828e81570c0c459802f11d628cc0d4859b16ae2b5c3b38033110a22ac4478a49165a18842978c4f11722b0405582db0b12161414d84a9050e033a055ca33189e22e418188b3005e2b5c5ab8ac111920c3c0288125051e02ac07342c9840e27244ee41299176038407182cb059204a41a243238e1a22e20ddc8b90d0a1b84214808f10de06ea15fc8bb0716115c15f431f8a0a18f218ec8bd06ca28a2146c8b5055a0a3218cc8bb072a086414e8536862722ac1a6867d000a10b44df430987da24aa0ffc67903fe03da182c68510de20ac20681bb803606ea181c3e5117d0a1e41c828703d90bf6310850313621f8c52642f786d2053a0b3c16700e10bd63ff814f917a) (ReplayFast.packedGroup 6 0x22ec65e8651117a33441d6814705c21a4c1df879105d228cc0d4819913d21f0c0218beb060622cc45a87ef16ae22e406f8037028e00bc56b88bb0052230439282e105d228cc0d4819913d21f0c59688b1117e194445e8791077e270401283ad19a232f430982470c4e313c17f80cd056a0aec560826d0b3614bc310811d0c62120c2df89ff0e0a31ec0f88033115629241ed82e707ae25c4534888f131e053c0bb88d706d2254c0a6821312ae1d1c265827302a60a041aa404398721cfc021804d073a1a9449888ab05f6119417680af00d601bc04180a90b41010e1818b57116600bc56b81a9033227a45968ac10b3614bc08e848313fe31ec01988ab1492254c205888f131e20e41374037916a22fc01282470052037c4608725060622cc45b82ff006e0e5410c80db044e09b429786210e0a0bf4475863113fe22c40f8897101e60a8c26585c3027a0904190895c807f22cc47480f70cdd00de45b88bb006e00a445a88bf004a091c3cd80af1172037c46087250ca222f41d68791054601aa01bc0df118222ec42c88b900521c940588303116600bc06f802911821c9445d8ac1047622dc50286210a5e22e432888bd116a0bfc01288bf17d62b5c5ab88b1165a06644f482e707b60f5c176811b077e1e1c318879113fe244451981f1115629244b8888f0372263c0a788d706d200fc05e80e6804b22e406f8043004a00dc45b8147060622cc03f86450c6101fe45f802500fe119445a824d1172010c01b88b70c26313c01480df11821c941818a5507b60f5c04a80a1132101fe1778028806f22d40268847117d009618188eb117200943098091060622cc0178ad715820fdc2cd88f70c42313c01480df11821c9445f88b50fde2fac5ab88b1033227a43e1809f18721cfc03f8c7b006d01fe61c8303116600bc56b8ac107ee166c47b80df17d622d45ab880702ce14b45338a3310460364062807f031a026a04fc02501220c0c45986210086313c45c802901be230439288bf116a0ae415d82af013e0c0c45986210a5a22ac10c88c110b60e5418188b302ce288432688bd0cc20d0c25085a30a0a02cc2e5409f98f600de52a80370c99009618188eb116a22dc17f8c3b012232fc18188b3005e2b5c56083f70b3623dc310852f117e010c1ca8bff189e22e401480df11821c943f78beb16ae22c4596819913d21f0c3828631123607c452481b902f62744442840b0456027c63d824d108e0a8c173895300a2170c500889f11da0a1c155823d12b2319458a8cd1035600944ec409f97d62ffc61d88b71166188445a88bf072a313c45c880714ce23a4326818d093a099c62c866f117a33442db885300b1024645c802901be23043928859016222e404f88bf060622cc06f802911821c9408e865118f618846278091006e0fd2048cbff17d60c0c5ab88b3005e2b5c56083f70b3623dc0cc89e90d5a22d43f787c3165a22e404f8613117e037c01488c10e4a04741268c7b0ca233440218395189e22ac524888f037208fc0558c390122102c5198839061e25640c98301035502ae45f88b5060622cc06f802911821c94297884705f9027e18188b301be00a446087250a5e010c45f88b5116e211c17e4043917200a406f88c10e4a22ec42c80b11176010c18188b301be2304014872510b213c423586210efa124c3264043815622e401480df11821c9418188b3117619446688859197a2ffc62788bf116a1fbc5f5802f15ae2d5c4558a4912b606644f487c30d5a11ac34987d50fe228cc3b3809f0606037c46088bb10b200a4392846b0faa1a4c3f888ab116202ac45c8651189e22fc45a82ff024231ec23280b905660aa42cd81cf18ca045c021409f916e30e4309809f059a1cfc41c8c7b12a625641ed83d70356252c1328c588243037c460885900521c9418188b3034211ac3ea89230c9a1882055c303116618844a388b5060622cc01780df0052230439288bb023a0bec63d8ad715820fdc2cd88f70a0614bc45c865119a2216465e8bff189e22fc5f58b57165a06644f486ad02360f6c1eb82ed13fe23e451988231156292401b8033111e0c3c45b8c3b02c207dc4a08953015500fe4478a33060622cc01780df0052230439288bb023a31ec28186210a5e2b0445c865119a2216465e8c4f17d622d456b8b57116e30ec4a0840b02c20a1c4a98959134a072c0c480ff076e068c01f85be823b22cc47486a901ef127447c40df922e00a2066c2b50f35030e0c88185115604444b8821303e208ca048c503060622cc310852f116e219445a84590bb202440ff8051113e1362048c8b708b20c0c45986210a5e03dc4e184d905e612d2014c303005222c44754029917e024401483df11820c8c1064029805222d412683031166030c4d388ab0c8a0572061c8b901860c0c47c40c3916a00a417d83df01220c0c45984991276313c18188b3116a093417d8c7b006e01341ce82690242030c3228630818731ec01b88b5049a0e744f288c110b6063c1eb83db0c260284021859a814323042dd8095096212d204acbeb060622cc45a87ef16ae00bc56b8a4912b606644f487c30b7630e439f8bff0d5a334463d8a330ece0b3441c8959092206ac4a5826518b1010e5ff8beb06062d5c459802f15ae29244ad819913d21ab445a87ef0f8622ac447860d165a0f5c1ed8cd1117a)))) (q (q (ReplayFast.packedGroup 6 0x10744038a33035220ec4f487c3165a1fec1e8832919a222f445a80af0172223c01e800111821f5449188f8807b22ec65f85b70412075c4c68a69007a22f412a8681042213443ef403d97fe23e4048844b110a125c0bb8315149220e42cb8473133a1d1c38a818903e603fc62c83b713ee074a00bc0af000e011c17283e5013602e445783cb118222e438e88071442216442d88bb116e0e5c50c88bd10de086a003c02d17d222d41f28b5707ae0f6c172809b118222e438e80af0172223c08e8ad7115e2c544038a21083a002c519846d035220ec4f487c301c2047404d88c107ca22bc4038a33035222e4510802d17d222d41eb82eb05de0f6c172871d189e02bc05c888f05e22b5c045807d0006005c00e801f109e044c310864d0f161e3c24b849d093e01cc1098767009601a402a866f0d5210b445e8cd1117600f423e85b70b5602b45ab8b15083a20ec4f488c1115e201c5198497149202fc5348bff110a0c54627800b08da1f0c0be88b90e3a127424f86a9197e22ec3c5885b10aa22dc61d801303da09942398c590e8e038c436800713ee26940d380ff03460eda071c653067a1a1c49181e712d902b64b285d5046e175c117845d12460884280407d8116047446083e5115e201c51981a914422c5445a83d705de0f6c172871d015e02e456b80750c6619343c4849d093e19bc35488bd11760e5c056807c81c303840e78633022619343c58789092e127424f8a490ece19bc35480bf117a22ec1cb80ad01bf22ec1cb88bd0b6e0da45348cbf19a2044408988c111721c74627804d036a01f45ff80910896221413a8315107211cc3a3818901fe0edc0d189a513ee31644ee8c391876286439b873301bd02b61e5885b143222da03ec8bb072e230438e896500fa175411788d30dda096a03ac8c10e3a01d44d886930faa248c47c40759182201c071807501162fa45ab800b08da107441d89e90f8628cc51088b50e3a223c45d8cbf09aa028c48a80ef066e01e41e586830162013445e8cd1165a2ffc3fd86ad046a23e424b8a490ece02fc4428315107211cc3a3818901fe0edc0d189a513ee31644ee8c39025230ea03cc8bb072e022c0568a5510b622f450c807911f502b645d88b7123e047c09540a391760e5c0a0807d07960a441a4407d91760e5c34188bd10fa157403cc0570ed901363418965099222f419483d105ed00b617782e507ca026c46088b90e3a02bc03c83e5013622e445780f70136230445788b914420f5c17583db05ca0f9438e8101013622bc45c80af004a042404d88c111721c744578a55117a02bc012879910b6108c4e089ad14420f94403804d07ae0bac1ed82e501720bc405686330c9a125c24f80a30136230445c871d115e108c1f280af05ca0f6c1eb8807144229544d680250f3202b4319864d0f1e1e2c43683d1117a216c4e080b5073a0bc4089811906d201f40a7802d024218cc4578025073a015c36382430d7610ec1a381e90cae1ed4282817f0e5e197430b8985077223341d888350dfe158411c83c08243037c3a6856f0dea1bdc50d88990875028e0e7808b0baa08bc46980a304320b2c03488fa820322dc080808110de086a07bc8bb020101e607b8111118219342028789093a127c0d68085011601e445b88af121a0fe401289c1045e234a07bc621115d020617880af009a028c4038025017222f443e80810b821ee434e856f0d0e0d7c090863303c6193424b806900fa168c19b83c7026e0d6407b83aa824302e44b0890506310406460871d13621a4c3ea89230c9a188206fc8b901be0b8c1f740ad87a222f442d8025009a02e44b0829d026604a41b4898711a2053c05640d19182032405c88af0516201c4d686ab116e0be40b9405381a20d6201ec8b90136288438e85a5007a22f432a863f019229bc08081fb067a22dc45d805305a2264c35588ef03c1017602e88c0823b0334457410991821a743dc88870c12127c1e7408d91562924447808c81f316cc1a483470796080a07bc215031503ce38e88c081bf1124130868c818718fc21880c31061036e46080c90c81036606c83e5117d036645788ea819b00bc03140c990e622e2062c0f915ae166c16a40c390e622e205ec8b30fa623d2059c48313a228cc4e28a48815f018c457402f860600bc4594063915202bc45c88bf0056018c05988c110de030c05e88bb072a0f94459848b091a13bc1ba864f068214141ad40c3851600ac45c80b3118222a405788b309161234277833f06e902f601588b90166230443786e5117d02ce1ef88be815f02bc14588b2815f22a431188bf07ca1932055c4a7146502a620c836a814306a44ad8a331492042204fcac107ee28b4459852f0b362b5c5ab81b9006629240e68482812b338466f880f0129026e1ef88be812b206c1c98419114102466328c6701de1de41d2814b063901ae4ef806a80ff244467082d309aa1fcc061406f8ebe22ca036c0c9135626d2035c31513920532030cc6518ce12a43b78777055a10644108228808705dc44b816e806f2b5c16f40298c660182012c02901be23043928303116622fc45a88b9004a091c01b8043072a247452a8147026a270429788b107a20ca434082ed0f460c0c31889ff00d9010e45c80370c2622d445f8025048e313c01480df11821c9418188b30fde2fac0178ad716ae) (q (ReplayFast.packedGroup 6 0xc45d8395000e22cc24b88ab0a5e00943ce82fb049a1e3c3c4878b030a0e2c19b804900e609c445c804f052602dc00786870cfe021c105896d00dd000e018808911720cdc0018073106615d422e4031916e216c4b388d2802f009c04d802d115e0a2c459878d11d2127435488bb0a5e19743188317006a0e5431080310942005c1c585370b460f2c18f85b2802f00c401383d10136230406488b1005a22bc14588b30f1a001c474849d0d5222ec297865d0c620c5c01a8395004a1e743c7878b002e029411e8038802f0a2c45980310942001c04d88c1005a22bc012878d11d21274354803d092e14bc2478027019222c417d849b066e0bac00b403d91760e5414588b30a5e22bc310800503ea0d8c28281430c7a0c22018c78d115e026c003828b11d222cc24e86a911760e54460863103e214bc31080250f3a123c24b802d004e032445883d10f1e1e243c588b710b608343cb8039007a00140fa83ed006100f645582fb093613440738049066e0bac4b740398d0203b43438092806b001c2978621004a23041ea878d00ae086434788b700ee22e2016c02701361e34194802d0f0e22ba016c8c111760c6c45e886f1171009e18188b3004e22c434b8946804f00d404d8497093e12740168027049a1e3424d88c10992190413584ef07960ca445d88bd072a22ac45b88bb04320294330836309a20bec17782eb05ae084c4c1804f133500d614588b2805b026c4d688ae804f009c06688ae804f1e3404d826b0c8213243c787890f16001c013802d115d00a62cd8ad7158200a45ac8497091e22ac5248a33111e0e1a016c8c1116a0c0c31888e9135a2144459863b129a191c303849d147213bc2b7867304b2087c13e806f0cee13dc188892b086e158c2b0885e804f0a2c01340298b362b041fb8a2d15ae03141248a49090e120a013c00715820fdc5168ad7049e268c2cd878d013609ac45d8641065223045f4878b093622cc5ab8171092e127424f848f08da27a44558a4909de28cc53387c3111e0c2c45e8cd112fe067446b814d075a16dc4578b150c6223ac09a85e503e222c461d829b140201cc0ee82670b4601c46278a3b11fe316406e80590502131a00bc8ab102e00a45004007800e0a2c4594007800e22ac24b828b087a14ba003c00701362302003c0af002e001c013809b005a22ec42b8a53115e00944d6869305c2248c45c874f0ea20a940f5402d804e005c0168a55115d00b645c88bd063600b417582e507ca0e5c04d8027002e001c05788af004a201c42d89ad006a1e640da874f0ea200e405c8111010a067c0e740398b4600e40a783a502820c741d8869d021203e441e403985ca00b445e80af115e009408e83e5100e026c1758035004e001c4d68b1516ae28cc2008a6f03521dc44f48629189e2cb43a887530c2616dc18d8cd107ae0f6c4478ad7122a0cdc4128bff01a617dc34e810914921d9c2b78cbf0b2e02fc37a89f504ea07644ce81f713be20e42398747031203fc1db81a3134a27dc62c8195025e30e40408714805b22c400b809b0192009c09a88ae804f026c17788b7002e0bc401380c90c8213241358329079622ec022803907ca0bac01640399172005c064826b11760e5c26483cb0c820ca405782f90172031c0338a19117900b61cb80af0172001c04c8113005a18cc37c8992805b0ca431f864d09f6185c3c5878f093a043429e87b5085a016c1d88a44804f22e414588af019e22dc05782f107b60be445888af05160bac01a802d010e28844038b150172001c04c88bb072e009c45d808b015e0be4175803507ae288408e8807146606a4042802507b602e400b8ad701ae0354051825b00f208f40408c4f00e9009e47c88bb0116021424b849d093e042c109866f117a15a42d1854f04b616cc16386ed027e088c3198026806b288405780b9002e001c04c81130c42193424b849d093e00d403982130d5207c421688bb0c2e0e5c3da853d076216d2016c0af017222dc17c828b115e201c0e78117022a288404288b1002e001c1eb802d11760e5c04e80391442009434185af025a1f5c3ec80f112460cdc32685d3014500e645e85690776285403d8159030216aa016c02510b21b9c34989b104d601343ea875310da21ac3a889230d3a19344f9856e802f005c04d88c0802f1c7445c40078caa026c46088b90e3a012c1eb82eb05de0f6c17283e50136230445c871d189e02bc05c82f1005a22d4003805111be010402380170d062594264832907a222bc58a8807007a01a401c88bd075a201c1cb88250d0201c41f884d104b6020c50080e5116e0ccc0f8808b0f32108c1c1851b11a500e645d86930faa248c01c839f0dfa073c042804c80d300b45f483e516ae047456b809b118222e438e80170162290c2368b15083a22bc4038a33035220ec4f487c309920f444b28329165a1a0c66888bd015e001c02388df116a0f5c1ed82e5189e02e44478bff11f21ee422586ad0f12125c24e849f14921d9c35480bf0b2e22ec65f8885040a0e5c2db809102fa20e42398747031203fc1db81a3134a27dc62c89dd187230ec50c82c50c42037a025c8b10ae6284406d80b1117a0ca41e5852f11760e5c06880ae807323044b287d512461c7443b8039017a1f2c0f8842d12e20134109403d97d22d5c08e8ad711821c740588a4308da) (ReplayFast.packedGroup 6 0x68a00ac8b9008a0c0c459849900c60be401280cd117e020c49d89bb1156313c63d888f14922b5c56083f70b3623dc1278945020205545ab89e9014e14bc0588bff0166035405480151036016c2ee82dd14660144254858b0b0e33444bf80e713ea010c089832d008e2c542f340478f7e1edc01283031166112c5ff81f713be036c4ac84910e8e009c0d188e3129631644ee8c3b00960172022c3031166126403182f9004a033445f8083127626ec4558c4f1172223c5248ad715820fdc2cd88f7049e2514080815516ae27a405380b117fe011c03c80b301aa02a400a8a33095201a44bf8b2d13ea010c1878044808f22e403183031166126401280cd117e22ac02388bd05f2020c49d89bb189e31ec4478a4915ae2b042cd81010c4214bc05888bb197e0c6c153810b12a603ec4ac883900d62c54007406b819a0c0c5ab8ad715820fdc2cd88f7128a22cc080815513d2237461d8087105e209c03540839172018c18188b3093203344558151189e223c5248ad715820fdc2cd88f7049e2514080815516ae27a405380b117fe020c05980a9146612a44bf89f50086011458a85e6810722e403183031166009406688bf1156054402388bd189e31ec4478a4915ae2b040808621016222ec65f831b054e042c4a980fb12b220e40418509010e20bc413806a810703341818b5715ae2b041fb859b11ee2514459810102aa27a42978c3b11ba2c540074045804a313c63d844b17fe07dc4ef80db12b212440318025189e0be463d8303116614bc058844b005a02cc06a80a9002a206c02d85dd05ba0144254858b0b0e3344073811302320cb43a380270346238c4a58c5913ba04bc61d87150a12012c33684d90d961b143b483b9008a1fb2034c503005a0c0c45986210a5e020c0348335111a07e413f880480d7009418188b3009614245ab80cd15ae2b041fb859b11ee2514080815513d214bc0318bff0176034c05680b500ba219c596809f067217444fa806b077202ac187408786062d5c0668ad715820fdc2cd88f7128a22cc080815513d214bc012844b17fe04542f1830311662d5c0668ad715820fdc2cd88f7128a04040aa89e90a5e02c40128bff010e0c0c459852f016200940c280df0d6620f2043c4d9010e2cb404f89f500d60c3c519848b01c2198c36386050306009208acbe90d5a0c54442803309e6021a085cc4f019a0c0c56b8ac107ee166c47b824f128a05545ab89e9014e1cfc13a8c3b0066178c0c74047860622cc05880251056011c085884503f2103401d410b8376230207dccbf117622f466885b701f5042618188b30a5e033a07fcc3b189e05e2015c0bf115d005e01580ff0606042456b801701fe0c0c0848ad716ae22fc45e831b0b6e00ac6688c3b116e04045608397021612bc255894711622cb41ed87fb115e015c4c68cbf10fa1bb430088b903ae1c5c627873f12a61d1c01381a3134a256441c89cb043209344cd8299052a0f5c0ed4017802e0314457401794661d9c00b410b95ae14bc5198767019e22ba084c0cd115d040624182c113a103fe1818b570492166a07cc95301f103ee3a380fa81f31d1c07c40fb83a6009a07cc253004d018601280bd00c1027e18180cd013d028618180cd014102261ef88be804f0224013818881ef294401240f191720c1446040ed858602ba072c70f015d025604a80248087010c11f40e386061c42070c811004902a6054802481bf0ab401240dd8606280a06dc1ed1171035e012821d118103561b5802481a70c0c32e403f807e114a068c3030c61033e18189fe819320a401240c7860610f2062c3031321030e181864c817f0c0c47c40bd8806009205dc3030c6102de164818c80d701ac0fb40b3946e0092058c79d0049005600a8024815b0c0c47540a388ee009204ec063081e230204dc8bb072e0b0c0e7409380061962048cac10189022604480fe80172c5445780cd15ae002a047cb15115e033456b841c804b00940314089804e0eda043c0c31181020e06488c081030b3c460407d836e230203dc175118101e60e088c080ef0cfc4604075896a2302037c3bf118101a628788c080cf1d04460405b940a230202cc4d71181015e3c188c0809f03ec460404b845a230201dc03b1181012629488c0808f023c460401b80362302022c5b91181010639088c0807f1f5c460403d90a2230201cc723118100d642a88c0806321b4460402f8faa2302016c859118100a63ec88c0804f0f7c45f40178a5e10f2007c23b15ae2d5c45980c50492292432280b28007009c04d88c1002e22e43c688af0136001c14588e91166127435488bb0b6e0c6c58a802f005223ac560848f092e208c1fb8a2d017605c42cd83c315ae299c0ce800317d2235c0a683e916ae11b43e187890f1e009c3188317001e077459688b1197e28cc45a879d0c4200fc1538cd1005a22ac4478a49005e2b5c5f48715087201cc41281d6805b0524627828708e61d1c62c89f7134a069c07f81a3076d005e45e886f1171003e14588af116614bc32e88e9116a23041ea879d0c4222dc42d8797051a205445c80b5016e0a0c3954003804e026c4608003117a21bc45c4003805a009c04d88c1019222c43c6878f0f121e2c00388af0516009447488b3092e1274354879d0c4214bc31888bb0cba0c5c1ca8035007a005c04581e906ca))) (q (q (ReplayFast.packedGroup 6 0x33456b8013049e00543948613189e1cfc5ab85e3031e06644f488dd10722564180850914aa334405a80c9148e00c44b2801901a60254051881b0e8e009c0d189a5197a1f8400d83570ba2020200cc303116614ba00bc30311661914068401586062d5c236809d17d1004e0668ad7020a06c45198a4901b9003e18188b30c8e0342006c30316ae033456b80968013256418080fa800f0c5406d400191720c0c45980010a72033c00788bf000e29244fc800f011222fc00488bd060600040af8165143e033456b80a1197e00645ab802508962ffc62780ad020618a44f48729001a00942258bff06062d5c0448001014229244fc80ad0c521ca40668ad7020627a445984f7117e057c0b28a1f1176018c007802b0b36002400c80330ece28cc2558b15002e25cc460400d93ea00744a980fb12b2003418188b30176191c031802b0c42057c07e887d0a72034c012841b0956007c28f8839006a1c5c3858815032d00360078089117e002445e800102be059450f88bb0026313c2db8cbf01420064668800d0a12005200fc3031166188c4da8c3b009e148c1178785118100760bb81870c260f4a000c063001e022445f8025000222ec03c82f901c602840168cbd003200246688303116614bc310881b0a0602b405d8941017e034c06780c10c8e073c00e88ab0226044408c8a3513ce162c6278015009e02d402585d106ae017419c814480030c0c4598089004a0004016807912ca1f8c2978621005602ec00e8a35032e158c2b0806700ae13b40f7884510bd007644685ed1181006e01286f3104e1faa00cc00718f500060448009117a16dc66883031166009465f80010a1203cc01c8041003631ec30280a109e2313c00a80ac800322fc00488bd0636003c1cb85690112004c18188b3004a018c00c80c501ba188c3d884ab11561bb417c80010d36134400f81510b4a0a8c3d6864b076200a43df87b70112009418188b30de60074297402990be10b40868213083e026445881f10092159c118401f804a0c0c4598089001e22fc00488bd0026006406287b10cfe1a6c2b786f10de6188c00f8303116614ba00fc0d30c2e191c02e80d71041007618188b3004a034c02e80d71041004e18d8397060622cc012806309320be405c82ed115616942158013018d006645f800f000e003618188b3001a1914068401382761082006c8bf12260f6c1eb806305f231ec0668a330352002445e831b001e0e5c2b48cbf0b6e33444558c4f001a0c1c34a85b300260f1c0d288b1002a0b2c0e7818113e20c3402984d0802716cc09f80ed14320d140098993041e05fc074400d85f222fc18d839712760a8c14f87ad0c960e9c1588a19013600340284009917e0c0c4598089001e009403188b909ba00fc34c82bd148e028445588bb197e0e5c0038c7b05f20f5c1ed8913017200a407180470012021416c823d108a1a7c194837d0032007418188b3003222ac003803f09ba0af445d83970052038c042806301720be42b48a190136007c310864d03f200ec0a885a500aa014200ecccf008605442d28045003a050405280f50b660acc1c081ce808b018c45f80250d3222ac05c8c4f05f231ec00788bb072e24ec14f87ad0c96011466780250d3222ac007808500c622fc45d8397197e1a1404484dd1056032c02a84d513da005428a8690808b182c09f81d10b66073c09c83808087313c01286990d0a022426e884300f61eec00a400980c6003c04488bf1172001c0128699115602e4627891307b60f5c17c8c7b060622cc26e82bd11760e5c65f803f0142291c00480e3008e0b6411e8043004a1a64455800f00c602e417c88bf11760e5c342831b008a0d3c34a864b10c20c1c0b5860a808b003c45d831b072e16cc282830311660224012806301360d14310808b0566011428c88c080870ca46678059199e022445f806305f2011c01286991156003c04280b9189e31ec45d8397197e028434284dd1056143407882630b4a0a8c14f87ad0c9604e41c081cf05660744052860b0086032c26a801480b3337c2d980150282010a028c1d10c1500a645d868509ba20ac18188b300ee00a402c8511063605a2023c02500c626ec00d85a5081901162d2856e8087033441580250d0a097c34c84dd060622cc031863f0a2a055c2348039003201ec2f781510be217cc1894015804a112c5ff830316ae29244fc86290e52033456b819913d22cb403188ab111e30ec0078a330ece0adc0d788dd01fe254c3a38027034626944ac883901b6277c58a810e801f02fc0448109117e018c00188b900c622fc18188b309320be4041893b008a1efc00a8043060622cc0668ac10b3614bc58a800e8087010c45d830311661884066852f18ca319c03082ab05521dcc3bc863b085e235407b4043802a32fc45d88b9008a1efc3db83031166126403182f9004a033445f8083127626ec6278c7b15ae2b041fb859b11ee093c4a2810102aa2d5c4f480a70c4214bc5ff89f50086254c0238051146612b4032830311661234245863480cb22f407d831b12b220e446e8c3b00960ae415a81230b16161c02e405180c60334455888f14920c0c2cd8ac116ae2b5c58a85e6808f32fc45d87bf0f6e00942258bff03ee277c06d895901f6011c012844b13ba295461d404798b2252c03280eb01a61a0c01380350336) (ReplayFast.packedGroup 5 0x30ec45b8c4f06ca166c2db8ad719a21a041e8804500361e5465f887d00ba01444a98ac112b22fa44d282070872014c0088874800b003405788af117e0eb4455830b017201cc01b80af0006003401385b7117e0eb40048a33011a29244fc8945162a20ec457830316ae27a40668ad711560c2c4478073038e22e40198c4f01de0014001800d015e22ac45f81c700660c2c05c8073007a29541e8800b00e1001661d802b004600144128363042e012c11e8345197e03dc0728ac1012206145f4859b015a058420581d90bce2cb44a988390872235c4ac8016806f22dc02a803d00760f440388a0103e20342017c00d00aa00f401d8a728057003405788ab01720cdc005ca0103e20342004c8bf001207c4375852e8013002445d88bf1172046c4574009815e003445780cd115602e44b88b15001600541818b57011e29244ad883b13d2002401788bf117200ac52a402f815e00340178073117a015445f83ad063601c41e8801a8013000c057800d004e0c0c5ab80cd0c4600944558073149222dc61d88bf038e22e462780c30066046c245848d008e22f441285a3063614bc19b81d7029e21f405e894307a202441538b2d00361e54383873f006e0144004899d17d2102c02e4063800602bc12b8935020d009e63d8002801b22c405688ae800f313c006800701f1000e00188ae802f02dc00886cd08ea116c00b8026800702bc45f8003017d017661d88b71072099c4528207031a03945f4405b80261372027c013009d00560098014809b004c0264059802609aa02ac01300f9014e009812680a3004c0a188c08097004c3284049802619ea023c0130c690116009806e8087004c43140418026016a01fc01312c900f600981348077004c106403980261a0a01ac013136100ce00989ba8063004c01e402f8026178a016c013006900ae00985088053004c017401f80261a4a00ec0130059006e00984c88033281c454401783aa068a009c3df117d003645c8c4f0039000645f83df004a112c5ff80cd15ae000445b8013049e005439485e3060622fc61c8b5700c622e46278613012614240c7873f18f629540cc89e900520c0c45988bf000222dc45c850914aa22f42f1818f165a259419480250032018c00b88ab111e2924009801f001a28cc31184590f56046c37580750836028c49c815b117607a44338367102a006a00fc30316ae033456b8001116e004c2f188b9031e06644f488bf0a1229540128063012631ec61c844b17fe093c00a87290c26313c39f88dd10722564180801f01f500a604f88dd003e20e4004401f804a22fc0318001116e0c0c45988b9012631ec61c844b17fe)) (q (ReplayFast.packedGroup 4 0xfa002c8b9115e22fc001831b117a0ca4455805b0092018c45b4003800a22bc45f8007015e000c00288bb115e22fc45581c70066007c01a80290016000c057800d001222bc45588bf038e00cc00288bb003a02e445c83d705f20f6c0398085009a073c020400b81aa02fc446801300ad001e45b805511760094336801d007201641e880af001a22ec00e8025115602e403980d10a0607c41b8897105e900160068003015e22bc45f8009115602e40398005117a333c00582f9038e0f6c019829f05460f5c021823d000e0e5c042805f03a204fc0e782910b65001e00180af004e003445788ab117e002c0e38033008632fc01c8031005a02e445c8011001228cc0468a4913f2251458a883b06062d5c4f480cd15ae0fa400a80250616223c0398ac1012214bc00786210b3602b403f85e70e0e034c23d8b2d033a001c0e48b4314c20762008c01305b1002e45788b7009e00ea002c00d015e000c01385b7117e22bc066852f001228cc0468a4913f2251458a883b06062d5c4f48ad700320fa400a88ab111e034c00280210b36266412488b9189e1c1c01788b71876071c06c8033165a165c4ce819d00da03fc005804b047a32fc43e805d01ca254c560895917d2003c31081c90872018400b400b801a009c4cc830316ae03342cb899d0066) (ReplayFast.packedGroup 0 0x22bc00088af060622cc001852f019d000e4578003000a22ec00e83291172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400000080000004a0000000000008000000084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400000080000004a0000000000008000000084000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400000080000004a0000000000008000000084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 123, 173, 175, 178, 207, 234, 250] 0x4000400000080000004a0000000000008000000084000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
