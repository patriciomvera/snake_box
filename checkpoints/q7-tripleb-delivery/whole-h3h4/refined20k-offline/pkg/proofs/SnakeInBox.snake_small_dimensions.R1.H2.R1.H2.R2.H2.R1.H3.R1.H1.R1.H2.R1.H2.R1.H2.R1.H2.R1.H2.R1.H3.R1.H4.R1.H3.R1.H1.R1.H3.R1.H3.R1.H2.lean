import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf85e925a)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdbdb024a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x110e1a268)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121892)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x129822)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be36c678cb)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x138840)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce31c53867)) (.fork (leaf 0x18624c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfedf63ea)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x115623444)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3345686d)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf05d9256)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xb4d62234)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x124e42274)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11e80c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfbdf025c)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x144858))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdedb624c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c456831) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11361f26a)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x108e0a264)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12a8a4)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1398c2)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11e23445883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1025fd260)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1288a0)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de33c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd7da8248)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x154878))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10de14426)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x110a1f)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf45e1258)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xb8d6a236)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x128649276)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c53867)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbfd782ee)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023c470881)) (.fork (leaf 0x1ca2b452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdcdb2362)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4568a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x111e1c268)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c54869)) (.fork (leaf 0x15e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x106605262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xea5cd252)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11ee36270)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19224444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc758723e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1005f93f0)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11762726c)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de39c678af)) (.fork (leaf 0x16228448889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd5da4346)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xba15426845)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10ce12422)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1c22844f821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf25dd256)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xb6d66234)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x126645274)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 33 6 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x12622c41803) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12f82e)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe05b924c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114621440)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd259d338)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x109e0c416)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148860))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xee5d53a8)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xb2d5e2ba)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x122e3e272)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x19626c45883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcad8e240)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1035ff260)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc638a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1da394668c5)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a626c49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15587a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1348b8)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d82a)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xbbd702de)) (leaf 0x1f62f45d8ab)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12a64d276)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 62, 94] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c638a7)) (.fork (leaf 0xee19c2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11d88a)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b124a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xea1cc32863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1568fc))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11161b268)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f23a473869)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xcdd94242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe95cb252)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x11de34270)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13224444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xff5f73ec)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1368bc)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10c611266)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c48821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf15db256)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x18a19422843) (leaf 0xb5d64234)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x125643484)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 50, 98] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c63867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfc5f13e0)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622b448831) (leaf 0x2b3))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x113e2043e)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c244)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x151872))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xed5d3254)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x121e3c272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15623c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc9d8c240)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619431823) (leaf 0x102dfe260)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1a625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd8daa248)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10e615428)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023f47d8bd)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xb9d6c236)) (leaf 0x1f22e45b839)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x12964b276)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de39c718a7)) (.fork (leaf 0x1021f42e83d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfb5ef25c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdd5b3364)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b454831) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13583a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239454869)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x107607262)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xeb5cf252)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ea3cc728e3)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11fe38270)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19226444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1308b0)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe45c124e)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x117e2826c)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xea1942a845)) (.fork (leaf 0x1de2bc5388f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613424)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1101a1) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12c8a8)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb7d68236)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13b846)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c53867)) (.fork (leaf 0x18622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfe5f525e)) (leaf 0x1ea35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe0dba24c)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x114e22442)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0x123816)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2f45688d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10a60d418)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12b826)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x11a804)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13a844)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xcbd9031e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c678c7)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x11be3026e)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16a2644a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12589a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x110619268)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf75e725a)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13c8c8)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d80a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf8dea25a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb035e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1ac32863)) (.fork (leaf 0x1622bc56891) (leaf 0x15687c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x110e1a432)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcd593242)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd219431825) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4d897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1298a2)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1388c0)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7506a)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xff5f725e)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d459893) (leaf 0x63e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13683c)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x133836)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1c22844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf0dda256)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb5563234)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x125643274)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(finish h)⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1021fc3783f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfbdf03de)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdf5b724c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c456891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x113e2026a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2c45688d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10960b264)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xecdd2254)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xb155b2b4)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12163b272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13623445883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x120890)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1025fd3f8)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13625449883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd85a9248)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10e615266)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1662ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf4de2258)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb956b236)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x104a07) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc05792f0)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023c460881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfadee25c)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdd5b324a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15787e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x111e1c436)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2b45588d) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x106e06262)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeadce252)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d239c728e3)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11f637270)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15226444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x130830)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe3dc037e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1a228448889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10d613266)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12c828)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11b806)) (leaf 0x1822e45b839)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x126e46274)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de39c638a7)) (.fork (leaf 0x14622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5d03a)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12f8ae)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe05b9370)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd2d9e33a)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2f4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10a60d264)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1822844f899) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xeedd63aa)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x12363f272)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcb58f240)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3946a8c5)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x11b62f26e)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12581a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10fe18268)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12d8aa)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x18e15c23843) (leaf 0xbc5712e0)) (leaf 0x1f62f45d83b)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x13c848)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 99] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c63867)) (.fork (leaf 0x1021e434839) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbf57723a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12e82c)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63cc71873)) (.fork (leaf 0x10f195) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdc5b1360)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc56831) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11161b434)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xce595242)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x105e04406)) (leaf 0x1b235c69857)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4b88f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe9dcc252)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x11e635270)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 4 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15224444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xffdf83ee)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe35bf24e)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x116e2626c)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224446889) (leaf 0x142854))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x20230440841)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ce12266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f821) (leaf 0x149862))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf1ddc256)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x125e44274)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce38c53867)) (.fork (leaf 0x20220438861) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfcdf225c)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdfdb824c)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1e22c456831) (leaf 0x2b5))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2c45688d) (leaf 0x1518f2))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xeddd4254)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x12263d272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728a9)) (.fork (leaf 0x15626c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xca58d240)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x102dfe3fa)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ba354668c5)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x11a62d26e)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x134838)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf5de4258)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xba56d236)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x129e4c276)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de39c71867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc157b2f4)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x85)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12689c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c456891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1358ba)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622b45288d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1328b4)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a824)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ee3cc738e3)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x139842)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1922a444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc8589310)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x101dfc260)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x128820)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11862926c)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124898)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xba16c2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10de14266)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15629c51883) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf3de0258)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xb8569236)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13b8c6)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 94] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c63867)) (.fork (leaf 0x14624c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xfedf625e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12781e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11562326a)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x123896)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10ae0e264)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4561234)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x13a8c4)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23a473869)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1a233c668cb)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x11c63126e)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2644a893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdb5af24a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622bc568a9) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x110619430)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf7de825a)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x12be50278)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31c28489208e771a5c32b86b48e5b10c433686710db50dce490836706da02d41b9842e8e47246406a83af022518b610c862c8e3f10dc2d384fb09e91c5e0d5804d01351b3628c842c8d27246c0d5813b033d1a4648c85170ae1068e09781a28d1f0b14160842e8d1b14d43044117822e2462345c8e31152217c47c4689801223a443388c711f51a1e36b89bd0db51a16492889b1392225a341c0590356026a340c7e10fc610b2336c6e70dc210c2328c8cd1249193e48e84430dce1ae2326c32507a919163ad86448c930c04175864784f609f421546458ebe10c2316c2110855182628b87e309e915ee48c857b134e15d22fac401079517ae37a86f9085909de13c82770855174619887df1241170e1338263085509b610984e684d709b4135842a8b17364c6d1447788ee2f6a2bbc47717b115b623b8bd68ad711dc5ea455b88ee2f4a232c46515ed15462328af48a9f1194579454988ca2bc229dc46515dd11a62348ae88a6311a4573452f88d22b92296c46915c514ae2348ae088d711ac566452988d62b2a293c46b159114962358ac68a4711ac5624521894629da28fc4a314e9142e2518a728a03128c53844f388e6295223cc479148913c623c8a42893b127451b44a7893a28d2236ca27094e11b450c44ef894e2852017c90d005d07c60f8866d1241139e17d82ea89c312e4477861a899700b404b44af84e610aa256c5110af112ae27084e3126112a64908663106a1fc2252c663106a1a5224fcbed0cfe2fba23bcbcf00022f42089c113123111d6027804888e3247411a803d047911ae5608437158511a656e851d15bd119e57c8afb01df03bc48b853b12311196575845b15d9002e0058a9f1559002e2548469094629e42508a6b093e296c23c8a4b08ee119c235847108ea11940058da11b3e276a005c00b13d1119623289f688eb11d4500447188e2283a235c46b143d119e2338a2e88ef11dc51e4469894612842398479093a2a2c5468a7d14ee299c5348a5f14ae291451b84a508da11a450b8a191426281c0f08a04894b289c2528a2289532a3c54e44a7894e280c2198a04894f11a450344a589922452251ca6d087229ba250c473093e2962239c4a1094611cc2368469145228ac5118a171432284c50381d91409128e24e8a38894311e4523449f893e127423b8a3a893f11e4524449d9462000c5194479947e10d4520447788ce11cc516446788d6119c50e446b88e211ac506447188ea11c44ff447588ea11dc6cf8d9d13b111de00589e688eb11944fa447388ce11b450d446788d6119c505446b88e211ac4fe447188e211cc6ce8d9b13ad11ce00589e488e311944f9446d88ce11a4504446788d6119c4fd446b88d611b46cd8d9913a911b600589e288d711944f8446988ce27e4234846b1b2e36544e8446b8016277a234c46513d9119e23384691b32365c4e9446980162782233c9ef08cb24444f5400b921a2772004c009131e002a231c009131a002a230c0091316002a22fc0091312002a22ec0091302002a003c00912ce002a002c0051282001a22dc005127e001a21cc005127a001a001c0051276001a000c0011272000a21bc001126e000a21ac001126a000a219c0011266000a218c913121e24b2217c911121a24aa216c90f122624a2215c90d1222249a214c00b12160022213c00b120a0022212c00b12020022211c00b11fe0022210c00b11fa002220fc8f700151076479800a8837236c00544198f9e002a20bc7c90015104e3e3800a88231a44003440d8d1a001a204c68b000d101e344800687ff1a1c00343f98d06001a1f3c65100050f8632780028773193400143b78c92002a1d8c531000d0e4e2978006870b14b400343818a56001a1b0c529000d0d4e293800686a31494003434d8a46001a1a5c521000d0d1628f8006868713cc00142f789e2000a172c4ef00050b662578006859f12b400342cb8956001a164c4a7000d0ace252800684a31284003424f893e001a126c49d000d092e23c8002849311dc001424188ea000a11cc46d000d08b62358006845311a4003422188ce001a103c465000d0816231800684071184003420188be001a0ffc45d000d07f622d800683f710e400141e9886e000a0f2c43500050786219800283b310c400141d5800e10bc00241d3800e10b400241d1800e10ac00241cd800e10a400241cb800e109c00241c9800e109400241c38006108c00041bb8006108400041b98006107c00041af8006107400041678006106c000415580061064000410f8012105c005410b881a0022084c3b900110416103800481c7081400240e18406001206fc201000903760ff800481b7075400040d983a6000206bc1cd001103360e580088177072400440b981c6001205bc0e1000902d606f800481270374002409181b60012044c0d9000901c606b800480df02dc000406d816a0002035c071000901a6037800480cf01b4002406580d60012031c0690009011e033800480870194002404180c6001201fc043000900f60208004807700fc0024037807a001201ac03b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1116490885907ca1fb2016c02d123a111448b449d8a4e142c55c8a8f153e2a8c549849d00ff29ec03f8a7c8a172a7c28549af923618444d7861493f70874111842a93f3249446785af12d927de595858716591d0e3a1892093eb1eec34c86da93e70cbc215443b88661a6c22a843a895b24642bf84ac93e324642bd897b0b0610c23b9c76b0ee624c24f7c395124527664ec8a248a17142c55348019002359a4f6c8011ac915062a08a50932f265c53049eb8ae6246235bc6b7123925460408139132505960b0895102c9094e62082531885264e21a8267132517965bb85e516f11d866488761192527a65da84c31765279e5c28b7712ca2de2374cc410dd2310a4f2c49b00c2173a4a7c2e9129e0bca4f1c63b0c1d278625c860e93bf188430844cb860201f4265445988b224524eec9230676276e1d7838c93171cf413482ee92df19b44c584308237046c48c48a991522294498466b84b60bba320c2ef12de0ba21c6c39512e20e321b3c92103da0fc41b3451f8eba1d6449844f388821ad2261c641122905360a7814d08550c7e18f89150947126426644a18cd62492239c9190a3615c2235c0c702bd11a6219843a818f031c48b44658e021bf4216408785860afc497400b93b62774232846908f22b6c235851f09e6002c23984a109462af455f8a8f098629ec55780871499130e52a8a6913be29f45588a5f098624524efca7714ca29d45448a99153e2aa2279c4f3150a2a3c54b451f951e147c54c8aab00162afa4eec4671609276e5838b168a53119c58144798a52276c2858aab08f2147c54d49db9576142c54f8aa68a1711e45478a96893b11b4540447988da13cc543446d8a16276c4ee8479093a276423649dd8a82294a4edc99714c5276648a8a2108b2288a4ebcbc1000e2f0a4eacbfb000a2ff24e9cc0913a6302410b8c0a93a7247434e8c0a93a3245466587c51999270648b89c1124234dc42e8d38938334dc1d18d38900320046b183e51ac120064908800937f360c2318d848a43362c0048d8c8a3f13cc5448521132e128453344f38a3e26fc2a084f2937f265c5324541949a016c5274467922e2be4233891b0a822bea4ddc51b0c6a175a4d5cb77031e2de24d2c9250ef21cf4449499794ba126c52f499380a201224c7c925113622743888778931b10c421c842e9317198435e49898f521e9c49846ef8bc2177c33646eb8dd61bba4c3cd1b06f23472377c6ef0861260e4908411080e1fba4c0c915091a133c16585d48aeb24642ba897b047210c24bec9210fe226ec3f9497b923215c41a5857492eb096412b842e92db249444989c5113512be13784ae915f0f9449043cf879e24922b1c563122d03be077854112350f9645783e512490db609881330855041648e823d08e224841b68367020a02d42174967873a0e94497496187d205ec0b0495f826601224aec177026202fc0b2495380ea01e4215494386820cfc215424f922a134412784cc92830f7419583d48fdb1fb4490493f82f210ba49ec1ab036e18420b1cd1b107234720afc15f128a058a1d1c3a3124515c62b889189277248c1ca8975071d1eb63d687b912611f7e20087de8ba317441c749398ba2237a49bc5930b1e24c239ec7130e7924d62d685ab12671a7c216492d923618dc2d786148cb7196432d892112570fc4145492992a60462420c5f1126120ee33988651076210449846558caa2472493c7751125247e5988b4482fb2ddc0be8b78922714d434849118f761e5a486c48d0ba923de28c88f69217265426b4909923614dc30c49078cfa21a43a44871864a21c2482c923066e0ebc46f49038c7e124c2db879e920323cc490419b8336246a47fc37b125d23f646785130b9e175c24983b111ef233c3408857904e26f441547c9922e1f2442b85d691eb13f427a48f392460e344c1839091bf0e3449142b3849a0acc26948dd9a96117c6a648db91d623ea465c9610335232619583d2918f32441638c92918b346c68e8847109210c2461c25f079d230644b89b5113922fe176897b05d11dc63b889228937126c48a48b998ca31e245accd908ba336a445cd6d111522ce13882e8911f0cac1e647cf8f9e35da445c7cf1ae9220e4198831126121ee29a85170e3d210e421893090eb231c45f893090e30f741e9466b87a6257c1e5419d923606744ae819883e707cc335486f8bbe1762436c8eb118e18f447d466b8cd624821a9c9170ac60d4c2b04865904a273c4144857870a0d842af47c98f92245a429c503086121461f1884d826a0f3a425c3e3079d20264048922902f0a3c4b682908cab10c433686970caa1ae2404c919076a045a1bbcd1b06ee3472400cd6107e6358a3efc13507a91ace48e86b5137e1aca3e7cd7108c235ca3e6c51b10451f2e31f879e8f930d141a5855e8f8f16ec2dc842c8f431a04449479f919e146c2e747758e1e1dd23ccc613136a18623bec91d0dca214c35b47798b6e16cc216477792fa0baa125c24b08591dd6386842c823b047448c477190b22184490832b071d1dbe165836108611db62b889ab0ae51d9e37186e512611d3e33086b28e771cec48e474d923a0b3c336843108121aca3a5c8c1119224c23a4c6d5137e1b4a3a2c25b05e11d0e33388ab0fd91d060ce891a8333066448d473f90b2248239ec711085914262d78924818f) (ReplayFast.packedGroup 6 0xf8c2d883ce94a324941f18141079d21464288924949f249420083cb149b052c0a4842a9497078c0eb461d8c5e187430a47d180b20a2a1f9c061009a1f421f2c3e507e62482524c7d30ba20e844904a47805229160788024948712c44fe4a41844a089c2154a3f805a0c3c04b8058947b1f6c3ee842c94771d9c2f3866c8f4b1f6c334c67710e50c3e18787a5123907c60f886691239283664f88c69417246c29b86210c2d1a2e48d85450982142a231c7a308c618a43454a09813e251c04c49e9814a015404d456b99da33042b549df992e32aa4eccc6d190d275e6368c8093ab311c62e49d3893e30c24e0cc1d186126fe60e8c36932f275c4e9498d96fa2e4a47bcb7d173123c65a98b6691bb2d4c5b645238a462d12400cb0d1649119e2338b1e8fb32c3458f455b8ab62834637455b8a5e282c62f452f8a0227a46244501893e2754619449f893e1404297855b17c9127e24f8c1e8a031f642808a0917551f663e289d917291f1629d89c116fd14ee29589bf16d114ae295899716a914ae29188dd168d148e277853b166513be233852b164111d621a801304d611d2233c52308ce2c3a12cc0ed123603cc4ef8916809310d403a804f028a012212bc2590dda1bc412b898c89db06e40b388f6881723c427640b3881602ca236c46d154613bc3ec8ab68a4711b429187c51549194e3298800941f283c4004a399a3234a251bcd171a5128d668c8d269467345c6934a3199ea3422517ccf51a0d28b665b85769457323c6524a29991a3292513cc8f194528966468ca29447319463d4a21987a314a50fcc3f18a5287661e8c54943730fc62a4a198a9e30a223bcb9f08ed285e5d08476942b2dd45c44a1396e62e222a8cb75171514c65a68b5e8017002c59e446d8a6211b4541453194fe2a52290cd7b0a4114a66bc852089e335e46bf447988f22c9a005c47900162ca224ec4f1162111e650985290aa214c424e847915b1284e2788b14942313c458945219afa14823e7cd6f0f9d20066ae880093db35644f646539a6a194a507cd330ca518ce698863293a334bc3194577999215da2b6ccc70ad922d666288b513a2334a45ac8b519c1283662d8a0b988a27a661789d5893e306a2a7cbeb0a9d15265f485488a832f9c2a049d397c614ba24fc55b13a627545f0849f17e127564ea8bfe93a7274c6064477976211da296cbaf0a5914965d6852493af2ea4280455b9412156c4eb8ba713d22eda4ebc9d7178928265c889d996f627065b289bf96a2265e5a188dd965e14ee58e852b88ce2c2a291cab509dd119e3ec84670a7614ac5698ab30a45119e2338afc8fb32a843e2ca7f1521129e50984a68b17284425345218b1614844df8d888a4314846c8458b8b161f144df8d868f8b14846c746538ca635244e08d3e8ca723746a946338c66351c4e08d3c8c6723746a845778aee274466b4577916a33922b6c56d13a233522b6c8b519c515ae2b589d119a115ae45a8cde8a9f153c2b5849f17f115ae4ea8c068a9f274c60a45498a92153c24f8bf68a9f2754602454993a6304a2a0c5410a92127c5fa454993aa300a2a0c9d3182114be2978541093e2fca2a0c9d5180114be4e98c0e88ef11dc29789e9177d14be4eb8bcc8a5b15dc29689e9177914b64eb8bca8a4b15b429289e9177514964eb8bc88a0315ac28089e9177114064eb8bc689e313c42a7849d15ae14ba278c467160113be27785490a5a149456a44ef88ce2bfa253c501132e150427884a709de2762198c3310fb224822b9cd4110d6350a268c7c512290ede48a89190c6613441db8572817b10dc07480cf017911fe00086a30cf2194a23dc43508fe11ea503c435009a01224afc91b0c7627824aac91b11de2782464c92507ba232247ac43711e9244e21a806100911f4621a895e8ed711743b587d091b710d40278261009121b621b80e701a202f2004c00911b51a3648989188c13002443641a3923606ac0d144a5800a1292207c4370c110e3621b868c856f0e344914043808601a415b419f9236066c4aa819e85ff0bfc23183a5081d0ace159891490f71f8c43d47998f32246a039c43900e50f461e8892487970f2c49243d387a62492325c0070c9515e62bc89188ad315a448b48738002194a22fc45f10e51fbe3f7892091c311844704695800a1a523dcc463081d185630a891a8c23184448d46898f721a220ebc00103ad11be001846e940b11743e846bd8d7a247235dc6bb1239280e21b80bc86431174190453388b614ca500c435009108d611a891c804b10cc012411982322462119c23312390d961b2892086d30da4490436b86d62482072c45b01c9045608a8918808b000c0224395872a248a1c7c38f12450e461c8892289eb10dc27a41cf800e073a11ec23d123908ee11d891c846f08dc48e4397872e248a3f8c7f112411fce3f989208acb159448b455f8abe245a2b3c567122d15862b089168feb1fd449046b58d6a247247cc46311f11ae635c891c912f225c492489b9136249247dc00911f5224e44989248c2f185c48d47eb8fd6248244ec89d1249226644c8924912b225449243cd879a24924ffc19f123506860d0891a89a7134c48a49fd886a11ea26bc4d712291336266891489ab135448a44cf899e245230cc6191235184e26889148a4f184c48d450b8c1e246a20ac0090829))) (q (q (ReplayFast.packedGroup 6 0x3c446f4bdf86022f76014809697b7115c43486d297b32ddc0c68b78842b083c10a842a97af01641f8828897ab24942d788d1112519ae17e866a97a7246c0d5819e909b2494200884c97a3233c28d85d6979f0bf440b4b5598d2231c5aa4bcd94ce1f4c42b460f923616bc48d892d0c6e26b43074bcb8fa6299c3f94bc9923603b40e081a0978f058c6914bc58cca10c24a2c4a7159e13bc48f852313ee2c6a223c7b50f2d026604c8945013910f6223843d08d12f0e48d85270c2e12d43e34b6784a630d460b8c208e8b0bf43a245919656164448b45218ae634545b38a390ca627443e789ed111614825a8c6370b5a2d425e0c6970d3610b22dac5ab0b6a246c5dfc07d0356067a5dec21306021dde3bb82ec962719743f6400b959e2c1c5de800a95a3248c673833119d12b3e56780c715a12bc65788b13123914866c08520977b127423c4bbb8966124c4fe4bb9896e11445434bb780fa2bb2438c92507fa21c2184c309062224ba5dac31705e91b3648a848d1302173c22986cc97672ccc54e842e8cdf19bc43943ff87fe20aa5d8c2fd05e92ebe32c87ec959b12cc25b842c83e324743ce81f083c313ec2b041d983c2076426641ff89a607fc2664033891a2b32013c027006600925d6c31b09a219b45858a7c975319f4417485b90b60e8e1d1892089bb246c4918ba909ba2eb45d780f507e629025d7c91b00fa06ac0cd4bad923601f417582fc8edb1db448c4b098cf210b24f5c9190afe14444f5434d869a27aa26ec923123601f45d48bad01da246426e80f514822c24503849b0f3d0ffe1ff8822975b246c03e8ba90356066a5d5c3f707ae0f5226ec91b00fa0bac17e44db89ba136c4984ba99246246c5d48225044e2c725d4c91b00fa0bf41754ba7843e2e8618d894e973f113448a4b958ce61292575c91d0cda2bac2184b05923a19b45824b91923a19b421886630d792e2e3e988969713233c580499193221af2430c91d0dce21825bfc4990bb52df61cd892e95df246c0e08aee96f7084c48e4b7584a20b2c2674b738afe10c25b4cd1514722b8c5b3cd231a4a0ddc6858d0e82572cac0958b2c96cb2ddc2f78b7896bf27dc58d87d896ab31c45a9cc851935243633686ef12192d4624985ce88db2a3c236458b805a025a253c58b005a129a5a3cc2118692d16595858d16592d0e249842c8087026c04b8043007610ba59ec09b0076025a599c055058a205a168cc9105a2324a598ccff1a1d2cbe2f984308af32464239851b0af12ca65a78b56964f0f7c1ea4b25859617a43b3876b12612c865bb85f316f12c7e2ea834d0b9d088632b887283e307c41104143828605142154b1d826e04e42154b17889a1b5a430c91d088621844db4b15869a0ec44324b1397ba07cc5ef431399760c4c65e4b118cce1fda587c1b1035224ba586c4f709e915e6100857896171344343844d12292bde2ee8af69613246c5614b05886225bc330899193221aea581c45712292c062ef8aa495ff141c48b40a595622abc05280ab085d2bf627a842c95f710c432286718ce21d5a57cc0ef122d2bde2f1893095eb322464f4af39246087c55d4af197ba07bc5ef4aef81da0662576c2fd05d52bae33186b8840f1584103856695d321643274ae79a26348a572c0ed12312b8e50789d10f9e27b4278888b0a512b86101822d099d2b7e01686b295bb17842184adb838a24ba4b9c2ef12e60baa56cc5350a7210b256bcb5716d5297652e8922936f1adc4db86b895ab248c1d78abc95a7115c4834acd8bc21752565c5e109221752564c07d05fa0bba1c0c7ed07021fd221fc43f08d12b1e1d883510bad2b1633382218d6a088435e4ac3924a04ec560c3e307992aee55d8922957f12544fe43a987520e6255ec92301da237a55dc0ed076a237a457c51b0932235c2e743f587ea22ba53dc92114ce29ea55cc921122e141c42e87f2956f2ab40124ab595260ad2559c62112112ab603b807b08552aae4358390955321ac1da86d28cbf197c23f420592421fcc53382050abf08a42af4aa7829605245204aa58a26175a551c49b09992a8631085370c350f961ee83e4953b07ac1608292953721ac1d686d2953303d407b84ae947719943f545ed924a100425040af8cda17b451d40ad815e02b44974a978a1626b430a4a95828204fc520406d87e60db4215806d02b915162a285430859151e52e89190a8e0e3a549c49b099918be317863d11052a461278613045a299a546c1c1034915762ae855912f915d636986d707f215d2545c90512312a2629f853d08592a1e2208468950b0ca4193842a9507034450143f384e601dc1f9496b846e25ac11d447188e2217448b4a8184a20b2c2694a7f8a7a23d2437c51310dd29f6218866d0ce61b7253dc9210fea1fcc3318505086110363f9840d0fd929e63ea87d7085929de32c887292df25bc48e4a7581da245c31080ef0c3129ce1d08a5c94e312342f08a6f8bb226a42ea4a5f8faa297a536c11f024a1a3a535c1ab00fa04bc0d24a6988560db405e4a67906a20dc2184a65891211ea531c33106460cdc49088ad1129298626181c10c2924a648c8929022d0f961f28894948f084c03d8a4694bf197423f4a5d871e255c1cb49f3865a27ca52dc1bf038e24ba52cc62f0c3e1e6252bc1df03ad29560fc81d690e321c44924a53924a) (ReplayFast.packedGroup 6 0xf7c1e84551942a15445bb8b7916de25945b14bf392860f2a59dc921115a1fb2592c79d0dfe1e5a55ac1ab02760692346c91910d21a324d9c925112a26cc44e486d91de066a408c0c310d9202e53886870cda02bc28985d71022202c3a441e1922e10cc012842d005a0782518c5f1164918be48a862f152128be2008ab48aef15dc51845418aee28ba292c5250a812bc623c8b3a94632fcc518456d97e634122a7c56d192e32c22a4c54915e2153c6154bf58a92309a45ac549184915b645a8bf4810732d42b640818102020a25ec4bd122912ee25d8914999f249409e8c0a98db246c0d58b1d13fd31ae4fd842b13e631aa5e5cbcb1241314e0d5807d01da2a32622c6ff18891f461f887d097730fd462945398a722ee2110c69704410bc618d820905e12f960748be48ad315a44924b8b97162492585c31b1615197e3ea865e951714dc0778a8a95730e8455c465b8cae196a2a3c5471245187630e891a8f4b1c343d24c0d8b4612045214a5994b2246a193c32703f2292a539c923042629ca341c2fd0d0511d6006847497fb084419c8bfc959f1c2c60649758dda25d43788ace985f1c44617443b888210ea619c37f18652a5e636891a95070cec5414115822a24620a2c145010209cc48949b7936e247252fca97123525ae2d084fb0a7a13d2487c96b12391bf637e8a5e890b016c48784848b2316445964801932e2002666c8cd1139332e468889899930ce419d842a998f169444a4cc5924a250c1e64c4591de3112661c94303ad33064558924997f28f444b4cbd8cce247265dc9250dee23342b44cb9924618b465bc3a1071d32ce659856c8ae3115c2b841ad807200920d3c1ad034e24ba041c083085532be37b8924995b13fc27a433583560582199c333066a10aa189c0811401011e1898a2e80830104023816099571a8c3528c989953326c652cbf5195e22d2096cb2b025a2cb2035c06500d60582651c06300ce05825b9c58316e5328631b861a993316b42d5842c992b0e4c21840218042007c05249df8c6e2452115cc410dd208ac48e4977988225dc621456b93be15aa4bfc91b0a6e18d430b49338d4224ca1e8c925079a25fc1e84c8f8f761b5e22b86d68d3b24543dd84cc842f085c34e891c991b2d8c2f28b6b1701321e0408a40927f05dc49f4c8384ca32061f183d498ff246c03e8bd298f71c1c385842c98f3125c4fe4c65924222b45e540f781ee003410c802918c92e1e014823496fb0e7c5be49e7970e279c5b18b6a98df097c200894098db06844a6819898d707dc12e8a4a98cf0ce452a4c658856254c0124c5f886e18b25b2cb65164210c221dc539087523fe68d8d1d130e23fa60ac681182931761d0891c807f00f401f809498670df4217884718650c2e185892e90ab2fcc68146238c46215447c496992d20a3a62dc4c1097e10b262ac1eb04a92a0e0748a82988f0c3c3ce828e928f246c2608c4683e7031c3f541ef83de07cc48e42558526251c14640e181c209542174c53861a01641474c47835e0554623891a934f18dc2e749a193422482413c82d134e209a624c92111561f4c4d0468b8d16246a623c62115121842622c5a51162227a4d0c7ef13421fd261fc5af119e227a61ec0bf02ee057a61bc0c302b930ce00184309863247449081ed020919ee33d8872985f1f6c614c69f14ed300e48e802b061a300a60fc1b702b92ebe490842d147a2eba609cc131235307626185d68d1718d43454c1b8fa63056466889e982718d4505424b89821cf20fdc1fb07ce092a608cc2d189631343748c191381303e17e826912e530362598abe9817233c44943a987360ea2604c925028e17d2603c85b0721301612d807d06362ec2601c91d03da0e8411a4999922a184c4cc84d498030574049816097ff115c3094bfd84ba07e452b4bfb8c762a825fcc85d10b20e44105891c911f24941ee888e86cf24841d0836697ef249446787a097af24945fb834117ae250a5fbc92507c60f441e9813f04d52f5e1358a50978f2a7c2364b998b862bb25b4c4b50a7e114c543423b923221a43488b090e9108ce48e823312e208ea144cb6905112e4e02c8bd707e22da64bc828a95c7097c568c3e305152b3e22d8430945b07cc5e088728ae728b42b98b68945b24842b98d1514722f1c5714a118ae62b8a189c313145915ae56883130ad522d618988b4932f2b3c50844a795e2265a24fcacf15e2129c24f8c368a832bc42a047c5959e129c3e28b988a932bc42a44a1995e2286224ecacf093911e656784788ab7129c5788acf0ab63202280cacf15e2129c28049d3894e2b3c57889d28a772b3c253853a8a5f129c5678af10a5e3172233c4a7159e119a5b6c4a7159e1f145c94523959e129c29144ef959e129c277446d959e129c236452b959e129c2958b6c8a63002c2984a0f8ae6283a329c5730ca518ce2b9863293a315cc4e84a3195a228c2517cad1145d15b6189856c8aef0c4c65c857697eb2b446784bf395a233ca069c0d3140503ae07380eb0855278e4f1891a97e30c0459e4bef81de245a5f6c0f501ee10aa5f5c43114ce19cc4144be990d6237a110c67904412f9e381870508592f961d780d102252e2e467856991562e2a2b1c0e3085d047648b85691342158a08ac11512ae04725f1c25b0d1e205a12bcc4104ae310a5f0c923076a)) (q (ReplayFast.packedGroup 6 0x30c50149f18b66145427a44ad895a2464218844b13e11bb633986ed0da917d613885f49927214c4be4bc9908e1a5247dc9a91ae119a60a683ca8cbb197433448838f861ecc44142d1923604bc5e442cd85a210bc64882cd19251f063e088fa9ae307340e98c609adf072c0e88c609a9b24843328d4c9a1f197433c887298c72ddc0c68b7898c3299c41688570ce6315e2898430985709c42504b6d8a26215a560c92504ca2b025b0c43908610e1612d826c869b0e141a64b4d8f6624c2485c90b086121164e989d4907f20fc4228930969719b46874b3f8db2265436e4af18dda10c24f6c1bd0e81222e4f6888a947309c45d34945985628e223bcc57185611da2b9cc2b0ae51486615852080ff2cfc03f8944942330ac50849d598ae275224fcb3f00fe2bc424f47c580fe2cfc3e24a2398ae288a45ccc571171156e62b807f167e2bc42ad49d380fe2cfc4e9453b80fe2cfc29d446780fe119a5a4c07f167e2db2291c07f167e148a277c07f09dd11b603f846c923f2cfc48f452b967e01fc2954531967e14c2005cb3f00162d345b047cf98561f3a445cc2b11152b7662b8c6092c72cfc5a54313967e2d2202ecc5718c5012e02e804b0625242e3398a7d132a1b62297c90b09a50f5e49283d707ee0f4a280c92507a6258c1e643218bbe2b7201ecb3f18ae01fc28089d51abe14ba01dc03d00760c826b6c17d16c5065e0cb86370a1535ae1fa8059051135a65c18b4f11e133f667e80588aeb115c12785749acf061449748f791ee1492663c925115a331a6b2c0c31a05358e48a87bb17fd358624986a286b70d6c1af828a9abf25dc6164c2b9ad223646b549e796e2279a536ca6d1856021a1f2c3dd124a0fd41f289cf113106360c68189085d2d0609d8964967f2cfc09e8b408b6324941ee8265079904f609e85b11235357603e830105d526164928271080226126adc92504ca223a69fc9251a7e25926acc4d1129d261649289850795104631d8bc2847f104448a403f807e08fa6a9c401164d35464f9838e8823115c2084d4f90aa344a351c6a30d4a10b25c3c30d170d353649088350fe908fe186823e931b2634253404980c20984024423d83da08f211fc02b047d252e4eb856a904f248441a89a0857b19cc36c42bb8576252c15e417f96ee05fc5bc441189a20c6c4348673104e104436a4d37861a34da6a5c3a707213526491832b14e502f606180bc978f01fc5e348c38802230a6a3c8b5187135161ee832b111e258c1e948518802097c4284d438856018415a4b27865609c45934985930a0f3a2d1c5a10b4610b26a0c32b12c934fe09d85b1123514e635085389a7b12643ab4d3b81da2a3269cc0e901e2191a176c2f905d922be31f88ae9a6f07b45c94373924210bc0f583729a6b14945c08b969a67097421545e78bce14ca296cca519fd0196145806505251496578852488ef2bc42a88b7108ee2e1450c8b9b144214b445c88b5144a30e40238c4f1466318c66e8a10894f2bc42534d3195e214b250bcaf1142d34be57884768a032bc428049d395e2274a297caf10a5d34b6217868f03ce0a42694c3f51139317634c8c5d124507d60fa81d69a4f27cc1d083989473342c2b68d130ae628e467f8a1119f2058c6914d218f7615d249ac6a11269346606a83709a2f0bec12d82f49a23233c28c83fe9a1f1a1c5cf8a7c9a1b249445886f7112d342610f83b511e5307649288ef0e12224a1bac921018a0dd41b54b29970a279c2f28b2891971d044658c1c9a0f2474336896f088626da682c3df07fa09c409d83d49a070fc40ae4cfd87ea22b40ae43318662248a4a6c91b17922534577459596561654596497b9232115c31d897a99f731043788c4299eb14dc48b4c95874e0e843f54567840e32542b34c3387b61ee242dc6a508aa1b4a1d3c3a710b62472559c599123618d4609899f1565212668d8d1d109230ca64bc61f0c4a24c262cc17b08d52fee0028430811f23bc2d28bfa8117022c047823488a3114464b4afd82ce06e429a84fd0a2a2bf22d4c8ef187d05ee0bd8175125d169e2d385a908590c2e18a830a974b146427a4ba384ea224a59cc919038203b43914af1974a06dc5d1447995e211e44ac8b2288f311e459c495996562cb458d89591631315e62c827518ad30ce68d8c331a392bf651e8afc99e709945764cf19242141c3338a3b8fd6272e4e587ec8bc3248445e85e10bbe299c51d843099df0fd4455828e99db137c2728430868709241a1842c99d704c419d80d299d305744adc95b02b528fe35c8a3f0d79339e261863703393396229842c99c712640ff40df85ea0c1417c892e81bb037406f8290887f1a8421f49b992421fbc4dc87f299c312c425a842c99471e4410b82ea8083328c035804100e5337e07681a4866705341998a0299bb31d46918c891a26327c65988549963096c18d8cb099b72c643ec48cb9236232c3a0430386062472658c2091961235646a88fa99b3246422b8c96951b04bc5464cd7898607042ea4cd5993632743b08c7d13ad334e48d81ab12a6066a668c9170afe140c2b34cb5923606ac03e819a99630bec1794c97923218fc2394bcb80fa2ef25e2c9211156299c5e58c490a062f12612c6ff184930ae09081290d1d309e5bb818916f1252614889490525309645589b2942b18dc2854965924a) (ReplayFast.packedGroup 6 0x385e09f814113f50a1e0db809684ff0a1c13f83cc9c2b18842d186109c2704f431b8a5e862b0e9418a4b5f900229545af8312894718dc251446b88d62e92705c1771c1514362868b0c9c2303bc46f4e0f876a2f8446f8e0d81d210aa705c0c502bd00e601c8a468b27087c70385931c160cac2d7859311de087c1da8abb11be03bc4f089149c17375c4904c7586360bd22c9c21f0bbd047e08f8125085d08e62c98937045208e428f8c749c1316943108e029c0f1bfc13a8ba096171b9c5854e058fc208824e7c899139e2252701c611133a185a5c0c9250fa627e24d4cb81166d06362f78bfb0319085610a842a905320b44d488289b77235c6dd4dc5916a3712072c18101c938060e585051ba1076648a863703b137fe24c85d49bfb14644f24dfb85f20c5c1774de38d3216646f14df9963a337a6fbcc4f00b935ee4c685e5094d32f63748c1888a3114448c4bd1997a1ad235fc6670d7d15e63e9857887ff173c1ff85d68437086c0fb46c1923a1a6436086bc8f3f30b43748d7a8af3233c48c851b0f3e2f442bc83ff84a20ffa24bc4970ead20ae2d7889687ff20ac1ff8ac7086135465de821300ee01ec6a84df5844a0cb41c74df3963a334a6bfcb030d3926ce51e89b287db0fb46bf4df191de24426f7c2f9176937b648a863b1bd930462a08c85146630426f6c699122a12e43dd8c8f08ae36fa6f5c217071d17062cc85c114dd37a624984cc95a71efc5694de78bca23da6f2cb370a910d361a685d69bc71eec31b8a711bc1244625c89109bc319b453e844d0d0d020e64d80829bbf097c561484f909e20c43fa4ddd8a261464336847b0859376e2688b24993b1eec5ed499b97ea30e246acc9d010511ce23989188827104c26647bd91da1ef446a45d993361762614ca79185210b21bfc54106fd37665338a791055375e4558d2e9bab0f8c12f87de9ba722e44b18db288e7151421684550c6a11ca6e8c599064217126e7c8ab0b512fae1fa88ab079914a628d83fe89e313c429448fb91f62faa1bfc08306fd358648a8d610d39367e5708d9e9097097c4254dcd9842372e6468b969b932ac46768aae83b3245424c87bf03b236226e3c46d0fb1371661c8dc3989e258a698c2711a6135a6132884a9acf0f8c02c81609aa72ac40568aae9823284464d8c111a4534c61fe83ca9a5f1f4c2d44d0f969e2d5c46e8d6898ef322c64f4c7593122812253cb4f0a7626346b684a693572ddc5bc89ab1acd2bf668d88391a3922ce18d88b2832f12ec09e81968667005c0098332942f246c09d8cb49023070c2d98afc86530ca409b881081ef004400780f68a93285c2a44a239a5e152250cca1714311f3e6978a1889e31f3c278405d80ba288a5cec05d18ed258e02e8c7488f311e44b14b37973a34c2189cb37062530ae34c8c2a942b285448d4bf397e62492684c1b7013527864f0891a95cf2b9c49246f58faa343a2b2c565122d197637a865c970f2e1c48e485190a22492461c8c31249341609a8d52864b0c94682408f8972023a629cd09124530966128924945b06ec0e18a2c97cb04bc629459d8e0216722cdc7d70b352ace559891a96d31a6c5b445ab97ca24621a1c5ab0fae146453f432784ba0c9a0f4c1e9068537060638ba49b7f093c3364dbd8f3a111a6ddc519134d36165588aaf1b0a02924b9c26505fa25ca41fc83f1a39269e24c89a696ff235c28c8b7e9b730f7c1e64b498c6e07fa253cb49094d0df61be8d1a99bb166430d4af195e21912626cb8111ed19163228a67189a10c23e2ca33189e284402e8cdc89cf099427345258f8a14926dbc1e5085936d61ee83d09b6728946448047193e32cc1bfcd0b124233dc0b1837e9b63247c46e4c4d8cea199434a4b5396a6020a56ecc4d15b936be2f28b809b472ac45578da3014928566708a149b5b124c60646bb8cc21b8435d4dab94e22c042184d85800a33b267dc8350ce620b25f5c1d5039a074c5f549e18c6e2782656c56d1a25082618d82091b09166e2cd8cac988331046218cfb15e136a633c8bda9823344c041885492ef2b744bb8c109b4f30d462549df93be369625d807d0a1535a66b4817d170130ae3dd8acd16492d065a08924973724941fe8c2a966b2e6c6984a55966a0c4a10ac21514a9350e2578d4287b30f641ea459d89021672625cc4b15b9368e22d8cec89172494467877912d911ee245847a9b4312ac5334d9f889a1b526cec7d9123d073e09f8141085506fe0df81ce8bbf09c45d0459d8b3a2eea1bec37d1a3914ce28988370a0a177c2994d9b923e2d626ccc63b0ae1365e48f88f09b2b336448a4d93984630d26c8cc4b15ba31c25b2cc63000a2d926b4cb5916c632345b58d689b1f32146544b97972e14926c6c91f16b22daa0fbc1f703ad2b9e1fb83d9079d0dfe519885515ce28421bec37d06fe10ba6c5c67f056915962bf85030ac932b628c8cac9b133384216845308d1361e229824e9b0b09c4180807d05e911260148024862b06d418a8c32887f112421f4d83885a360624a8c0c93ab299421649d393a600f44ea825384a6305a6bfc3050f7135f6182892e9af727044ea4d7984e2137211ac91d060208d2176c31705d9351649282651a8902ee0cc80bb033535de48d85af12fd35d633986d49ae724543df849909a5333e09d8cce8d1b246422b868c9ae3)))) (q (q (ReplayFast.packedGroup 6 0x36bc5cb45c78b8e17120c2c1b3030a0582716cb3d0d1d11fe2838b3a820b1a04216873d08fd01960328104983722b43848c1a8c7318e43444e2b8d322c925b8c91d0d32341a4b4c0eb03590a364b4828c8b0f2d5c5b88b288247161c0918918961f10b45668a8694132c3c50447ab83da0a52181c7ab0605035e22c845701ad36be5e38997164629545ac852b1b5e1492714c33b06722ab2675c3f319d62902713c91514ce368422686129c4b0eac1c84e2397821972710c3f31955379e29d8de6907f20fc68d4e1f8f7e123c3ab4ad586620cac44b432992460c8c1948a4115a938762588a5e995727cc65545e98bd202ba70dc92306460ebc1ca479f982e1e7a53bc67914ed3866006826b0f530144500412b96562cb448b89f7123204ac3d44c0b924a16bc6054e138b5e224a707caad05fa096c1754c1d924a233460e4e0b8d1e09526ebc91b02722f4a6dec13d17a535b633e87bf0da5343e1328ba291ef233c24685da8a4b2f1c4cb8b2314aa1f6448f8d0f169e14ec2928d6d11ed360e09e813b14bd337625d807d0f313256221811c9927309c6c24039843e00e260fcc1f1241156625c8558984b247442c8bd093232a2470440398072245249ec6991b790fb607683908073086c01c83ed066227e2429cb6908590fb601c821b19290106705804084ef0e7c0da83ec81bf0fcc3c140398072314c07480f104ee00e406f83df027a0cac2d783cc8ccb1a045d240df81be24522efc0c50312056a1d4c7e309e9037e138821b0bbe12e47098039132224f4195866501da01f466f83a9037a071418d80de8ccb00e410d85df1322278206fcbab01bd035e06b81128ab318dc66e4527840e214a178c9210cca209a01cc9150ab20cc449080390a4e086c1808c2505e12bce55188da8ab3248429380390602249410d82f109722bcc30742f1924a2f2c2ac860f04ea12ec17848f9826a2d8a469c6ff1bad07de45c8a248073149c01c833f0682234a01cc52700720c6c138830105ea07dc03b8e0e91a70c6c1388bea8bb3004c00b85d88f8318dc6c1478591a61f022ecc3411c1d1566492860f192612d44d943b1876217645634527922a086c47c85591c321e142934e19843612e448e879d0f761e5a709c13b1c2523e6490821b0bbe2e844928275115638641988895123a23e448a4e19974209bc1398e0e89e718942794d838b5a297a56dcaad05d52b165a285950861270e4908503106e25f2363c1bd15b51566490891d0cce270a199cb730af9086e1998559043624944da86c718a60cbc07884ae8d8f09d45c589208d4306dc35045598666087c1da8be111be03a4257433384362494477821f1741086e138821b065624841a0833f043e0ccc42c891d06362faa199c21b06820cfc19589210662360c3c5877f0f0e1e444cf821f06362fac48e8ac50cce1c044908343123a199c19989150c6e156436384cc958b2b1448e421b843e0ed446f8d3901d200e418d821b155a2ec2706c3a7072d307e45e8c1e9c0f0c046eec4d105e5360e1388ba69a9b2c3c0d248539242299c3f98d4d10a533c606885ab01af035c08c4039843e00e260fc92110b233c201cc039124a16bc60f80d9066227e447789251c0e2e845c5827312421e0c6294d3f924a169445889ce927f184c1278da0808324fc020842e817b04c405e4ccb89aa26742674cab88560db405e4c95924a27e43f187e115e633843074c1f876a384460f4c938962183a4d9c925115626ca60fc915007224942d78c1f13f21f8c3f08af3142930a6490885909fa1f743a14c1f807224941da88ef17c2237c07484af174105ae49285af1995057e0b8816b02bd256e07683988f53048c21744f38f5213ca47ccb691c0a1f1a1a9c44106a51a864ad8c1e89e7239445388f88667247435084f2816b02d40ad40c18182032419949cb939632525f5caad06020bd2522c0ef11e5259625c8964932303bc62949658b3218dc53a49358bd6360a3c1c0f11c191c064c8891c8317188460f41878316061c21746c1960e2d7a2f6cd2b13a100e601c8914805f00b401745938282281a13fc9210a0620dc3f841f1827a04ec30c40398072087c2ef404180a6010201cc637007209fc19580d906822ab410f81ef0662270c490891d10b21e7425c83430f76149c3c881f10d6a1af4220802d0ab238643608c29086a29144a1455992422164249848d1852299c1fc8c928a4f24743ce84b90d321e5a01cc27f06820364556821f060200e4323831b05e909fe25c859303de09fc3c5896512420d0c380827f0972164c138878b12ca24843c1821f03de0ed41048e1317d6149a13fc59304e217b431b84a111b2087c25c81ef076a156469f8b4112ca239c47687910f0e1dfc1cb8d49074e247413f86bd0a32175c54080ae8ab3164c10f892106861564138821f06360c0417a80771c1e077a2acc91d10b22bcc13fc4b90ab21e1c709827e8ab324743ce82710bda18dc25088d9097207bc2ac879104fe1ad435e8be1027a04fc0a08441085600042168ddd16a1156652f89350f2d149e31b84b914be16b41a186fd19563264544843d08a6149c6c48397049e15645338c948e03247442c870081530fec4974045815201124e1c921123a21641a18701923a270c3808465126613ca4b2c9651682384a6d0c8311066368270cc4590999) (q (ReplayFast.packedGroup 6 0x245264ec3c9112531b6352821f0db6114c48a489d88aa241a0ecc89d0d4a06bc0aa816703b130260f18caa913b06bc0aa8a89122d02c602c815d19fa0f8c44e401b803e006c22d891519da02c25f0c62d1c852d06492832b16812eee48b8a890ac12e563368b9508612d7e491822317c12bbe01c8916950b2a146b846919232115c4348690832306dc0c887988913219c24447c38f7638aa304c925066e2e6a244c7c30c11105618e841481530fdc054447d88fa12244fe407f80fe245a53bcdb912491f2e0e981d11b9224521c5c32b12420d04577838b0f96085c5208435118210b461489168f9729dc34c8341067e2ab4679438b96be10cc4a18341067e2ab41e483c70d3629dc1c58bbb0f952d7e219804d12852c3e336868695df0d0419f8aad07920f1c4488aef0866250c02687ca95df0cac5f38c29122d1f2e5008913093624543e58919122e2da463f4a939402146431b89e494ef2a4c1a0833f155a0cac1e083c9078e0cc448b89210cce22ac60f88590fda0bf402680c702ba06ac53b891a95270d0419f8aad07920f1c17e8a7712362fb40d5819a94ef0bac53b84b9122929de17582f511de376a122c4d1048a1d22527c479160e1272293c527122d08e62c78238945f01f46fc493392662c3a292cde70a490856257821493d3354449145238a4636ba4b4c01112d119960b38664938f148c71749af99e224624c9c1d51c01257e37f8dce927b249413283ca8bd339044904423884617a21d4c5b90751249e0a08e1891831f5453b467b8faa19ea1d8c35107610fb61f689228bb31764491485f9c12246a3e0c7c11235213e379893c8183003c06044a389462452425cd6912491e8642589248df3213c490467f9a62249219ecdf51245034e19e814901a51846492889b138e22522f9c8c11249103e2a1840e8b6f1c4c2db44f390be13ca05ec32f01790b8e6658914831b17cc0c642df9c06246a15dc7031c090ae637c8d80856b2d7c48b4283999a24920f4c1af0386249446689268033007400c812a83cf008c00f812a83b3076421640418082248a0a2c1e70582252206ec02d012d0106020891905ce08941138143044e08941718145044e08941b680dc828b249452783f31285050e48d814315dd037611382250082246406e8013028a32ac4904145842624740a2891501ba10dc62d80411232084c47781e9085a2f943e0891683d324745b48916828b19e461740dd85ce290403089928083051448a863b0972248c10f8d630c22085c109891d00820b7c16d82e305ce012452081ab0f7623bc25c8b2513d20374047891681bb016459e895d085e1a3c06e8ad30575051630880411246084c48e821f044e089416f82e305ce085c4af81e90802248c10f8227044a01040a182df05c60b9c10b8145043e089c11282df042e0d046a189150cfe32720a2c3d5056a2fb4030814505720a0a15ac1430332245426184570f762f6c33f86791a8628bc21b8acc83d3245422b87bb17b619fc33c8c6d09860ad40a18aef10d2115c3dd8bdb0cf231b426189af11b22a4c25984b70f1a1e540f487a09527093c5a589eb122d26be3dd8d210d222b3412742b59a860ad421b8acd1525257e56989148c23248c11380410426247410f82df05c6085c4928c090802250c03089150f762b4c6c58bda8083248c113822505c601044928a4f07e6250a020ce7512be248c109891d044e089416d82e305ce246c47787d30fc61f841b6804118562452020c92107e22a7448b891b0a6e184421d87c7135e06dc02c804092bf248c109891d05b60b8c10b895f0e2229dc7028679145a1f44490495f9cea246c4778e770f8e26bc4af89ad122d257e48d88ef1cee1f1c4af89149cef248c73a8213123a10ec48b4e75923612e448a48a991522262739c7670f5a1a1a4d2c925119e26921bfcc8918960dfa27cc4f9137139c649087d3115a29ea3bcc9250ef22fda737c923065a29ca4e7c9cf12490dfe67b837e8c23246c31085990c212b3e5678a789c27384c4924e6d80f6250a1bfcc7d141a2d541bf4e6b939e2492734c2171c75399e0f6892a98bb085c62e8a5c9c2b246c5448e149ccb24940e78ac08823104448d4041967a01026dbca4119e511be373846e85cb0b946db4e638f7e245248fc1ef0515048e5478a9f122a247c03f8b2b165a2d140918d849cc31694456889a9cbf07b43e84e5d83be0a2a72dc1ef134139660f787009caf0bf4027828a9bf306ac6fc4e55922a1efc26181c113022c7c396436983c60da2729c3e304ca0a2a728c1ef0521015e02b8e4f858a0a3a0b5c16b124939365568bdf08551b0636089169c97248428388ad0819251e48d88ef0b4a251c70a416b82d627345ea4e49947a2492723c5a5115a225a722c92301d20d0415b4e4392460e841958a5c9987330c215482b924a233c41547bd8c6e219c3de447190b211c2658c8ef196100ae186802b1a59390628388ad0fe508f648e83a1047938fe57b859914dd344e6918d1310aa32cc4638c9e871b13f41c64e3d84ba077c148485d87ea0f8c44d43a390ba0e8a71dc923074e0e3a71cc3f5115a14026cecb191232245c58389f71b3938de1958343124138d609d83e3180119ee32c867a977716bc50b45b78b6e2eea719c9250b3e233c34243a98a7a0ea2718c7d31241103e2dc840e9c5f) (ReplayFast.packedGroup 6 0x359c6944e2d8fa630725c3c91d04322e1a604cc090fa111ae0278a0087271c7c235434b86960e4c42b4a3b94762482589c9210faa2c4a0d0c13d0b5e06826f8c6991be127fe09781ab13fd1d563ba87550cee290c2164e1f90d615c2484c91b0c762422526c925149a17d270ccb6f1709369e61686e91b4d21c6492825f10e10cce29b833283e707cc4904d6b915635aa5b0c59516c138264a18dd49c0b097c1f1828c9b03247460b88b51b01048e3ec8122989f23646d5437f98d231f448e8c170dd230846278c3512c60dfa238c29108e21a3a6c0ccf7185a1ba461c8a211b01226e2d7889a905b0fd402c828a86df0cc4435836f1059380e5338828927f24fc48a4e0194ca2f12640c3fd190107ce06381f3139a1fc26efcddf124905ce46c851d02e62d426fcc1df042937d62fa8924913b113444e4de7922a073422689910da9376e1fa83cc9ba727dc48b49a78a3a05cc4d3420384061b726e7c7d319f536e631b8499163d36d615b891c9b5f1aac5dd458d8b1a245a2b7c05907c63972089c45910d615bc08949a38fea268c3f84bf9876a2fe26c5c3a7157229ec48e4d81989e374a6b4c68f051915c62b889189ac71f8433c8a2c9abb0fd41ef8e6a9aa321ac1ca4d439b6a2492698c45908ae16aa321c3dd0c8533c61ee825f19e134861d083b5073133c620083d4999b16bc4d3428384b62a720fac681050507760ee81f4996f32dc491418790b21faa0c1c6a30f6a1b4a0c0c1870306061c0c088b2830722cc0c1842e95f32be446f4bdb87ba2eca41cc83913712b6602a8e4e9323093c309822d0861251e2838bba90f71c44389891b1512251a3f7c1ef03da248453387d30fdd21d63898711151120164c8891a8f4f0c8c4f7471989a21eec177464d922a1efc251464387fa1932314c1cf067e1282128c5d704a2173a313c91509721eec12745a7924603b462941438286248a2a5c2fd0b15050e17e87d30dfe09d428388ad19e2247442c86670fee20c441985a7036e18843148627123601f43bb82ef042e089c11284d10c9e299c2a589150dfe09d45d3891b00fa1c0c38287a7131221d432180ed028636f43a084c30d99152e35984410a96166c5f345a78e061c1448a85a70866333448c8ad910d211422d3ccf1123a21643e988ad0a0e199c3fb87190b4e1bfc13a8cf1123a216433387050c9e085c5e082eb10f601ec66689188b4f20d438185a706421712321c8671232115c5ed8643100a1db238cc91d0cce2164241871914ce110c3594ccd999a1bfc48d80ed00fa1ddc1128d13963a32d2666ccf1123a21643e988ad0a0e199c3fb88350e061c145448ccd0acd33c637f870304ea1c1410982eb122a33c448d85a50c422a2425d86370c3133f64f98a7299e31bfc5e54c2588823092666c5070c4222b424181d3039237424e5cbbd1cde2ab21d1c3a31395112e48c844b0b0615ea3afc92313f62aea248c4910ebe1d5a665ca71160224344854ca19bc618dc5804c9d924627ec46f496980f200a44b44b61968a2d840954bbf82762efa645c5af194131b60d887b897a3268448b4b17874e21ac1ca4acb959619b211dc91909a2245425a84b108ae08ea554c0591c69225612f8894953729043bb4a8784263572508c217120926c642c847e921f12ec17e877691670eac1d9892e913b1b9c343485b8a360cca352c21f11651a0e1d580a88ba738b414744cb8dce2c5a22ac91d0f3a2f421dbc2651c71090e03e868283cb00e448b41d983b2114c48a41d98d4a0edc38487b503ca248c3cb88ef03b2246448d80ed0f6a01f4121819c83b31ed41db86a50e1207943cb88ef1236076448e81af02aa115448b8ad908d201640d584ca83cb1dfc0f2430f98e2322c51580471466344c5084243922a130c24c84cc83cb0edc35281e5061e090c42d8469005a01f402c85d284872274229891483cb248c1db8155121e1ed433e81d9123624740f2893901f20c3c12186a5119a1c240d7891715b224645548abd10ca32d2121c243124524e61098922921f14fc48b490784b6015a44ec3b70f6a128c48d4865827a327242dc4531229174e0d5809688ff11fc4904243923a1a9419887d31492248407680f9074224641cb845510d2216c1218469005a243a141c8cd050626c444943b782ce06bc566891485b3231c64d42cf859e24520ecc6a505b21e540ec891508a62a1c48b41d98ba60b643ca88e311d2076448d87090f6a248c35281e501f20eda421c43b122d1b7e12d8bb0876f19f4369821f0dbe1b8437386e50dc6233448a8843076e23cc49c8921106e144c417484388620b3e70f848f059e13521dbc6d3076a2a6c48c8511076e210c43245d383b2246c03e891503b21ed449182d90f2a174c0f2891b10d224640768499099a130c0ce45d38d4a174c22989148ba72a1c48b42d98e121ed416c86a5035e059c3cb8acd12290b6649181d918da076435287b50866241c10f8225113a246416c845312290b6648d807d028603b46de86e70f461dfc33e87b5119a1c2436988671996124472a8757152e0b640a685d3101a224a665c6e10dce246c03e88cd086202bc28981ab1195241e0ec891b0f6a241c0ec891b00fa1dfc352867d0f6a233438480ed1b7a24542298aa91272285c449490792321154602890698db1ed433e891b18da1a9460286db08a6))) (q (q (ReplayFast.packedGroup 6 0x4ec03e8437179637ec48e8c2907160f7c5938bab07f6146407c863707262ad43468a07019a2df452e4d7b922e222448a891b0b72183a5dfcbbf123a35ec49186ff17950f661fb83d89af71bfc4918bbf123a245c44888890e0a1c0c48d8a8913be2ef25dfcbe7122e1c143818bc1088235ec4918e91177d35ee48d8a891b12245229dc53b1af53a4607c8914977f2f9c3828bc1177e02140d5813b0b72066a5dfc91708821c14381843b12323a445448bbe9d2311a422989148f3f1e7c48e4e8f956213a455749278026249a745c7671262218c36e4e898a6e245a0c5c0c70315397e5f488690f062462032c921123a07b41328064878f0f1c175464984261922705c271174d16e649185b90a32245425c84bb177a247467082bb0cd626746794c8384e233cc55384dc933b089c17e8271152a0f8c02c828f05360a642c98943190516e648a84b909762ef448e899d119e382c48a84bb133a233c21b85b9140e245425d84b904e22bb2705cce10cd633cc2d782bb05fa09c45038a9507c601641a08c8305320a3a6bfc4430d2a10c2503c27114822a54164c9e5140d093612682c90ba931561608c549a7b056c681c1890bad33564598b7d072927664ec8cd490b721a431a885a990f2d142ca8b0488e72464434847286d30da44904b49857610b2552c66d015e2a9207cc0ed01f22ce63ec891895bb24546708b48950b249437b88d10be5257e198895e819312e447787c2817f02fc06483411405293648d80ed1969270618d866a935f097c705499f98fa2d524bbc1cd039218d428d83328cd300b42b0465d924222f458946178c2e267c30c43e78cd2249216ccc6913b20b62110c7d50cba0f9c110420384061b4a495c5990c6e29c240fc97718951e9e1d787a690330164681480f924a167c0a18b8a900f005c0078013124a250c52647e787c60cdc1ea472198962b746af89c08d7b263435bc0190b2a2d92357c30d1cbd15be2b781ce8cdf0c3472e4655924a1c3c0b545ab922a12cc2498d7e89bb08945208aad009e244a254c8d71a790d664668e4681a7247442c8aea81a3085c10f8213123a29f448c80d100260d64069891486b3246c6438dd681a7034c2548217043e084c48e866d0fce203c4038687089a378421889bd0cc21a5448b8213042e2c1438a87210be60ff454a8b2681a7034400982270b8612a410b821f0426247433688070d0e24542268de1086226f402882fd102e0b1c34a81ef00a224aa068c217043e084c48e866d0d0e0344229891481a3085c10f8213123a29f448c8a4101a208943c184a9044e034c09e8a8481a712a440c8217043e084c48e8a7d123208943c1891706462c5c4de881d0cda1a1c22c8a410b56130c21b87e7101e201c1ac86bd0c9e10c434a86550e2a1c843ce866f112e10b413884dd122a030c0698b508cab087c40c89bd042624743368217100e0d642548a7d123208943c1891706462c5c32784310d2a1af4183868708b2290440e85ab086e1f9c40782c70caa084c48e821f042e29f425480bd12311956747842d10e609a402c881686b312a440c8217043e084c48e8a7d123208943c183230cda1a1c58b81ef06b21abc0fe896f05fa096c3e8435989520c8c10f82170426247453e8919044a1e0c40c866d0d0e11645208b17103a16ac26184370fce19541098217043e247453e8919044a1e0c254832310322c5c33686b7060e26dc0f78d51075e1a1c22c8a4101a20464084881d135e16ac21b87e7101e0d6440f842d07c23a2412d8e8a86b30e7c261825b0b9e05b40e38a83010e0d64149465592362ce45cf85cf0caa207c2164e8f8986207c2e74e8d862e2df2745c05905153a261fa83dd0be5207e24989149033085c10f8213123a378448a47e79032207c36e44a98fce248410b821f04262474336880f0d0e245422684310952216448b48158cc61a5416347e7842e087c109891d0cda1a1c3f3844d12291f9e10f82170426247433689210fce203c2188663104e245a3f4c92109fa268432c842c8fcf085c10f8213123a19b440386870fd21f9c35c86bd03fa0c1c21886730d2a016440a8337152a1e1240ac925058e096c677480f902a203c36e4a7d8cda1a1c434844f14f9201e40387ff0db913e641b84f89d0f33dc67f857297bb016418681ab17b9348610580ed1a4132063408924864f0894193496180b225820aac917035e055442c844117751e1612f8c808c7b219c31e88ed0f0915be186856e9d0b1cf45fb4e83977e246a740c1ef0d69383658e8a069bff23446ff4d9992322c644fb8e549a97161c59a423583de08d266ccd991231091e22c82470e9111f6389847c98730ebc66481f906e12ffe6a5892295ff24847068aff1475287e17e8ada9437286c50f8d5f18712e165ff891496bf2f0448e48f9970a23e45b746e39cfe2d7c3718015039d21063dd86790d461b4a3ecc86919b11b8e49183b519391aee5e387d889b312643df84d888471aec48e40af8dca1b8c2118841015d39fe0078017039d39f646c84a09cf7089411381ce9cf3085c587891c934f23644d34c7b9b7631ea73bc9210cc620d420f4e759482253a66dc46d19b539565918a549c9f24546708de9085939061808ada93472cd409d8b8c883f268c490441b810e095220bc41f082e106c4984e2f90d62be2694c05902c2) (ReplayFast.packedGroup 6 0x24943ba816a960701dc5cc4aff9b8e365a571cdc31102357c61a4ab5841a10aa3d4c86b072d018603082610f512a7648c863b0a6e12b24acc14718dd0e6619583988e0f2dac5ab83138e0e295418989590d7503ae07581ab1519293e1fa88ad079d290e2cc8c128a9701642a54a239242198c4134a1b9b6234d4400817d0bcd282e17e87d0940f0a3c59e856293ff2c1c23647af8f5e1e6c3cb49b1960e1f5a4cbc25b176525a642c8b1092c722ac05d8c3e92b7309448e47e784be0ff40e787e691e3245c42c88f0928f1f4c1988b9a925b1f4c304892291eb0fd451d48f188820ba2385c7b50e161d5a091cb030245179e5b18d968b1320dc2c485e691bb246c25c892c80c7096c5f18a9d00c610ba460c91b0b7216bc28548bb9c4610b2236c46d14aa0c4c4ac8dc687bf14c41ef453580161f642a883790a6922d657f8922911b1c14700488198a2258a432cc5117390176628805c90b72fd450d484197ea30ea416c8b5143520ae5c18b3690032e0c5cb47e9949e2d6a3f2ca4f16b911e623c8b5a8fb311e45ae400b88f2002a03fc07f11b91f5e03f88f08f4f01fc5ac4707978e2002360cbc7132d11b6236880084770c6c11d464190b21902356c53710b5137612d84dc8d23005461c4429802a37e21d1c3a3124110963488922884310942108429123a1d9c34c870083eb07d449246a78fd226e234fc1c310811a360e58de68c532f8449145258c522492291c5230a4902fe07480be8cf7087c60244f98fae13e2334c7a7124517d62fa892488fb12cc23e4665875e387a321ce2d1249188e73089248b5b22ac416452f84be190a27ac8bb0c450e4e6a08924864b26c4490420d841a25a215ace471249091e2d98664848b14bc48a421b90d6091a104c4930b5a290a0d6c33110c9064625d8190824721ac12240e78d2e2302060c0e70181023e52781ad02462e34047832516ba288c59a837910a106b63608a9f08d9048e03e81230412182c48c87d91229048e04789251a922c1c54f846d056a2454104867b1246127423c89170bf6182c047892507263064490850710b2158433486a70d5a09940918917124603b41058abb04360ed40d6894307220f8c186804f0d19048e27a8123163621a464744f5864a13d45ac8de517ca3232346c22f051519ee5e58922841324542cc8917041219ec31d8aa109722f2c491467b978e2c1c58d899708f20ad41928917041219ec09184f516b237946468be5124508265c68915122e2c1c2cc86371416082233dc9190d1a19ec48a468d8b32304c48b467b922e24643108537124615645e546418a0e299c33388bd0fed111e34f87070cf50f1e34c844684132c6c5278a9f08da048c360864083371f4c415408f811e066c48b8b8d1636293c54f846d0d820c945118b3509ea2c1c091419b811e246449182130d22066c10489211a920f1c491808f1232082449088cf04261a440cd8275150e311435743c7981623bc5e542098726306404789191246066c3f288ad04261a4403e8301078e233c1c98c19011e2464491819b115a084c34880ed0b4a0c0413a8a870412023c48c8be51245082662286850412245402c8ae3194208bc55543c78d1a0f1c41547e5915a084c34880ed0b4a0e3c65b8e3b1572245c23f88cf0fca18841b586b102aa2ebc2b0860b1a1e227c3898a868d2303b4524468d8d1a03b410983a11a921744719468d9a5e24820cdc08f123601f40cd86c1153e11b2174c9170c42251a0d1c7d31c65048e5e3812283372e3c48d8a4f12320c945ae8a23166a0de40e089fe811f248c047891b122e14dc0cd8915011e246c47789170a6e188431d8cdd1779066e42f8914811f023c5e58922811f2a7c236899708f2068c0cd8b63122a245c0478b8f14462cd41748b0705690f7e2a883de8347248c3468a9f08da245403e81a3011e245a346cbcb1245068e5c7899708f22c1c15a832514462cd427a8d9d038203b40d1464189ea0c9429acb35144513ee4f98cb887bf352c5114393922e0e4c23c8bc7132d0e4e1ef8a190a6a0f7c3e78b8f0726248c5f284fa8a6b2d8c29a82e88a8711b44cb4535953e11b436044f596ba13d227dc9190a6e24643ec891489eb2d644f343df87260c940cd892317ca36644cb8a9f08d90e4e5c687cf064a2f1c360437996c6179470c436b8b3206e429e84fb0cc90c960058b5d0aa10be63ba8bd485d32d745b78b2883372d8c0058a130aa217945a78b5a82170fd41ef85f281f300e448b40cd9232150c48c863b0d2102ee6bd807d019a35ec5df89170dfe09d407c82ef05d2190448e8c291246089c112814d064a0cac29a80ef123202ec0cc819b038a042c17c81a6864b0c946bd86ff04ea03e417489170c8224744918227044a05345df8c2906560bbc06680ed033e02ec0cc810b038a069c37f827501f20be4177432592321f6448a40f9819a245c07c80ef142d069e4918bab19a903e60668d7b177e245c440888d112209d44918393029e245418e83170a3223d427a8921018e0cac19283df1756215c07c80bb03362df40d3837906d50e4e13a86ff1122223448b8bbf1af603344918915063a0c5c21b8a4105d60e4c28c8bbe872723d4490813b06562eac07c8be90176066c6ca8b7d021622cc4ad40cd922e2efc13a86ff112222344408d7b0e0a1c0c5448923122a)) (q (ReplayFast.packedGroup 6 0x18a232ec343178d178663488c71295131e31b8ab11d1e131c71f44f58f4613d21e0cd57133e32942b6894510e23a1a0c3c7d911f2268a06bc187123a035c1e0847d922e141c3108923042611645238d49060222f42cc8343122a113422986370eee12ec03b8a75128638ec32e85e1085a12042e2441f91f60c8431b8599125629bc701849316110f0606b86fd122a114c2ce842d0686245a05cc0b91229035e06b844d1229035e49183c101ae099448b8507030e247418684590426291c1368077128638e46a48a5d074607bc41443c19246166406b8265122e141c0c3891d08b2084c523826d122a12ec03b892b0c6e250c6a48a751c7631945ce40d7922a097c06b8401149e061c48b8507124631bc48e830d0972375419888510b4a23bc02c83c104b20a240f787ef167611f45fc8be500de20121ddc1e71b09035e48a8599030e248c48e84b9125618dc4b28c3f127a2e74109825f1246223c3d0833114ce097c49188d907760fec630885710d62aac28e8bff073a0e9406b841f03de106a5cec3e307a10dbe491867d11ae084c100c36f14b907f620484a8823b08040fe811c8fdb23bc42f41879246061c3f689171a0a307a0c3c187089a24520c3c7ed0cce245c12d818712292e5e2cc8dbb173924f64568d2f08a624ac39e8a6709d91fb649e8265080231bc3f6493d84ca2454229844d122e18dc2cc8343030e1964331842d06422f520c3c92b14ce21642838187115a1f4c3fb41879ab62e3c0c383311bb51fb65278917172e24f419887ec8c7b18f425c8c7b0c6e126446b83c719421e8c3cd88631c7d2e3e49585990c6e30723f6c2fd122e216428387ed00b22e3a4b9c4bb12e5310e26d84d295ff245c5838b4515fd30fe4918a7513b530ee49288cd1a1903e607c8922987324943e9877506b122fe18d88be985f233c66548bf843e22fa612c2fd155a087c63a4c1d924229ec73b8c4f149d1f166858c4110921f1260dc72118e1304e46b8b008b6304f42d285b097eb21ac1da86dc97c7249445885a50dee233465d85f312420cc45394be1960e1e9a1b7c36f07212f562498a6e978f1cf44568d2e80a310ac5eb892700a20a8c70242e580de233c17285d6977f16944778c1a94af312c432491f883e0fd448f4a4d955a25ca368c6c50da22932107c20f14ad2ece186804f1459262e4cd898a95c730845714b9d88a624d2032c921065624741d0821300c92e6e6cd8db095c721045714b979242216417e8507115a016451d8b8f83de394a5c2c92315b60cbc52e49e992460e844f44b73924a2f9c69f4b6f864e1e0a4c9ca4111e5074e48e8507115a21644c98aeb03a637425b3caa719e1018e6cd87a70032079c55783f100c52d763828d3e96b71a044fc430f98d20c3a568c9231c722ae452e4021960e11b448b8d9b15a21e9c00c81e7000a00842174ad19b3605145b049db92460cdc4ed479784ea1e5c4778271124929366218c2d1b89141628289b88c4724943e98622852707b41ee8292945b07b41ee828a9413299c3fb49d98d2e1e924dfc27105e51eae1f887aa932f18ec5c249638fa6258c5c0489f92da02ec44f498b9b862d9c440494182fa34d216cc2d91949237648b885919a22dcc64a843086eb0cc460e437386ea0dca448c679040520a602c8ad08fa30de45a785868d73248c10f85d88d530f742804187830e24821f0c25f12810bee47788dc83330e9c70d40cf89760baa037c9d9019e248417d8915019e248419589d90cf2000434b826507ba245c0378b3f1a921aa4076882907aa066435489d9019e248406082bb04ca0cac1ee800101da1a5c48a867900de2cfc41483d51aa20e7c1cd8b171a921f840d781c300fa0bf41f081ef145a1ae44c5802d063a0c5c4cb8bab1412029c05443e185761f420ccc0810332224438883e10e020c1c17782ad08d5224615d826512420f746b18e5685f7352448e4065923a24841ee82fb00c91aa633c80cf1242245434b82bb122e1aa40f7826505fa1f42354c7e110e622245ae41999482397a037c917019e24841ee8265122a0cac4ec8001035e26fc076813b07aa236468286a90e2222442978a4d00fa18dc47e866d033201bc6b84a4d93b2033c4908915122e26fc09d8a4c8d53248468289bf027603b452686970cf21f8443986a902761b843738001035e16bc31b8df116b618dc2d7826506560f741ea88d904a214746b8819896b710c429788fc937f0aec1328b5d1112358c505499d984626fa414c3c9029a089c5f44199922a123446785b90c6e09141658aad19061752067c91516b620a44ce8b6f122d01be28e80cf00de06641284b8384a22f325b7c27511122b245ae499d90522d6c5b780bb133a33ca0ccc4c30c6e06625b7c2751112245c16e8915176e2d7648d85b90c1d20a6414891b01ce24741098b5b04ca2eda414c5b901ce247410988cf16b627643f086790002099417d84e7122a0bcc244863709a201f4414878301d203c4581482996b201dc1a08e5f0d1a245c30788e5120a20a463088311066123426d824496b719e40e181af0e7a1bf432f8c2f123a0bec02c8e5296b3084c1808ada93b32464434891508ae146c31f876d122d1f3646787cc85b3276416c426184c234ca05cc63719c502d605c80b4966f0ebc68c47a58cb21e92594caad17792c46077891682d7) (ReplayFast.packedGroup 6 0xc3c0008e2086b3245448b8621123a0e1431b8cdc86430fcc5b74033922e21642d28b1101da188448a82df110a21f408e8507115a18dc53a803309921754190866314110d1e5888917124a03b43f68914867b0c8c539430f8c6e338453a42e981ae2494456819a84830d241a38e56844324943e98358811f035c49289171246023c18d821f180a096c5d88ba7097621ec120408f81ae245c4918a8f0d822c1c18987d908b2074c48a89251aaa30b4226845308ae2c6c69583c104ea050c63482fd118e2a7c1e18ca7077e1f4c19e840910b21ba4738836f064a10e43e582c117ca19645f0812b171a279c4e3830f166a266c1af808f0d6228746fb82210e1e0ba2204c0d7124a074c48b8923122a114c1e083c30286016417e8275123a084c4a7840918720a7421b8e3d1c1d102606b892508b2074c48b8b07185a245422b83c1151e0c4c58d86bb124634ac0a182fd0786329c1df833d123a2f2c5c686c10fb22a7c13a802113ce2cd40478c19105a061c43e8c691172351c3e98d550442370c57186d11ade095c4a08cfb1b92079c295433d80b20bf413a835b067a2e141138e20877f050c02c82fd04ea188448a85a50e460ebc1d181c712520dfc48e83bf0fb622143ee8ce114c10f0e492891509722f9443d43c1924a22b40cd43bf80b20dbc1928a6d03de0fbc1444241924a23bc120430f98d21b0400587d90aa2305c3e78c2d123a1ba451088b919ee24943e981631a1622b46aa86bb1b36279c59a8d811a8e31f46e18c39061e13fc27c8c4b137230d441a8c211b92271a1dec29d102d0dbe02c8e5106490d7e6e18cbd15c5090649288ad0b4a273a0e9c0d703a62494456835e83a7035c492891712462454229844d151e1b0458383130fb20de4283863700162d8c2f28a130b4a35541de80d7124a245c491891508a6113431086370b4a0ebc1b7837f123a0efc13a814305fa01641d1815706621f6c44287dd147a237c6708241042e18540e981ab00fa162a1dfc925115a066a1dec93d12561f4c467818704b6203c1a184891b56299c6538d2b18c223946348c390ce621ac3628863118e016463e84c7153e1e9c5b589a90a920ef44f4821317fe31921dec91d1b0220545e74157922e050c02c82fd10b2141c31088ad064a392c0f786591ba20a24120815715122eec66e858a87470d6c70d437f856e38a45de436f924a245c2298621115a169447785590a7a1cf44e7435f8fa638cc12d8ba71245066e0cd8924844728f45424187924a233c31140d781ae04d40c3422199ee31f44638db2830f245449180d7027a18dc1118187076a087c35c856f11be0cfc52641878446245431b892301ae04f4226845306fe24ac533818701d22c440788a750b36245c25d84b109923384283864914f229bc4378679123a1b2c20f85dd064219b433188591722218c43384170949061e48a837f0bca1b041b787d901ae002c5b18a13030e2654229844d044611641af83a3172e11f411043a384ca0bf409e863711ae36ac24c8a6f182636ec33e892b14ce248c1d18923148e09aa1d1c91d121a198c25288150e8e039c670842d157e016c2de85bf051e205c3f583bf1cd213121afc92b089a299c2f288f90a92265465386371a56248c09e845918fa09c41de827112561134533899508a618dc491813d08b222f41af80bb00de13b41d1435f88fa24741e0832b122e1884283834310b219043ea8a7919c210d42498c0d090229bc437813f152a12846e886ef1cea29741538673094a134c1af87150e9a075c661802d156d0ef663482fd118e0f0c6ab83bd1246291c13543bd923a1b8c6c088d9078a0ef45808dab121a19cc40a84088adf29d44b94417882e1fda262cb171bc10886110891c881309541af89ef1bd62fd21e1ca67079222b43e988cf18c235446c5835f07850f0648e8c1f122d0e8e6d6842c86ff245406b8995044618dc491813d06fe12641d18a75097624ac43780d119e50e8e49180d7152a24121bfc5e5151e1b0448a836f0fb2035c47c800b16c6284c0c38549089a30b41118ca70c6e34ac491813d18fa0dfc0ca8a75171a245c25d84c5177a2ac454f8be1123a305c6e586e9105a351c6108df7186a312c4328c89145628346598577125624b42dc864107810dfe49180d7152a24121b7cb0706250a4e46f8bff11e60cc473b4223922a248c14983b512ca035c12f836f1246088c2b7436f8bb2237c19f8c248527245431b80d7027a11342298995122e1fbc49e87bd06fe126463d88d70cfa29bc3ab82fd1b5617742f187630f4618dc46b8dab18f619f424c8757081229bc1a188711256299c283892312ca0dbc14983a707461fc42df8ace8f47247434c863d11ce3a2a1bfc91508a61fbc48b834310e231a4226893d1aae24ac2f286c1160e0c4c3ec80d711f2002c5b18a13030e152422b8b1b0d7630b449189651a5604f422c8c7d04be231c1bf834310e2223a1bfc91d182e20b46a388b9144a0bf473d87a106fe0f8c3d18ad9168a23ee5fd812a8f430cac4648be90f41223e4918a4704d521c62ce86fd08591fbe06b8915124625944828923027e050452047a39b36372c09d8b8c8f43236465046cb8d921b2c70146e39a56248c6ab88c91b0115be49186e3067e073a135c13f04d615ba149c25f11920a9414943c38786016414546299766))))) (q (q (q (ReplayFast.packedGroup 6 0x231c634825b174e366c4f38b351b0235540ccc3f31baa0cfc1a08aad1b6d054626d876a81e708cc4918201075e245c310891505f603cc5fe8b2901d20dfa079c91704660ee40cc80590a0e22b4310891505f6248c17e825b0402247442c847d11d623945b48521122a245c1dc82330c420bec12d892304020bf40cc805910b2141c19383a3179e03a40798783023a2ab42b0829b0b16054450045218a4212ec258890f0cd628f45d78157167610dc14d81ef148228040a982888a43247431088590a0e22b431b87990a42124c12288ad12561f4c6d087f288fb141c456860f10be12c40778521068f0d6c33441998466245c310891505f6248c1dc82fd04b62a7c2a18ca71a5618dc4638c69040216945c68c7d124233e41918b33160e11b43ec853506f22cd45398ba7123a305c1e1882d191222e45148c9f008e32cc42a85290466245c310891505f6096c4918347174e221c037819919c214644b54199924208cc1dc89170c42245417d825b12460d1c5d3806f07ba21fc100832314e6247417e86370b4a1e6453a8a89033228445a88059051607bc327847c8a5335542b9836b19fe32945aa8da71842372c1f88c550256366c6e38b1b120621a422b8bc112ee30ba23ec81d185d0d1e5c68233122e188448a82fb12460ee417e8a9f0a8608044908b0708da1f641bc8b350a6a33e46538d2b118e31a463e8a430c1e217c58d8a8f097612c40778a890d76018c4e0851100de372c1e1891d182e355442d8c89184222e45148c9f1b4e011c1a34259875e096443d8a63056d0f0e60b891d185a1ba46e243b9922e18844918201075e08cc48a863705f60ee45de837f01e633721dcc233122a245c1df891c840308cc2d28923119e245431b892b122e18841b582fb07862ef410984bb00f601dc66e860f14ea33f429f88eb11ca292449088ad04b6253c2688e2703a62ae44d082010772393a1e1c233122a245c1b5892b0c6e247423e848916d20f0c4918233122a245c48e83bf118e31f4634862105f6096c5d38c2d1256169431b8b8918822e3460b85e516c62a7c2a1800b14261f3c51088b9144a0bf423e8d55194e34ac4678b33160e11b43ec8379166a351c6e18c89193e32cc2bb89450f8a329467c8b550fa6055c6d382c1184204ac6e58d9b1b8e2c6c29b88690a5223721e1c921115a1f4c2838859030e26e47388baf11ca20c422684b109260f0a23ec9230466245448b86210b4a18dc2dc860f0c3223bc4448e0b00de2a2424985c104110efe1b583bf16d22d2220fc86b076a32821fec92101aa00443488947107108ce492827112462494119833707fa1282209c91d0f3a2dc2119c851122a16244908413122e188449289230b3218dc1a1825f083e104c23e830d124a097c48b858912420d0c48a86370b3224ac2838621124612e44b2861714be023c29f88ed11ce08cc48b8599122a18dc25c8a5f0c42185c29f89250b1224844918965011e0d0c2de423389921eec34e8e271ac2393c24986870d3e1f544358e450b3600a410c8bff0fe20f8c0f78ad90465166e15b8001124a250c492807700a1107e51c8bbd042612ec03d8077129e29d430c894309a2023c29f8be91c9e1f5433c868d083d08ce4ba823288fb245c2c489210686245431b85990a0e104c3108925124622f42cd8bbd04e2084c25d807b00ee253c53a8619128611f42688e3b0a7e2c4c727459b868618dc2cc86210c2e14fc43845898826248c492832b14e5104e4288c17123a245c6ab8b8d18fa2d8c2f28b07093a002c50987cf122a166c63488c70b7e34ac2ee89251246097c195852d1a86167448a86370b32248c2cd8925122e14b446c8b010b7e247448683fb04be34ac3748c2d118e31a44958b07093a002c60b8d0b1aae2e3455989650f761a642c48b1b0f421a1c591844d011e29544628cf90d761f6420945dd8992329c6c08a9f166a11b43ec83788993248442c85071246166431b892b12ca1eec3de869909ea023c343880b0dce1b943368a7b099222dc73945bf922e24944918599122a18dc51c86210c2e14fc29e84b90c2a25942df8923124a0ed41958d431c2e23ca2dfc921011e16f651c825f0d721e1c61280011c9d166e48b891d122a24944918c1f0656166c138852d1a86167673f8e7b023a383c1538a4a8b3724745b486370b32188425c86170f3a16743dd86990a7a10b43cb86570e021b9c3708e7d1b55162612f83dd18aa00640f3858906222f6a2c4c91d0d32097c595801903ce2d840958a6d135e1b8402a8c471cb115be4928aa7130913d647384f48827366c209452d924a097c464452b852e330a290c92110b214f429f8bae8a230e8433444ff8f06277227ccbc105790cce288833289a7381c12744c98a261622209cc7d13ce154459a8549144222e46a38dc3191228a42098c4b186a01046e644c7968a165447d44c58f5e18744984417910624fa15ec66d057a10c2209cc7d18e22834608435f985a266c1af44098c6e393a18dc31b0e890f0e71f841309ad0f061348894877f1c146d6436f984630d440f4359997a21121a3ccb310aa14845aa852c861f2de42f78b7685d30a7408e415785fa01645e7836e823b19ac03b8e748067035c49282e9011e248c48b83471622188408e83590066169458880ed122e188448a82df110a03c431b81570686) (q (ReplayFast.packedGroup 6 0x22740278637077e36ac40b86e1047e29b414d814308d611640c9811682871ddc38c81c081ab01f445f4051924600840768063124a0cac490808f067e0d041988051028609c40408bbd123a2edc641866b042e2454268892b02a50146491892500c6245c71b832b12420084076808f067e0d041988199122a12e431b895300a200840318923067e0d044a9832b1242141c31080ed011e0cc401c8bf9156a012413c814f08d6013c495849b09ae08141fa81d3149d01463dd8d610d3a189c309868709362a44116825f042a0fd409d80d51186249419f834112a618dc19589210a0e1664198825f061a01441fa88bd15b225d409d846b079e250c31688d9005236ac11b840704010856490850713720142100c3a70fe1014649085070c4224946c589a1130607bc6e88b870e6e01420e9c2a30519070610b86868333018c49189250656248448b83310042247442c89150332248c010867a8333132434c87bb028e2274492825f171e0f8c46141538d0e227406a814f1b6d0356490866d01aa14cc52788d9069503564908a670a0a19b2031c923004201f406a8bbd02a6018c48a891702ff23bc31085590a7e197206ac02100fa018c48b891d10b2054c45685070c4203540198a3b0cb205540acc36b0cba10b4335891509a2338431b8de882a700846ef414380fa1a92079c43308a62bcc21540d58042248c06a81c101da29aa06ac599004201f4031892301da074c0a188cf02b203540ac806302861f4c4568599124623bc4698e331a5e0f04037871301e6054c48e40d5977a19ac12d891d122a13445768637042e2e2406a40f3861a03ca0acc063028622b4010807d124634844e0891d1a5e1c4c3888153922e23c432e414d87360eac1ca414392462d0401040f380b228b2031c9230042018c0e080ed14d5037e1cf83eb062231b2031c143118e31a42f28b6301e61694010892100fa33e449180ed18fa018c48b80f306d6169447781590b72054a031cca713820e14335825b05fa30b448e8c17122a2a7c268831d062e2ccc5db86371256150c10b8225044e34ac5c4800b175a29f40688a131aa22c6c583839f07362a3c35d831300c61f645b58379135228644168d471172289402387c51aaa05345d580de82b324840ac80f30042248c33d863912423174477891706d6233c31085a508c6245431b8b69125615643dd8ca117121cf433688630f5e1a1c57b8e3f09260b945fb415994e624720a9c4bf0982092c5fb414381e6245c4918021028601f45de891d077e24520a4c3a1074e104a0a1c92101e61bfc47788b10b5229cc3f187e1123a30ac48a40f3804224845a0892281bf1b1c6a640d5921a1a1a020c1c7082900864918021075e08cc06a88ad0082247406f88ef06fe2ef419e821301d203c4714807701e622d206fc2331246245c48a8041123a00841d7885f01be03bc1bf40f383de085206fc5a509720962020c233122e035428388ad01e60084202892300820c841fe80de8083248c11980f30042035448b817f11de010417e825b00b2141c3e988ad080a0e8c19283fd03de0a240a98159150633ac50f40418a0e1f4c4568c1f028625a4020814882ff245c119891501aa1f4c4568923004203cc2d282fb00b20f0417e847c8293200c15a40d58042248c490832301e6035420283af033203a407884af02920e5c0bf8e2083330ebc4798225044e38820bfc691069e319a0a4c92301e2248407982251c41010619382fd04b60c8c5b3852f02922b6a010c0f3046616945c6892318fa342c48a8041122e1884695820111de2ef454f84bb00f601dc2a1890919fa2c6c49089ff0fb20bc40108201046623bc491819901e500866aa8033090223bc180821304b60bcc2688cb1185a248402c88c718d2058c3e98507115a33dc54f854300162ef425d8ca711ca23ac2fe824f127e26842f489b903de30642388b0708b605fc5478dc71882008423b44818c6e1862178c9230082080411988ef122e2ef403d807719fa2484178880e87730fbc1f4892e85e3245c4918233040223bc0208bbd00f601dc67e8921115a1f4c17885070976084c18088e511d6245431080f30b4a26fc138894309a2297456883a7106220cc1dc86190ace120c26d85c7006613521dcc27101de17f404784d31c4d08061008187122e08cc48a85b90c1d080602082011a6e2482100c9170466245442f853f0a7a188402085a5124622c401c8b7317ce16e4037821314be38547218c0d0902248428385c68083247448b853510b208cc28388ad122a2da41dc80f31246096c17e8041097212c4487822707e630245208437175d01061dc853504b608cc3e9891d122e055c1608915058e12946d180f3153e150c00582c50256141c45684891a56188460b85a5171a248c63e8909163627fc3f285510f9e08041dc80f3122e08cc48a853504b61f4c17e805912460d6c29487ed11de21ec02085470656331a100c9b9106220cc10085a511de118c43d8699098908061008a8f08cd129633986e1094914d61dc891501e6248c4908535097214a229ac23312420ee407989230a6a23bc2944535922e08cc30789148a530bf412d83f3017a2e4c52081e3143d148617e825b06560f746378b67029226fc7078a4b03c60a5c12a43b98466245448e83bf122d0bee15d8c1f100a34145ae4201994e) (ReplayFast.packedGroup 6 0x29cc48e420580b20b1c40b40e98b32248c0198921122a18dc102821f18a603c40748a7509762e62102c9170042235c2cc89151b7236ec24c892b006624841888321057208143df89230656352452e891d178221845b4831e840b249410283bf12390c8618880210066248417e825b05e601641de4311804224543df892b11ae16646dc8dbb0932248c0198217042624745b4889d06220c7e2f58afa86231efc33e892105fa096c18f877509520b1c188431f9242249473d8d5a8623016440b42039a0e2c1458b820285f708dc27842f9946e0a341bb8d0a84f333fc13c40ef81da03bc16f42f1985a288465e882c82ff247460b817e85d3090469184f113a208da172c7310e6e1c02171cc9b0a9d0b3e2b68a34856b15b468a428d90aa28d213cc8551a29099e6448a288017002c509425980161542123c5310aa109066aa8a0e847f355432942379aaa222a11acd57141d08ce6ab8652845b355c445422180b627f210ac8ef1249083e20b8914841b25e417442079512245a102cbe3004108065ad892483830be4492418780262c0a0c1c01708510106201804082af1444491415586560dd20a7c9971229050e21384208267098c10741178c2e246a030c13300c102fe521891a811f04fc05f407f811e01fa075c00d041903560dc8246819f262c1af408f86261e9a031c1ab0a9500ce019892280a322e45134049860e0c044ad4033804201240318051006600e448b4051865624942d28cba8067018c0108033124a169465d403380920cfc1a08aad00c6245c60f891d177a245c28386210042012433e8033122a1efc03182b9117a0cc437986fd09722a2406a8021122a018c15c80490dfa2a243798c1f123a084c18085070c4200cc19f8341155a1efc45e833100a20e9c0678a89122a12e433e85a10b46060c351843d01d611a404789a0819f0704067827d0296013448940cf923a19f419f833112861e0c2198029155610b411b86d50a1a033a06ac97d040e149c07581c10b42060a067c6f115e1023e016823480c70084031821f011e012419f834104ca3094031408f924a08845df82751741018e17e804900a20084047806306560cb41978d4504422ab45df827505d5018e047891700920084067803300c5033e019808f0042245417e80d5044209d4067864c80c724545b488590a0e19f419880d70286245433e88590a0e0bf4198833f068209940678a1f09ea27d40318059022d050e4928c390bd21ff41d440eb8cfa24543df87fb059e299a031c9150f7e20dc031862e81ab0994024833f068224745ac80d50041023e024822701d627cc133808e81d7012402880210066245c109891d10b224543df8507042e1884198868701d60d0455384dc81d7249411083250f4a1c3c6d740cf8972033a06bc7bf0e91012606b89150042245c310850702aa012445e82b900721efc53c867d12d222ec4b580330ffa1d22024c0d7122e1884283815510b22454028802105fa050c02488ad0fa601640758051028601240108bbf0a4103ae61c82210372070c29e871f04ea2eec019835b14ba085c10f8d6d0ffa206c3fb86ab01d5050e06b89170c42141c0aa802102860bf406b89170a0e216402883b704ca28ec0f788288287249461c82210fa62efc21b827505d2055a06bc021123a053c5f180d70b4a014409e8df481af00840a788bd122a24743df89170c42141c06b81c10426050c0288d49122e141c31082b9117a2c4c54481870a4d070648a8483091e171416582e2830f04d43e98df4829f247410989150042245c31085070286053c49285a5115a29cc11086430fa61c3c38682750c221fcc2068a89129e23ac47288311066159c26884db091e00cc171414f923a0c041328051076e084c48b81430a0e053c51d81ef1051053e132830100b228b20a1c3a714b903ae3df86da811f09044f94051811e0084028821f122a18dc019818702860802028c08f0b32008446b818701ae398c48a80eb0c9a24ac6dc84bb00a239e4679408f922a18dc01088d7011e0bf40a7821f0066080411081c104ea0c7c179414f85fa008446b8599122a36e46dd892b011e1efc12d80330c9a12ec25a826d1946053c61c420185fa099467982f309760c7a0e9c8d718262b2a0e0c925097612c425a8c0f147a0ad20ccc33111bd053e48e891710b2141c310802101ae18dc3968207029e181c26c408f8f0e008448a80eb12ca023a0bfcc211b4e31c20acc4b90c6e297a0a9c7b50d322c3a0a7c9170886157a0a1c7b701d5045e48f87f281d7245425c84a281ab245425c864c80c7245420c86eb091e0b8a028c93909cd012649282650d510086491802100c6012448a891701aa24745e5863700a1035603e832312420cdc492833906760cc4192866701aa0c8c4908337124a0cc4456850713721694401868481ab19ac12d81571c1e0a6c4a88a4080a3188419b89250b4a23bc270887514c5012602880630662248c01089170092248401980d5122e0124490805102fe245206acbcb00fa247448a83250cb22da40ac404980c6248c06a802100fa0cb402480ea81ab248c01080df00c60cbc196807d122e01442d2833101da233c06a8051122e0dac03189230656188419888ef18161c4c388824b1512322c48a40d581aa0e14707866b04b60bf448e8217070e290448a84d1063a))) (q (q (ReplayFast.packedGroup 6 0x2a7c141cb4f160e0c4c5ab891700fe13bc69a8bd9169e286c69a8b21098d015e12d83f100ae0a0c21742918b5e278213ec55b118e0b8a13dc51907fd088e5a7846d16ae13bc03f8a1b1a6a04b44d5421d8b861eaa108c1b90b662fda102c46508f506a648c80ef0351078645582228353033423941a786de31c20a3c91910d227aa089ca3d113d03d668082b502c60b3c17440819a020ad2030c0f517da0204030403d985a0d6401e4107923215d448a40fb82c60a32079c3370f0903be33c868110d21f32075c9190a3621a422b863f0ed9038602a82c50521035e02c8b3c818308dc27840a9835227b2019cb2b165a04b409581270065021e37980d6807700ec48b404f89a21eec335404580b2174a01dc021123602a448e80eb0076169c60f403b8042246c49180ef00760cfc1a089530356067a01dc9150042246c49180ed01de2a5c26181470226167c53880a9123a03ac55d893b043a0e9c01d89211ce2141c3e98003167607bc1f18cd3011e26ba01dc92301da24ec0de81c504be05341ee80df175603cc0d38309010e2b6418c835d051e013c3af80c114062f6c070810701f600ec02241a784be248c076814d07ba037c20d41138042246c49180ed01de03ac1da81a70042246c49180ed01d603bc10e81130682334a0d3c5d9157a0cfc669411384be2b0a077c0210276246a075c0a9123a008448d892301da03ac60f832b01de2a5c0e281bd03c231746f58113073e09c40d341e18042246c49180ed01de2a5c26180a9123a03ac60f832b028e2454102859f171229c46bc87bb0f3a0782102c0211236248c054891d01d62d0460f41e1913a2c12089c07d04e237ea077c0210276246a075c0a9123a00844918147123603b448a825f01d62edc34c87bb113a044c54b84c301de233c2cf8c2f036236aa077c0211236248c08980ee836321ac1494113804204ec48d4105853a0a3a075c0a9123a00844918147123603b448a821701d62a5c26181e1119e167c5c48a71121a06c43dd889d1bc21a1c43184530226008448d892301da2a5c26186890152247423181470b3e233c0de81c504be245419583dd01be2eac0a681a7010e0c2420d845d102e07bc57b805b0bae16dc28c810483632454010891b124603b454b84c3028e167c53881bd038a097c054891d159201f45858317033e06c4079811283c3008448d892301d603ba089c92110b239c2079c9230656069a077c0ef067e0d044a981e081df097c0108ac3123503ae010813b123502a60108923123602a4075820b1576250c03a8dd68153008448d892301da081454b84c301de2f2c0a389150152233c2cf8b8914e203cc45881130426248a089ce431492227c089833f0682334a089c8e31242008448d892301da2a5c26186890f7638ec5f485e902261e3c0eb41138fa6233c3dd80211236373c630844d03561a1c0cf84bd132103ce48a80211236248c0768205152e130c0a380a90b3e29c45c481bd038a03cc12f892302260f740f680df0756106a079c92104f6248c03788cf179603bc13e892312e2084410c8bcb01da21ac6a88e451286254c21a84751bfa03ca13ec7d3042e233c3dd8dcf18c211343438ae11322126c25e8acd11b6317a13dc27b067e0d044a981ab033d09ee49087d3061a097c71d847f03de20a2054c0211236248c076820501520cfc1a08cd2815309c4010891b124609ec0768205152e071412a81bd071e0e941e583f701520c2c03e8bb484f7084c491425592460e747124205804204ec48d4203800a2b120fac6310c95035e46b80d683c300845e941d985460a3a079c7bb159a03cc21641d7906620c40a58e2683a7021c184829082ab12ac2184153960e0c4a0a5c48d1885051e48d8147129903be49180ed13b5035e33e87b50921019652082f480670b4c16b892e8043019401080d70de603bc019891681df24944778d3e806700cc49080d700ca248c48a8d0500720cac01087b70b3218dc4b28c5d1a9224743ce867d1256304c1014065922e248c0a589150c4201942d280d711de03bc0198c531241052e0108065119a035c48a84b90b4a1c24477803312420bf433e81d9029618f40a9861d12b207d424a870b04b608120a9c0210066035c032814b122a12e438488ef078e1e6c231869903b219f43db82fd091223342d289211d16109c4528153182a099424a82050e15054e38484630f5e1d2c454414b8e1223bc49085a507ca24740f6830d124605541d082131862015414441139c8a18a2074cb0708d901960198921124a0f7431080d70042099448a84b9124635141958d5b00ca24ac2d883d311ae259431b89a71b72107c15b8c531bc6054c0898453032618f430c86990efe17f40e9870103de0a9412a40d7922e2454010831f0572248c01989210cfa035c37d814b0b4a23344588ad514e60c4448e8681057630ec69c80e88297035c138892481d32da413d827d12461efc31082b9126a2a2421b864714822ab447987710436078206bc02112460c7c48a82b901d200cc49080d70b4a233437b88b115aa0c443408d051875035e0108923063e00e433e8621122a0ae40748033124224941958d490a0224746fa88070ade052c4a78a5d05560e9c1ab81d719862b6c72f8aad0f060c0c06b8459004a00b439d8a8903c10c7e019892301d214a4490431196d2) (ReplayFast.packedGroup 6 0x357c1ee418990b22dec71d41618b0e0dba08bc8cf1135024649288ab17ce32fa044c923091e23bc2d788cf022e022402c803b0356127c6004089822e02240488919122e16bc477868b0c6a2acc52f8d7700b212fc0db8a3d02c1045e0448091123218d42d788cf00b223bc24f87e10fc61f4c62d8921016e031474489170a162a84097815b031226ea072c1b701c9022647788cf0b5e21744918091123218d422d8059078e02240d58aa91802384c0978137032a04e4388871313f615141da873d049610cc63581991242247421f81ed06ae146c4dd8bff04a206242188a6705d2056a044c0911232022429b8916811316bc477809112321a2c1e38059119e217431a8117036e0224709873d0a2a27c4063815b0d42340a0f6ccc903d90ed64678515076a27c2044ce35118101c6044807102b5066602c8c0115522c745d1896d0cdd0246048891482c324841f88c008123024410f8922812316bc0108059092223bc467849f0332245c2d7863711de12e405b81610122300446781591b0606546678193027204dc5d189f90e221c4c54484a701aa14641da44a7934a10cc215866f123a24cc29c845910110ed60638d3c8333248c1da82910331127e1f88e3110b905860bb8161025e119c48b449590660552248c923091f096c5d340b7836e06ac30a4091812202da241cb1d1031047e58e8c37085503964bf89168047344c48d401f8046007c08f80e489030bf4144447f83c6282a19ec07d007606ac02c82fd04b619ac5e7847d0eee0a6c19e40b7816e056a187c30f192511f609b8d6488ef0c3c5908b0488e30894633446f96d22472235ca8f094d009e11380f1004d11a614183eb03ce0292233c91b11de0562228c2090859035e1898ad71b1a2d3c22886ba8017002c12c85e5169e11e202bc0d700ad118e48d88e50c4a25fa1c4c3890eed11460108b1884170d7c571820b182d025e0d5804d012d01165548044887b0bf4414412980b206d41f78160824304a409040218076008448d4429865629da1dbcd4f076d0f1e01d891b0042245448c8e8916710ef601883c7077903260648392884f246c31d8e8912a910860678d5f1b850ede1198b31076e08b4278441b9b26094e1e982531b21018e03e8062820f246448a863b020d105e574891c877f245422b804f1b7e1b5a1ddc2170d321dda01dc03b122e03ac48a43ad912e1a1413a8aec86f7105c491415589b6055202dc05b01b901d6491807500f213ea16ac49911a22bea051c1630061028622186be80e721a46f640559a3634744c3884906f6015416280a300e6028449740c1982e247461686e90181028e02a82d5014507b60f6892284cf342c0b183be81832d1c06041ed875a3272051c0a300e5030663e8a5704ce0304659835883a731f44638d8e8183011c06041b188ce0eea0d1c05908360fa40e940df953e2c1c6e38aff077500ee01d8be5124500ee48a892300760bf403e89c10eee2f2c3358217123a2c2c0d8403b924600ec0d1892101be03b44928021084207b403e825b14e6084c1988d1704aa38cc18e83f5116202a420d44218076068c4908915123a169c3dd8699113a06c603e803b124a233c2cf892301da008465a8ce71bae04dc6178dab148206c21ddca9f122a365c1dd89b08643249429c890306410486090842e883f0e843d4845088330b1c2544417865632da060cd4f051a0302188c8c718fa295c1ac8cb30aee36441884415924a2f9c5c5405d985a266c02e40838746321457a80471952020c17dc27905f50c466428ca908290306018823f01810bee20a82fb1a160ddc18842fb859e0bea20accad146e0904278823707fb00c41de83fd16610bee120803105f5103669a86b707d5081664c82050859101e19887d31585101665984039a9e00c21fec16319f10fde58d86bb07d72e6c4a085e710010f9637b849115f50f0657a830b0ec20f0202ecc2d00ba0e7c1eeccbd168d0e5e6168d93072d0f4e4ce8c1a834f30b40d343c786ee342c598439794ae32f41cb4387870e32f41c743c198d23642148cb1101da0a421dfccb30aee28cc11a83bf09e10ede68f83b6877f353c018822c84e7148c29d8c23093d012e139813900950a4648d88ef052108464928167042103be0d781bb01dd061e0068186877b34942f643b79a4a18ca11fcd23047d08ce69182328063348c2f6402f806200ba1d4cc23108108d66958234848334ac12042679bee099a1d1c8b904cd0e7e6fb8a2480bb0174512439d9bee289a1cbc72110c90e3e3908c72870f312c639437f93a600f20ebc1d71229052e0a5891486f30dfc49141e183c224920a6c14d124505660ac891a830700440c143758a920bc21b7cb3507be0bc203fcb0700fd0dae4ec885286bb249438687db0be50d6e58384a686b331f44638af486af21ac1da8578869731f42f04325924a0c94449433d92a2290219dc925119a1f4c45586f70be50ce633986ac81eb34ac07a4337842e243a192c9cd11310c8674289248347249445681a2863f146c434857c863331f44638b528623058c490430b918e31da184c40912290ba633181f285c717bc59742d7906e2db2169c6350a3621a41ff42b9969e2c1c5b187d7122e1af4253400791fe001c41f40418766010215ac0c3026e280a130c2611ad10aae490832306cd0a96226846e8527)) (q (ReplayFast.packedGroup 6 0x23ac472860501da2cac59689170b2e164403581ab0f6624c423080db042e08941138075945e040407e8395074e01d207ec48d0be2335a06dc06700f223bc03e8b2d1656049c0968abd076606b203cc0db001e01e206dc0ed00f2005c689407981da0054595807d148206740808abc80eb245c2ca8b2d1656163448e896f098e19b418380530b1626da035c067165609544918bcb00d624845a0891711de27dc00a891900ea09540358921122e27dc48c806712462f2c5a088ef043201e203ac9f3056e32e407e82b480d7248c5e5825500ce006c49288ef00d6003c00b8d1280d7006c49280670356248c5e588ef04aa00543168267119e2cac59689170b2e165403c8df3122a1f4c093812d0b22272447488e303ce006415484bd00ea098409e8877034201ac08081c5056e0e445ff80db01b20e943dd81a3178a2a040a5877303ae2382130c8970ad20fd402c8260855324943e9819d1b7a040444b8569056e0fd402c80db1ad1099e48c89f7122d0056009801484ab248c07fc0ed1ba6246203ccb2b00f2112407f819c849706ac033801b00fa21b4492406780ce24644fb8916848733bc07185ac839304ec0e4892483db28f44c741c9827a233c19241b191422492033c067124506b63bb82ed1af906663df867080cf0bf400c806703ce1a3c02c8199124a06b409e88cf093e096c14741ad80ce016400c81e70d1e066449280ed04b60a3c40b83f512421f4c08b8cb483330f8c12f828e821f24843e9882680cf03b448b8b2b0356019c00d807d124a233c0cc8275138a2a1c0878331122a06b400d8925123a1c145b48680835b1d046eb8c7f020204dc0d64199803624945f288cf00fa03b40a681c9044e084c112891d1a2624540d885af03310726076807d17ca006c0a68331124a233c0d58b2b11be1094080891d034206744e78199122906b65208abc83332494451891709e61f84108859116d2338424487790ece2d441048a650ff2204c39487330d2a2b12033c1990036019a0ccc01b1249019e0e481ad16561bfc0d580ed00fa31fc66f80670332040471583311b6907263dd8914835b245c2c88b2b165a165c0d6813d0dfe233c1928921027204dc0d580ed00fa1d04520810111e506b609e86ff119e0c9449088991146229c0d68139026e03b462e8cb9123a1eb459284c1097e08020d8c5af119e2262087c10f12d9053649288cf0299019e0338914829b224c0cc8dbc821f045c6de40d780422d3c54f89ff15ae037c40040c9922a11343dd899909ca090a059c91d10b2104a04cc8011a6a0c3c3eb4015801a00546f94097922a1eec366824d0b6d01ae2618637152d019e25e84b917a5016e48c8869122a115c31d86271539011632f882880870a3c59e806b0ac500be54f89ff15ae150c23c8587122a26a44158c271b0a00a654f81b08037248c01d813b035601f400d826507c60bf46b380591552090c21e8067140d00765778e828037245c00d80eb1229006e17e8271035601f409d8cdf038a06f4076801b04262a1c00e807d04e2084c6f78315035604ec66f81bd01da2c9c1d08683073100760f68920803709c40d5807d0276337c0e281bd01da3a0c48a891d06de032448e891710b224547418b6900fa0eec09d827106de1c645f281ab19be07140de80ed005209541a1805b1bf60bac1138225013201f4138891503563a0c48e83bb122e2da442c834300b60bbc1758dfb02760dbc66f814d0936245c48e8667122a01f413887191d06095409d8ca705d60bbc113822505520a6c15882ad19222c9c00d838307ce16e427984890089006e0968be516c601f409d8271122a1c6448b891d044e2c9c58380d718fa0eac08781ab19be06f4076801b007604ec5938cf71d0600e46168915123a2da433386e9182e09c45f28b6301da00a45478a9f0a862d3c23c8259003a00145b28e19143228844d48d47073e00bc22b8b1b01be31345a38a5715ea010c1c589ee80871824133402f97ca3a0c1a1802904aa04ec2668309099e180c2dc87d514de0f3c3b784448037006c1c589ee803712841e78bf306620fd40268717012e288c59e8043005e02cc00d414d855a1b1c1ed8c6d07060f5204cc5931286053448a83db04ee0f445e285b90b5e02620a6c92f03923992064c921065609dc0648dfb029a24ba0e4c343007216e42d7806f029a22342164099891a2a04537405b88aa1bf4232805b08a101160eb8c488053245c0228915089a09c412581ab00fa04ec66f81c5037a03b474181cd039609541ab84b90d3a1eec309849b19da164c0e483a705d20ed4138830104262ed404c81ed0052248459386831a4d0ed648e80c90e7d0726138807d04960d5c0e581ab0276337c0e281bd01da0724209821303da3524490404584e200ec0d5807d07c60bf4022435784e206ac03e813b0496337c0de80ed0392072c5e58dfb123a19b4221836f06ae06ac03e813b19be07140de80ed074e21641748921125e0cac0a64357936e085c1dd8307060a1acc45986671201092e48c83570496245a1abc91504aa112c48b4255827606ac03e891509860d5c66f891883db0c047418def03da2b9c4af83d883db09540f6436f95ce0e2c1ec4357898618ec34942e987b60c14636424b97de14dc50b41ed925e259c6194199924a233c7094117822e24920cacdc31102) (ReplayFast.packedGroup 6 0xae42ad837f14ae0d641c38541190a28cc13e88d5076d036e0a48a5c8053249404980b30656128446c80b1026a2a54032879d0d323a0c02289170dfa216433383431c86256c327842d040a00a42898b51122902ce48a8925016204d4741891712420d0c032866710b21bf40a08a95027a1e7401c8699012601143de8b690f7618dc44e8911085a081453388e7092629bc05787010d7e1a1c22c8a470a4a250c46c8b51163e3784717880d0aba07c2058c065124a0e4c490891710b21bf40498e83008a0d0c05083e3079a0cc44e180b116d22452058c92501260f341a0833f072624847418045122e10b41028435016633145f58a47122a134422c84088143248448b83430cce216437e879d0d32084c113895b0c9e1c0421682050dc210d42188cc50a0623d2032c093124a0bf41f18059051e0194428892507c6016404982fd051e10f40f786991d06006c0228917027a2a5409f89150f7a2da43dd81590c6e1dfc47380a111b20f1414c8a5d0dbe08bc5568701000211fc05789210baa0d0c5a140a1924a3a0c17e89150c6e2da41f18059051e0b1c21e81ef17ae14b4250801101e224841988c250ee2039c1a184a504fe2274216843105660822032cac110960cfc1a082a305322ab423a8064810f024c49287b50cfa040404989251d0602844928e83008a245c01c867d0f6a04f409a8a95010e036c05884a9122902861c980a1109a0f8a050c917124221642238045109e1e7434c80db010e326430085f706a60282080c2fd07c6016414782c70952245206dc08711ae1e7434c8917124202846dc89148143216433680a10c8902c609e88d7065619f43da8699109e1d743ac88e711da3a2c52e861f0c5605240f8851307622a2c7178824812709c4492404581b604f402280930b5e0e4a049c0db027a32d425e8bd316222ce448a40459242036c3c687930126249400d891b0982326417e82650dea0112049c91701b60bf42d7891b035616cc4908781097a041c06d859f00b216bc09e8cb512362a6400d81ab119e09243c68795122a12dc0808a3d03da26cc69480b107ea241c0498d2c820f24742a588590d661964566891481b7036c3ca8917119e249400d81591229040625e84b9123606ac5f840e58356039207fc37b074224942e8889281b71e543c680db1126249448a84b3096e1a0207ec8ab0225036e00d891b09722452036c3f50b5a036403640c1922a115c3dd8c8f0da60fe44c8409f85fa249403b859314a20ab417a402780f6009a03cc13700b20c3472e8b1d12a62f7203ac1ab08fe120a035c0091245014e48e86e9185a305c63e8d47073e231a014cb05122d002637f807d04ea014c57640078dfe09d44a78a87174e1c14381806b04ea1bfc543891d174e01f44a7800700fa06ac69d85af119e24540768ce709a2115c4c088f302460ce448b4007963606ac48a80ed19ce34ec18e8777060a37ec479886b075e0eac4d58917182e30b45b186f700762d3c00a8a9f0a86395456b84790b0e26a46a388cf09a21c1438185af0d9a342c004891d0dd2096450c8a210dfe0c7448a8ca7017613cc5b4868117ce122c47e8519068634443068bad07fe208c67c8dc9151e1b240148999189a138c00380c080d724642a2891910d2247448a89190c7615c40358517178101ae48a89190c76134448e823b020d019e6148b6917cd014e02480ed16222ce448a40498dfe089c1128b1d035601f40d284c3004609d4543891d122a233c2d7891716d22f9c21b85190592290200ac015123227dc48b4015802a01d4029833100ce2cac00d807d124a23bc4918c7f1bae03b4467813d026e29040ce8685020222ac480401580ce005448a807d19ce03fc4914015802a04f43028c7e802b005407f8922802b006c492807d00ea014c1988b2b119e027c63f8015033a04dc08080db013e31fc09b801b124a005403a8705165601f40ce8101122e01ac48e892300f229045f38bc111e61ddc024892081b7225c45589211326248a04fc01b124a019c03e88cf122a01d40298331122e2cac2c8806b123a2394475892316d2036c0c98101013e225c13a8be7086e30a447980d31481036e0d5807d1246069409b813914821ddc17e40d3809a2a4a04fcb2b165a165c48e88ab1146248449889890ece23cc3d98151042e321a03cc923026e04e4520801b124a06ac03e8a8d119e01d40298331122e1654035891d185223cc194886b04f501d603c82fd00fa1ddc03c8923044a089c03a8a2e80f3248c00d8925119e01f4035891d0356152c076805900a60cc459580670efe1e4412588ef027a04dc09c819d0d0a290408083f5180e3a04240407585fa01f402c812d03ce0064335825b0d1e0c5c14783e907de1b1a029c92300a6006c492405380ce01e430685ff0c0a2cac59689170b2e16542c6806b123a06ac47788e511d601f4467805305fa152c48a804f067a1ddc1dd8921044a089c0698a2f01fa052a029c91500f2019c03e88eb11ca03b403581ab0342014c2308075044e036a03acb2b00ce01e4467807d0c0a03b403581ab08c2036c10b822500e9014e5958b2d122e165c2c8891d126226243b38053123a16443b38b2b165a245c2cb8989126216342ab8e690846321c0aa876a80a705442638ac500a619843b486b3140a00b4274809e8343019c03c88cf00fa)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c163807500f201dc4a1843d03de013448a8071016e18dc2d788cf123a02ec132807500f201dc4a180ab003a10f40f7805907c60bf4147801b009a245403880b70c6e16bc4678225152a29043c187e707aa10dc047868f122e01bc0018a5f16d221e444488fd085a08240b9824d1ae2043c21840bb929e134414c83d501b603dc0e780010fa6129404980bb158e0b5c1d78af917a221e40cb40bb923a245431b8431113a113434d8e4f0a3229fc48b4093922a123454085d480f3099403a805907c6007417e828f19e60bbc54a829905360f5403c8942809b16e405b401d803a22ac07b80e6803b040405d80b70b5e245405588cf009a0cac2dc88d30fa629cc48e801d00de199c06d80f305ae245c1a18b69085a11ec10487310e56024c5ca410181ce03de49080b70b5e245409d80db08ce245a073c0ab000a02dc0558921122e00e403783e107f60cac12f8bab01e616e402c80bb07c6245403886370b5e233c00d8d490c1e24744438b6911fa039c48e8021122e016431b847b0412124c33685d505ca061410b894f1d1a2972073c207085a1e640c58ba481b7097c03a805905fa0cac1f18141027e2a540e78e750193292c0f1829705290136055804d027e05041e4825f07c6245405b86370b72258c46987d311d6239417e8a9500b201d473a8a5d09a20e9c0eb87f503de14ac14a404d8176245405b86370b5e16e44b188d3009a23ac47281b700361e6451c806f122e2a2423d820909261cdc1228da11891013612f80ab00420f8c05b85b911a61f4c02c807502ba031c06483a701b6084c48e804d122d036e0c3894314b9032646987d30e8625f448e80870426356205bc01b123502d633a81fc8167246c4318867192e24c431587988127247442c8092815702ac00d891a8157245400d85af123202ac0378427147102ae0388097819a025a054c3271559027e48c850f0699025e48c890308e5024e22186b2810f245424489630c6e23940eb407980ee249a03ac00f002201d2038c26500e20fcc6ea8e09067e0d0403ac227143d01c600d891b0b7223bc48b83f305fa0f8c7048071122a10cc03780050f8e246429b89e280e3087c13883f318ea39b43ef40439802010a032c91b0b5e18d4285406385960912026c92110b21d0a025c41715d50036006801300ee1922016c91919b214dc48b401f9232245422b863f0b561db428a86a2800b00a448b8915000a006c74185af08cd0016014891505220014467801f123632d409e802d0f162e2c12d81370272290409e807d05fa101c1d683f500f2249447788e311d227243ca80c91142273443b8d6b00fa07bc48e8699124606ac16888cf122a1eec0768ce717a6375c09b804b075e29044798bff147e1b94057814b0bae19b41a283510fe1012e07689150356339c0f7891d0d32233c16b865f012e19b46308a3f10d629045ff402d803e246c0148915052232d400288cf039209d417e840703921bfc3c4877b04ea04dc09c8a41027a01f448b83ad10ba35ac03c81ef123a216403186b4803f00a448a8005119e011448b85af11de18dc2338325016e01f43c487110e260bf402c8a8901ba0d0c6c440058052245c0028be5123616bc2338914800b2484032891504b61eec014829104ee011448b800511de238c474877f0f22246c63f85a700fa04f409b813919ce02a40ce8a41065237bc479886b11660434230801f086603dc01288fd123a00b45a5877d0295007e48d8c7f02720ca409b8a4100fa00a414881ab19ce04f446789171be627cc000847f1cde38ec04b80db123a144c47e88cb088202bc4db40058f7600a4148802104ee233c02289170c1e06ac03e8ce7010e007c0068dd702720134706804b154628bc2d781650936116422b844d037a279412285d50a3a0b8c0c6818f000a02ac0388045122e183c03e82db0e2d01c66f786c71166048408c401f80520084022801f0426089c520891d018638ac03a401f810e01f401081ab04ee00a40228def003e1abc1d086ff0ba2053200fc91d1c56282c17e805907e21b7c0f58b33051e047c18e82c3004e10bc0628071016a056c00f818116fa0fb2043c07d00520114112832d08fe317437f8b25029a24741d085d080cb00a448b801b1d0616bc233891480532494014891d042602cc4928e83012600a448e8213122a021c49281af0dfa10f4032865e810f245c3dd80450686027c04380b08167390c49040b189420c0449283e300b2399409981df053e0a52050c92504d62b0204fc9151d0618dc19f8341155a021c4a184350b26339455140878866291c22c83088053024c4928e83122e00a404380290f16249400d8917072604f40ac8914810f248448a8b6900ca24940228227044a0b6c1738a9517ae39941f18059128602840ec859280cb1e2c492801b008a245c17e83e300b2027c1a1863702b211946c18a53051e331414c807b0dbd00a601086091a161a643748093124a006c5c68e83160e12745a7847904b2011448b808718fa019401c879d185a02c409e8135152a2d8c059827706560f5c25088d907f600a467c89150f7a2da43dd8637113a24447218a5d08ee239c60b839b1c321f3c6a98b351442014c6a380e70f7623643ce847b091a09445378519146210b432b814281cf231464380db0a26175c0578687151e115c58d8a9f04e6) (ReplayFast.packedGroup 6 0x360148271001a04740148271001a253c1138012801b09c40068123067e0d040148e0f001a089c0a1400d805209c403a8021053232441578c7d08022d8c46c80b10dd200a451c8c2d001a305c00d8b8d169e2a7c2a18479048e1f3c510891509a206446858271009a329c741801d039e02c40148a3909a23a0c46c8401027a00041578191001a1ba40268ca700362e3406d813e803b016c4908cf702c62a3c0a486971b521f5458d82d701ae00bc5a3805d1a8e295c1ac8047196628cc6a780310039052664c813e8127245431b809309621b3206dc02901b504fe48a863716c630b460b8021169e2a7c2a18479048e1f3c5108d0b124233dc0b18343085a0c24547849308ae2c7c58d802f01ae351c0298195008e0d64050ca330291012620181c4801b02c40148e8304260c040068271129e0bac03d8943024602840f28049027e0a9c661822f14b902c6014891d04260c04006827105d601ec4a180b0809b013448a423b81a2342a0efcad708190136741804d16d2245a026c433005224740068943009a077c058419594ae06545a38c69007230b20a4c4050389004e009826507c604fc0a441d180620712021c043051506f665787bf03a1007600e81bd047d071600e81c5048107260eb81c884470084111423980b2090c492423787c6127c49241fd84d207f211ac26f08e108ce01d847c845b0f041ac41e9820e07a2114c03b0669087612981a68433106c0d340bf807602fa108c0eb122d081622984b50c9907c61808059043905563df867d039a113422181f10e920a94431815483fb07bc38d894883e7113c4bb41f184721ec449b41ed8c7e2b9467341eb951e01fa00ec01d09e1077e09f864683b324640108b4f0fd1007611b801d0459013600e804c80b7007402d4049803a0122003c0071249025e04b8924821f043c492406b80d62492033c067124902260448924814300740504029803a00a2032c065124903f607e89248163007405841d7919e24920eac4631249074616a892483930f9449241c5803a08d20dec01d046506b61b58924834b37fc49240ef81de24920d1c9d9124906860f98924833b35ac49241978eaa24920c9cccd1249064600e8608831f0644492418d891224920c5c38d1249061620889248303103c49240d581aa24920b9c4f31249057666e892482b30aec49241519aee24920a7ccef124905364088924829734444924149803a33120a3cc491249050e00e8bd682832f9c492413b8c1e249209ccbc3124904de5e68924826b2964492413394922492091c01d094104862768924823f20ec492411992062492089c775124904363868924820f1f8449241019146249207fc705124903de387892481e716ec49240e7938a2492069c703124903363e98924816f2394492408f91d62492042c9b5124901ce3f18924809b24941098301009a01cc014800d05d601ec4a18ac080e7245c075891480b710a4492404d84e22492024c92504e2012448c892500520034109830105d601ec4a18ac080930124492801b123633d4109830104e217d433f83cb122a236431d84570a362ce4434831f16a2001417582f3072612ec2688921029e093c11488431bb1012649282130602006c48d833f06822ab43bb8005122a01cc31d8457028e245a004c54d0af9001e491800900920134042891509721f0c48e83010f76001c5f2891910d2115c33d805b0dda08f2003c915001200744fc83310092013400382110b5e021400289190a6e0c84481891d083e0802042c049009a001c03e8009003a16bc73580851796247415d85af00920134003807d00121ddc18380b717ca2454434891d0a6e033431d897b16d2115c670808f0af6186c256866d0aaa154c3a740b797962474004801d122a240c5b48200810b24640768be5119e27e410880ff11e60cc43f0891d075e38ec3bb8307122a18dc5b48ce1085a23f45a88a65041219b43fc88130e661ca46bf86b2809b00244b189208093002402489631241012648a8213123a0aec5b487c7001200744fc87e30fc2338401d81ab044a084c113891d16d208045f38d5d016d002600e81ab136a23bc30685fb0bfe182c4918009123200840768cdd17ca013443588cf00920d0c20a8bbd08de2452024c92111e608941098227123a2c7415d891516d2021448c80ed009102160428227086e290425780d2810b10b45a880b7101a042a026c5fb0c1617fc66e8915009e248c47780850bf6182c2ff8cdd001224645de891d17ca24545b488cf0c1a26d403182bb01ce233c0ea8513009a1f8c58640e79bc20eec17e40b7886a124c110811e81570d0c20a400991de02dc18385fb0c1617fc66e8923010a02ac30689b50eee2ef410b8227123a0aec004843b10d2245422b80bb057a093c5328719085a10dc25740bb83a2075419940b791de17ec30585ff19ba06ac491808510d2183417e83850eee247410b89150a96108c1df845703a20cca055c869089e25da047c0cd13a90216491867a80f312ec042891a80c7245424680630ba9007600e892280e318dc24985d4809b245431b842d1c9e2d442268c56803b00740268a38803b013400e406f8c6e16bc4678489154a1a1a026c00501550076132807500f201dc4a1805907c6007417e828f009a084c135894f05320f52026c0ab00b20f8c00e826505fa)) (q (ReplayFast.packedGroup 6 0x2640288b47008e0522016c02d171a1b0405f8b4f08f2246c49180710fa22cd45b18ad707be016409d84b1096a12ec17e823f03ae06dc1438d0917be2cf40d480fd04d2090c13a885d022e0a2c1478239046201a46318c19085e34d44168089034900b65c68a8f0d8202fc5a784791236248c03887d1166a0f7c09d81c5096212d4653823f03ae2d8c0a882df12322c6c588853d005a055c42d892119ee03f40b58c6918fa231c15281f706be006c0238359034e04920d4c92105560fc419183a101860dcc03481f0834b30b402c81c505fa329c11f81d701fa09a41218c6904ea21741af82ef1cce0a2c147805119ee08c4115804718322d1c0a4cd91061632cc040829d03a501c6583831280b7246c11f81a5118e31f45b18a8f0d82002c5c68923054a05d45a78637038a2a7c06d8b350a920bc41538c6903ee329c02d8d3719ee011c4908c2d03ae175c075851b1636035c1af8af5196602040e9801b0431016e48d823f034a231c63e8b63151e1b040058b8d12460a940ba8b4f0c6e071454f80db166a152417882a718d207dc61681d70bae01c4653891d182e2da43748d4700b6247448d8923047e0a940eb86370baa12342eb80710a26208428c881d0cda052202dcd0b0352146c1388b1b00b50a9e48d823f03ae18dc2eb8071054e24745b482a98a32056421642a79236248c0e28213047e0bf412d81d700ea243c0c382f309a203ac67e89210496021c38d814684e70c04109825b1bba1332130c23f096a02aa11dc457031a21a435680af1ae907265838312832f08fc0eb87bf1b72126433b81c8814730b460b8b4718fa33e448e86e916d2023c05b81c5194e08fc0eb8d4700a6028c0238cb304e6074c6c88c69028205642168071041202bc1724097923624540e180971236071417e825b122a18dc0eb823f054a08540ba805919460bbc38c892107e2065c547891d0dd230b45b18a9f0a86002c5c68c170f9e28845a780db166a14641288aed016e08ec06b8b1b08ae01ba11dcc17185a351c29e8cf9123a1ba40e28ca7032a035458588c509ee08ec0174197923a2da404780b704b60bf411f81d70326069424c829d015e205c14a823d05ca07bc38087250e5e1d5c13082f7001a065a152c1c5091d08760a68916842330f421541c584222452018c21d05b2275c167856b00620712151cc7d10b607dc4cd8d9304e10a7e5a382708537009c71041258632074c040403987520e5c01c8420814f07dc02e8039807231a2024c1b3024a029c024429186b20072108c923000a0842146c0c3065e0d9a13ec30b0039085600682148157003405541bd801a06f20d2c00d034906fe00681be80df00340378924810f0034043892484f700343284007801a001a0acc00d02b1020e0068082814300340504073801a01ca059c00d0166249204bc00d012d043e006810e80d700340354067801a019a044c00d0111045e00681168473003411c4065801a0192048c00d012103f600680fc80db0034036892483af00340eb41d5801a0752139c00d05f509c60068310839300340e441ad801a06b2135c00d06b909a6006832484cf00345c1892481eb003407a4265801a0cea077c00d01dd06a600681a91249078600681e0833700340cd4201801a08020e0c00d0381068e00681a282d700340b54261801a2a1212fc00d0ca9068600681a0833b00340ce4193801a064a0c7c00d031d0636006818c831700340c541e9801a07a20c2c00d0309095600685f2830300340c040d5801a0352129c00d11ee24920b9c00d02e50576006815c849f00345c04151801a05420a7c00d029d0536006814c829700340a54147801a051a126c00d17ed050600681408277003409d4139801a04e209bc00d026d092e0068568849300344fc4135801a04d2121c00d1c9104ce006813282430034090411f801a047a08cc00d0231044e0068112821b00340864107801a041a120c00d19010406006810081ff003407f40f7801a03da11fc00d0a1103ce00680f2847b003465740e7801a039a069c00d01a506c600681b0819b0034066422f801a3302116c00d112d06460068892816f003405b408f801a023a042c00d010904fe2bb80fb995a28dc1fe81c4814730b448e8c170dd22d1c0a1408184f203ec05181c48063020401840df98fa24743748c2d182e2d1c09f819101bd03a660b899d07a60e3c63480390f3d037e65981f281b7150c23c80e90b0d00b65838313122e1aec01680210bca246469a89f71b1900b65a780da801b0034491401b96c62d3c06f822c801b006c00689188037006c48d851b001a21a40168914845b2a7c48a898d061e0ae2019c9f70066246210ac215177907ce67c892104f20be41de81c483cb21a40f941bd83ae14246dc81bc83bf2d8c38341a58c6e06920e8cc7d059a2bd20e7c7390e3a08220afc0210b6a37040af41bf8e361cd444c41918f3e0e1c0e9401d99ee32cc2a08d0b124233dc0b1801c805331f41af8359074600a20bac021123200ec48d8915122e14dc59c414997822cfa0a1ca57045904fe61683971b2608b2091c28d03a1014663488c700a102fe01080bf1231036e583891706261aec0ef40b184c611fa050c3630341016e06b8b46809b235c24b400d801a245a024c175037d00be02983590053011c050401d94660122009ca8f0505) (ReplayFast.packedGroup 6 0x648d823f171a075c5b1863712462a3c360800b0002006c0ea8537115e146c08c8251054a05d454f818d01d603bc22b81e510d22d3c06d86ad063e04dc1698b350a92160403982f1023e285401f8e8f0505006e49182a5171a07645478b1b02a61f4459a891900422d3c000891b038a0bf4491823f16c6058406b803118fa231c12d80a70036134438c84bb027604744a78437042e084c034891d01462da4055401b9236248c48c8021169e2a3c58d8153171a07640b08b630002035c01888c70fa22cd463e80a7185a266c02d81c5194e00e42e4803d124233e40238071086e272c00d80de80e3000448c8b8d03b22a3c58d81530fa22cd448d892316c6035c0108031169e05844638c7d014e016c01c85c9007a124c034803f027612d4100403f9242071412d807501120714109818719f900f648d81d7019a01a403888568073246c491891900422d3c5478b1b02a62e340ec816116c6000406b8031118e1f4459a8c7d014e08fc0eb80690126000448c8021171a07645478b1b02a61f4459a8b631236248c06b8031169e05844638c7d014e075c31b823f0b9e14640348039037e1cd438d873715aa092c1048a73011100e648d863703ae08fc58f85cf0a32021c04b8001123200845c681d9151e2c6c0a987d1166a2d8c48d892301ae00c45a78161118e31f40538d0b038a329c00d8039185a2a3c5c68b6312322c6c48d89230002035c010805b006207640a987d1166a2d3c0b088c718fa029c0eb8637047e173c03482850036364c583828105820b1409582c7163e2a7c17e838701d2084c1d0803f007a246c49182131806009c5b482a9086a33f201ecc630d1e00f40628aaf0f963724045866d094a2f241b2403f80b2177c01f868e807300e41ac831903a604fa04bc1d7123618dc11f85cf124624640108b4f151e2c6c0a98b8d03b205845b1800101ae00c446387d1166a31f405381c504b6016417e8ca7012e246c31b81d7047e2c7c0e2892300022464010803104b630b45c681d9151e2c6c0a987d1166a2d8c06b899b169e058402c8d0b05fa329c25d807700f6018c0ff84cd188223142188453005a02ac4908cf913e629cc0178c170329025e04b891b1246096c02c82fd013208543d5824f1241026628c891b12462464010803104b62a3c5c68b631636035c5a7815303b205843e88b3505fa08fc48e8b6902b20aa40558ce10f82328c051409798d2205c1af829081272484049871b0495024e4908071028d02265af80a2810f08fc0eb86790ce6024c56e843080e309840434069985a266c68581c5194e31a41af835900d234dc48e8c170dd20a7a034c1c5194e0072018c05905fa18dc11f81d71b7212646dd87bf04b600c425d80630c9a02e422981bd0862044c05a8199058e00b2018c23f0cfa0714177829d006204340f4810719460854439865b123900c63df823f1b7612640eb8db900d2024c56e828f1292205c044402d851e205c1fa810e8003000448d802d011e02dc02d8b63151e1b040058923171a231c1528175153e2d3c06d8b350a9201c448e80af0062085c04b809908ae18dc11f81d70a36079443482510176242a04ccc6907860d646168c171a8e247437482f1073a07146538cb30aee05d45c68b6312322c6c06b8b471b22074c0f980f50696006c3cf40978062085c48d8923054a01c448e802d011e02dc02d80af03ae064c3df867d103a1b72018c91b00b2071412d82fd000218dc11f81d7121e0bcc03184d1006236e414e80b9051e252440b808880632d8c48d8923054a05d45a7802d038a096c17e8a9f05e6134431b823f03ae243c0318c2d171a036c59a8071182e351c48e86e9151e1b04005854905e2231c0008c6907860e7405b805b194e31f41ac8cb30aee03ac11d8b1b01ae006c5a3879f0062037a044c43107ea07bc087403182c600c2038c923038a096c1098bfd030e390427f80ea80030714491825b0002084c5fe81871c8213fc07540018002246c11f891d16d202aa000c00116c62a3c360800b171a246c11f892300e20a940ba8b4f0c6e071454f80db166a15241788c2d005a023c05b805b194e075c4908cf903920c9c56b8089123a305c0298b69015e351c0238b070132037c00d8b1b0a36079443484570232094405d890b085a085c21b8e0e8113248419380888003246c491823f038a075c0e181bb035e000404889210112056448e40899652030c155407192360714491863709320a943df8071005a246c4918167037210dc0f089210152025a038c069032e19dc22680b915c20cdc36d40698f7e08f424c823f03ae36e431b8ce115ba018c57d402d9236248c0e2813b097600b410f831a805b075c48d823f027612d425880bf00e200b45b18a8f0d82002c5c68c170f9e24745a7847900b212ec0e282fd1246329c61686e9144201a40a882df12322c6c58881530fa2231c12d866b166a035c6a38195168e0e74044891b027612c425a8200811331a41478d91053a0c2c18c81d30aee07cc040834719ed01a60eb891b047e04ec25a84b100e200b4100806880e30fc442e8243124101a612d805905fa0a3c48d813b097602fc02c81c505fa06dc04d806918d22cf46168b63151e1b040058b8d182e1f3c48e86e91442016c5a78ca705de0a2c0718a9f085e036c2ef8b35124233dc58383c303be))) (q (q (ReplayFast.packedGroup 6 0x198c0168916807f071448c8921019a0bf4491803b84b619ac48b807b1c52047400b800e805f0714490800d00b2033417e892303ae096c48a802f0cfa398c24c803b1b3e245201dcc6114ce245c5d48513086203444a7829d129207bc016402f922e00040088c7d005e072c00f800d124224540e68dc918d2231c5c68175169e008c0ec8b1b153e27fc0b08587166a05f467b8595151e01fc69a835f01060d6c0d3402f80020714008801f171a05d45a789210046076458d8923001a0bf412d8a9f13fe161c59a816107e6231c48c80cd19ee31a40eb8c6114ce245c5478b070d7601d4664800f044a00140c1802580a60f0c0bf8082801f00041f989210f0629a40c480c70342003c3f94023819a007c48d81d70a3621a448a84570046079448b402394ce20bc33986ad122d00360068917004303ac48a400d803e246c0108921001a0d0c48b400d803e246c0108921049e023c05b80cd001a034c07f80e7047e075c0488917151224546708453026a083c4d0871a804300040e2801f1236248c006823d01fe08fc05e89171396245448e8b69028202ac120803b07e1003600081c500422d3c00f891b124608fc5c681d70496248467c80bd004624544e583f3123a290448b8b69008a2a3c19882410d8229745838493041211e41d383130b0e0f7c59a802500020714008801f1236248c11f81d7049624840118c2d004202f448a89cb182e2e345a7891d02b20fcc48b8a8f0d8211e45208045160e0c4c2c38b351a8e05845b48241092601cc19886e919f209bc0ee894f153e13441848add08ae231458d86bb00a6065401f886b075e342c017867d15f6144c2ed800d162a249201fc1c50002004400f891b124608fc0eb824b1242008c01080bd122a272c48e86e9185a305c5c68b4f02b20fcc48b8a8f0d8211e45208045160e0c4c2c38b351a8e0cc413781dd153e2da4039894f09a20c2422b8b1b0d76014c0ca824109262b744628459008229741cd8277062e05ec0b083a719c208840b9818d19f2291430c8135036e05940b6816f02e2045401f8d0b005e19f43ab8afb0eb2147c2c6883d0eba1d9c059845e804b2ab43c18e2105361ddc4798303075e342c021891d0f7e19f43ab821b0e4e2b7c012404380860154081811116560fda02ac021004a0234557829280a72d3c2344045838a000402281c50002075c00f891b04aa0404124841d124608fc1258921004602f448a89cb123a05640c687bf0cfa0814254875b0e520824103842d16fe03541b0843102aa245a022c1d7003e246c12a823f049624840858923017a24544e5891d02b22da401d842d039d00ee00081c5123600844918921017a008c4e58c17171a2d3c54786c108f2091c3e783f3148233e40be823f0a7a057c286804500422d3c48d8023151e1b0423c8b8d160e0c4c6a581c50002004467c8c2d0042248c49080bd139624743748c17169e1b0423c82470f9e288402980471a8e14f406a80c707e62904020827712ae03c43c189f3095e2a7c52e894f07360c5c62c816f007610c401f8121108e0da2022c8f310d60ebc685814b0862372400181530b0e2cd40218d35153e01fa021c1c5000200446168923017a272c60b8d47123a1ba4510804104ee0654017837d02f2017c02a403f83f208d41a78370807700040088923008200844908277169e07342ca81e51b922c6c111853b01bd008e07c891a803f000409781d7003e2c4465a8a6b047e182c0b48059046e08a200fc001124624545f28b3880230714653400f83de0672002c25d03b6319a000c923122e00140078001122a007c22b891901da008c19e80450002008c48a801f08ae24640768011044a23ca011c001000a01f40058001122a01f40d581ed003e115c48c80ed007e075c01d892104d2003c011860d00c617ec3058005179624744ca82fd0a960eec02d401f800200145e5891d0086003c48a807d03da00ec0eb801f123203b401f82fd0016013c1dd8023130201ac0078001003e2464076800500fa002c0118007067901ae4908269016e01ba022c0070045007e002800f000201f400f8b110a6e008c005401f8a3600040028bcb123a0044021891500fa07b40eb811910d203ac18f80ed0afe160c01f8251057a13e410b818b1201001648a800501d6245a008c0430002245403e81ed03ae21ac0358071008a001448b8919003e115c008407183ae01ac000891500fa06ac0f680710b9e126c5e5891d10d6010c007803b00b20bf4005804f12a20e241dd80230856132c119892104d2099c305866480e300045e5891d00d621ac007891500fa07b401d81d70a362464076851305fa002c12d804f15920eec0118bad1302018c229860d09620932035c915027a08fc01f8c7f16222ce2021c0010cf500fe09e823f1969004604f80c0801f0044113800f122a383c00280eb122d00ee491800100d6245c48a80eb007e000419e892100fa09d413681ab0a962edc03a800b163a24540f682fd05de0164268821703ae067c11f803b008617ec306860b00c6016a021c23f03ae033442e403b800201f40d5803b0085016e48e891516d208fc42c81d70f921584575804b09fa2e7c32c8308807f001448b80eb122900f6268825b05e500e60bf81d28003000448b40318ea2128a000c0011229006e14689208017004400b82251731) (ReplayFast.packedGroup 6 0xb448c8077006e32ac67b818f06da25843c18aad00fa2e3454f854308f22c6c4ff8587166a05840428079122a31a471483af13ba27bc48b8b07123a0f0c09a8dc700a22a3c023803b001605d400089151246245c5b48919075e10dc03c87bf0c9a35cc05c81ad022611646988c791252071c0b482b3021204a42428a5b015a121c22e840b09d500ee1ac8cb30102074c01d817e8057001421c87cb091a2a3c122807f09be34d404a80cf005601440bf827c807705d401d87cb050500de0058039005a2464042808f016e005c0118013004202c403e8b8d153e150c23c89ff0b0e2cd40b08c6918fa231c0fb80371a6a00143e581ea802f071405882631246089400b891500f2016417e820d1c7a25240a7827b019a24740f780d9045a1be452e87530e8e0e9c12284a50fea0e0424a4039801608fc6d24037803e00440098cf7008e24844918c69019e0d64659801d01022ff401c400f8016075c11f82688013002c31d8457001e2da4004842c8063071400589170a6e24545e5863b005a115c02081c50042002c0008175003e00440098a9f0a8611e412c89150c76245c5e58a8f00622e3459a8375031a21a422b80bb006e2ff4016800f118e01641f98c7d038606bc33c8107008606dc312861f1c9a006c0988d6512ba33dc12b8d85050601744cd8047007e30645e087490db2220c3b381b10d4d010e00581c5122a18ec48b853702ba2ef2020c1390012338409d403f803e00440058c7d168e050c659808103a636441278c68806f03bc0e2800b122a18ec48b85371796115c01681390012338409d4009801621a429b85170012060200ac023000200842a1847908da161c59a89a9171a00545f28cdb173500d60e2825b129e0a745dc4033834e020a018c0210a8611e44ff8586805f002c29b8916805b002c0168537122d00b600589170c6a021404780b7122a115c002851b063e094c01385850b0217c45a640278016245422b8635000a146c5ba82528017248c0e28001123604bc03e8cb500160182011c17d000100860ba8b4e803f30b4009c1c5091e248a007c0f31c3900366748000800b00340018917001e248c00982270009004e00081c5001a000c0078923002602f470740138042245a007c26f08fd00160008003124638840104003838a000c491848e80070714000800502ea2d3c49080cd001a0bf4634801f1236248c11f8b8d03ae245454f854308f2096c01188c707e6000c1fa83ef046e066c05b85f90c0e01d4009802518fa27fc0b0858703ee2cd448b8b0701d614dc4d08041163607bc0fe8dc701c200cc1f58069199208d40074025922a044c2298030802700bc48b4003803e246c011800d122a096c0ba8b4f153e150c23c800500b2248406682fd18d22e34145828f120e038c09589170a6e14fc4d68b1b13fe05842c38b350006004c5338b071b8e0fac1af8051004a181c05b802e804b096c17e891b047e075c0c881c1027601a425d8ce103f61ffc38c8890802703ac0ba891b0a6e248c12d8921019a071400081ef1342032c0bb8041057e0b0c1f98b1100b2248417e8075002607bc0da87b902b60e9c050401394da004c0d988b3005a046c06c816d0421004e00081ef00da056c0c480a08007007c0028923001a248448a825b00b20bf4145828f122e03ac16380e303de033434780a50006299c00981b50f720bfc1d3891d04fe2e52009c001004e01245c68175169e2a7c2a18479123614dc4ff8587166a058402082bf05860fcc46389151622016417e8c6914da22cc4948459006e00d401286070c9a31f40fb802d1992004c034402f80022454533844d003e246c0c68da1041e135c2c785cb03e900b657c8225001d009648d813b09760272011c921003e246c1a18916800b248400f891b000a0d0c48b4005800a00bc4908023001a016406682fd04b600943ff8917007e0a744a4814f1cb500960088921019a075c16b8c41003e2e340ba8b4f0046076458d8a9f13fe161c59a8161000a245424c802d005e26f44318867185a0034634891b047e245c58386bb151e00ec1af8051003a0c2c6c88b471832068c0d68ce115ba03dc026861908621d8c3b28c96800b00b44908023001a33dc00f8923153e010c0088045003e2e340ba8b4f1242008c0ec8b1b1236248c00682fd047e096c54f89ff0b0e2cd463488c718fa05840fb802f10ce24640668cf7097601ec16e89df016e389c02989171c52003c547800503062c1c35d802480a7004454f89ff118e05d417e8c69003a2bd41af83c3028a2a3c58386bb00a501160e28011003e2e340ba8b4f1242008c0ec891b1246003411f825b153e27fc2c38b3518d2231c63e816103ee00bc433866b0976277c4a780b70426389c1e1803f0521010e00881c518d2231c63e8b8d02ea2d3c0ec8b1b13fe05840fb80470b0e2cd448b8a8f160e1aec01d835f06b232cc04081d3177a05fa01dcb4f00a6080c1f5402d838a000401789bd1242008c0068059019a0bf400f891b1246075c26886c30d9e00b40e284d103b2246449080cd05fa31a449180430ffe00ea021c1c50002004400184d102ea01645a7891b12462e347318c7d04b6231c335818f153e04744a789ff12ba084c0b0858703ee2cd400e83c303a100b6533802d09a200fa016c2d7026e10c42e6825b0cd612ec139891d102a)) (q (ReplayFast.packedGroup 5 0x2c645f2801f00ca00c40fd8a8f122a037448e8ce1153e216432c84ef0aca1f2c0254021960e2c6c54f8dc6803f002c0078635047e043412f85450a16245410e8ce0803b2c1c35d4015838a005c02c82fd04b604143354011800a00040e2800b1246005c48a825b07e60fd40eb83f1124209ac5768a41086e3384012819a800b07140108011002600741f88cf71246005c54f854308f2096c4638c7d000a31a44ff8b0715da05841f58015041600ca00ec0291a16008c010801f0026004400e8923153e150c23c88c718fa00146348b07002a11b40b083eb03ee033c0d3804706b2074c6598279024500a60098021003e00446348923153e2c1c00a846d07d6033c1ac8cb3000a069c0e9801d118e31f42a1847902c207dc02380fa803b07140ba80210022007c0008923002e19ac17e805904b60a3c14c829705122a7c2a1847904b2231c0028c6919ee33e469b833d06920d541b18917160e247460b86a1002a11b437487cf003a0fac1518919166e342a002c1c5002e19ac2688b070009008e1bb8afd12410076005823f005a25fa002c00b02ea08fc48a8a9f004e18dc58d80050f9611aa00bc00b00b20bf449189150056005c714801d0f7e00a448c8037075e19f413d8921019a245c29e853f0046044c12a8419029d00a60058537122d008e1708e10803b01f45c6801d0016007c0088013038a008401589170a6e2a7c634807d171a150c23c89ff02c2231c63e81f7123200dc67b80471242248c00b83af0b0e2cd458880cf06b232cc04081d306f205fa00ec00b122a18dc0114017922e01f400b891500f204ea00bc021003e0044009800b122a063403e8b8d153e150c23c802b13fe161c59a816118d202dc042802f0bfa24640118037019e2484028801d06b2005c0088021003e004c005892300fa2e3454f802b13fe00bc2fe802318d2150c23c8587166a033c48c803702c2014400e830b02fe084c1ac827b005224840668085122a10dc48b81ad01ee00d41164017802e2ab2014c021002600440058d0b00fa2e3454f854308f200ac4ff8587166a05844918b1118d224741098039010a00bc2fe8133123200dc4908cf702c6008c014827b006a245c135822d01ee2a2201cc07d122a01e409d89168047008c0108a9f1a6a00143e581ea8057002c48a8637005500de000807b00ee00dc491402b800201ec03b8923007200b448c802b124200de0588caa805700040ba800b0042008c00f8013002201640c78037155a257403d8923007200b448c8077195601f45c68a9f0a8611e44ff8587166a058448a807905fa31a412d802b004205d4000800b0022004c03d89230072) (ReplayFast.packedGroup 4 0x49180090016001412781c50012002c0028007123a084c180803d122a245c1308637010a00040018d870155001e48b8915000a0024006800b0002019c0cd4001922e003c0008919000e2452007c0050012002c0008919123a09940184001801608fc000800b000a00241968a73122e245448e8b69015500060008009000a093c00540018002002c00480051c4210cc48b808501550036004822f0009002600489171232003400389148013071400089211246002405e83f31482383a004c001038a0fcc4918921017a2904196826f1cea0bf402c83f10191001e0058005000e0564016800b00120042006c001038a248c0068921123a00c448c80bd139500364918915001e0032008c5370309003e0008013124202f400d891915a62472006c92107e2016417e800d0002071417e83f31535003603b807b155a29042e189f31496078c1508294800b00040058017124608fc0028b8d17ca246448a804f004d00160e2800503ce00645968b2b002e016417e891713ee2464096812704b619ac18e8dfb0d1e0ee4147400582ea002c11f801700b20bf4002800f07e2008401680e5001a031402b4005800a004400a400f8002002c11f801700b20bf44918921122e2c1c010802d01ca14dc0a6800f003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4800000800000800000100000000400000008a000000020100060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4800000800000800000100000000400000008a000000020100060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4800000800000800000100000000400000008a000000020100060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 44, 53, 85, 87, 91, 122, 156, 183, 207, 231, 234] 0x4800000800000800000100000000400000008a000000020100060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
