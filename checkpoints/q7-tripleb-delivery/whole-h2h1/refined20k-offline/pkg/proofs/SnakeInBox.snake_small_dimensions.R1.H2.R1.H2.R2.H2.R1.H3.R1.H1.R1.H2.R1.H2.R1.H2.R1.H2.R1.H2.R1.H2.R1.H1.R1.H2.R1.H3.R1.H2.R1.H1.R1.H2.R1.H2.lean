import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x103133) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb355f2bc)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d439855) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19416825)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2844e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123816)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1021c436831) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x72064)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe0dba24c)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1942682d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a453889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11318f) (leaf 0x125643274))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbc5712e0)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021e43b869) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc611421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023c4768d1)) (.fork (leaf 0x17e2844f897) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdb5af24a)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf61cc31853) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1822c4568a9) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xcb58f240)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x19226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac668cb)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1141f5)) (.fork (leaf 0x1822844e891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023f4768dd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de39c638a7)) (.fork (leaf 0x19e27c4780f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11b806)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62ec59893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x124818)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1cc31833) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1da2b44682d) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13065927a))) (.fork (.fork (leaf 0x108153) (leaf 0xc758730c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1d639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x104147) (leaf 0x1722dc5a8b3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844f89d) (leaf 0x148689288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf37c)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x5602c)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc05792f0)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x116a2b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10e615428))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2844f81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101163) (leaf 0x12681c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x13a2540e815)) (.fork (leaf 0x10e1b1) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcf597242)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1da39462865)) (.fork (leaf 0x15a2744688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15629c51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x1298a2)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb5563234)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762dc598a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439863) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2402803004003004)) (.fork (leaf 0x10d1ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f88e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x20220438861) (leaf 0x13583a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3945a8a5)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe25bd24e)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x85)) (.fork (leaf 0x1722a452889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d239c72869)) (.fork (leaf 0x16224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d80a)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1be35c6789f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2844f88f) (leaf 0x142854))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdc5b1360)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x111197) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcd593242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19623c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e821) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x104169) (leaf 0xe75c738c)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ba3646a855)) (.fork (leaf 0x1da1b43584d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb956b236)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x114a27)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xd8daa248)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12222408809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x120890)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ce38c51863)) (.fork (leaf 0x13224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844f891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x128820)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63897)) (.fork (leaf 0x108a0f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x5d03a)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c54869)) (.fork (leaf 0x1a625449883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e88c)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846e8a1)) (.fork (leaf 0x102a03) (leaf 0x110619268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd219431825) (leaf 0xdfdb824c)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd159b244)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744888d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb155b2b4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0xeadce252)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635469853)) (.fork (leaf 0xf61ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d239c718a7)) (.fork (leaf 0x10f18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb4561234)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x10760740c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1131ed)) (.fork (leaf 0x1422744681d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd45a1246)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2102202402803004)) (.fork (leaf 0x1d62ec5582b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12781e)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1b42682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c460881)) (.fork (leaf 0x1d22a453889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1d239c728c9)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023c4748d1)) (.fork (leaf 0x14227c4b81f) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdbdb035e)) (leaf 0x1d633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc29833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x121812)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1de3ac678cb)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227448821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe6dc638a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb8569236)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ea2d459895) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd7da8248)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39863) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xc8589310)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x18624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x109147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe45c124e)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x5a034)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23a473869)) (.fork (leaf 0x1a228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc157b2f4)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2dc53897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdf5b724c)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x122894)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44688b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xe9dcc252)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21b43584d) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023f47a8ed)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb6565234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d432855) (leaf 0x10960b264))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4346)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439853) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc6d8623e)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x12622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc2782f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x87)) (.fork (leaf 0x1722c454889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23a4738a9)) (.fork (leaf 0x14224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xbf57723a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3983b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdcdb2362)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456831) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644b889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xce595242)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d239462865)) (.fork (leaf 0x13a2444688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10e1a1) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe7dc838e)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba35462895)) (.fork (leaf 0xe21b42682d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc7e881)) (.fork (leaf 0x1101a7) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11018f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xba56d236)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x106a0b) (leaf 0x133836))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda19426845)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023c4778b1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xd9dac248)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61dc39863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xca58d240)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844e899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xe5dc4250)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 7 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 15 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae34c63897)) (.fork (leaf 0x1021c437851) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x6a054)) (.fork (leaf 0x1762b45582b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021f42e83d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x143856))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe05b924c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1422741081d)) (.fork (leaf 0x1762d4598a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1da3945686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd259d338)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x11a804)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x1762d459833) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10e1ed)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x123896)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x79072)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x145683504))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe0dba372)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1da1b43284d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11518f) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0xbcd722e2)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1021e43b859) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c4768b1)) (.fork (leaf 0x1be2844f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdbdb024a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61ec39863) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xcbd9031e)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1922a444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c678cb)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844e891) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe6dc6250)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3282d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb7d68236)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc39837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124898)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc7d8830e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d639c71863)) (.fork (leaf 0x14624c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x107147) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844f89d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe3dc037e)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1de1bc3584f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x5702e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x16228448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc0d7a2f2)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1ec3983b) (leaf 0x134838))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b837) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xdedb624c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x122814)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da39452865)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac738e3)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xe95cb252)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x110a1f)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19e2444788b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb5d64234)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ea1d439855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc59893) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13a2544681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4246)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439863) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2c45688d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc658523e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x20220438841) (leaf 0x1358ba))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1ee39c5b8a7)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x146685508))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe2dbe24e)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x10616d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x7)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11d88a)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xf61cc35863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14227c4781f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdcdb224a)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b448831) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcdd94242)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ea3a472865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be36c6b8d3)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235462855)) (.fork (leaf 0xe21b43284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x10d18f) (leaf 0x13a844))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xb9d6c236)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x104177) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (.fork (leaf 0x17a2d452895) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xd95ab248)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1322240c809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc9d8c240)) (leaf 0x3883906a0cc19031442044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c678c7)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1822844e899) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1288a0)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x6704e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846c8d1)) (.fork (leaf 0x104a07) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xdfdb836e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e2d459833) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd1d9c244)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2b44888d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x11518d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb4d62234)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xea1cc32855) (leaf 0x132834))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1161ed)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd4da2246)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x610a212422843084)) (.fork (leaf 0x3542e8570ac1562884502a) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x11f80e)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043c861) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12789e)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 85 [86, 87, 81, 93, 69, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b42682d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x5)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224447889) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434839) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17e2844f88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdc5b124a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x121892)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1da3a472865)) (.fork (leaf 0x15623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844e821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xe75c7250)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xda1ac2682d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb8d6a236)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1722d452895) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd85a9248)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39853) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x120810)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18628c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10c147) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844f891) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe45c1380)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1be3646b897)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5b036)) (.fork (leaf 0x1d62b4558a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d239c64869)) (.fork (leaf 0x1a22c448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11e80c)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0xf61cc3583b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd219431845) (leaf 0xdf5b736c)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1722844c889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd0d9a244)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xea5cd252)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023f47a8dd)) (.fork (leaf 0x10e1a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb6d66234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d432855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd65a5348)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16a2744a815) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xc758723e)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x101147) (leaf 0x1da3ac568ab)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e891) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xfe1bc3582f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x4f01e)) (.fork (leaf 0x1d22c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a473869)) (.fork (leaf 0x16224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be35c4f85f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xdd5b324a)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22644b889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xced96242)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3b472865)) (.fork (leaf 0x15a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1d239c728e3)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x129822)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1b43284d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc7c881)) (.fork (leaf 0x15229c52889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x11218f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbbd702de)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10c177) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0xa213c2684b)) (.fork (leaf 0x1ea2d452895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x2023c4768e9)) (.fork (leaf 0x14227c4b88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12589a)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39853) (leaf 0x130830))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xcad8e240)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da39471865)) (.fork (leaf 0x15226444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ba36c668cb)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10f1f5)) (.fork (leaf 0x1422744c821) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5250)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 7 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be35c63897)) (.fork (leaf 0x1021c437831) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x6d05a)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de3b4758ab)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d639c728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe05b9370)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21d439865) (leaf 0x106605262))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x1762d459893) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1422744a88d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd2d9e33a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744680d) (leaf 0x138840))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12a8a4)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28e425b81fb0332094a227c897113e293a222c8530889113621d8827088b215c16742f185e20aa2221c09b042d11060898115059510fe4ec89c508f110f63fb87fb055510ee51e882304de209a219c48b0d4510be1a6834b0551109e1ca8a3f083b1fd443a441386760d04165440f9d6a3b121c6c38d1a3110261c68d16880f0e3468a4405871a344a17ac2f5184d100617a8c2487ff0bd461143fd85ea30821fdc2f5183d0c8e1918c1887f30c8c60b43f1864630521f7c32318250fa61918c1086530ca45fd43e786522fe21e8c32917ed0f2e1948bf487930ca45f943c380162faa1a2c34517350f061a28b98877f0d145cb43bb868a2e5218fc31f16f50c961928b6a87730c945b44327864e2d72188c32716b50bee5a682fb06222cfa1dbc2fb16750ed6514875c876328b42b343af945a145a1d2ca2d0a290b3651582cc828f289c0a340a19456028204fca2b013d01165138044858b0b143ac8a40874728fc5718874873f1dcc489439d8bae1764527439b85ae151c401853a8733042c517438f9a5a1dd4697438d9a1a0004687438597fa18245ff4375838e28ca1b2c9911466017c51d435f810e020a1aec8db11ba0aaa023c307008e0c3a1acc65b156a19621a4cb7316ea0d1e2a78a3486532fbc16c8bf086473034607815d9466057430c8a3686432ff45418bfe863330a461582fd832628ca17acc1b05ba3072173cbdb17b229f45d8400b973e002c196834517aa0b9c5c58b9b1756002c1a2831f17aa0b9c5eb8bbd177e2ec45d38b99068e2e22173cbc7178a2e0453a8b8280170d241ac8345173a0cb45c7832916fe0c945b8832305ea0bf418c832105ce002c7618ec11601002e0058b0e85cf0b9c58e432186422c9a18cc31916690bf617e8b4485eb0bd45aa432386462d8a1accb9f175d0d261a2832d063e2f045e18bb1173e2eac5cd8b8d068f2dec5b98a7116e90bee17d8b2905a22caa17dc2fb16590d165c882db17250cb618f832916f90c7e1968345063e0c4417d8b4f16a22d2459e8b3f16722cb40ba8b2a868b0c9c5af432d864a2db2194c329064e0c8c5b04329864a2dba193cb5700062d62192cb6505ae2d9a191c2f5063e2d4a17ac2fd05ea2d0a17ec31905fa2cca18cc32106322c92190c32106463b0475f8afe8647002c586432185ce2c6a18fc2f506222d0217ac2fd05ea2cc217ec31905fa2c8a18cc319063e3afc75e8afc863f002c585431985ce2c62188c2f505f62cba17ac2fd05ea2c8217ec2fd06223af475d8afa8623002c58442fd85ce2c5a17dc2f5163e0bec17e8eb91d6e2bda17ec00b16090bee1738b1285eb0bd417d8ebb1d722be217dc00b160d0bd658a82e794562c42005ca27160500260048ab300150b960048ab100150b8e0048aaf00150b860048aad00150b7e0048aa70015001e0048a99001500160028a5f000d0b760028a5d000d0b6e0028a5b000d000e0028a59000d00060008a5700050b660008a5500050b5e0008a5300050b460008a5100050b3e5168a2914950b2e5158a2714910aae5148a2d148d0aa65138a2b14890a9e0058a1d00110a9650c800a8547285c00542a1942a002a14fca0f00150a76502800a8533280c00542979402002a14ac99d00150a4e45b800a852322d400542838f12001a13cc783000d09be3c0800684db1dfc003426b8ef6001a122c777000d090e3a38002847b1d0c005423b8e82002a11bc73f001508ce3188006842b18bc00342138c5a001a108c62b000d083631480068417189c00342098c4a001a103c623000d08163108006840717c400142018bde000a0ffc579000d07a62bb800683cb15d400341c18ae6001a0dfc571000d06f62b78006837715ac00341b98a72000a0dbc533000d068e2978006833f14b4003419d8a52001a0cdc527000d060e2928006830313a4001417589ca000a0b9c00709c600120b8c00709c200120b7c00709be00120b6c00709ba00120b5c00709b600120b4c00709b200120b3c00309ae00020b2c00309aa00020b1c00309a600020b0c00309a200020afc003099e00020a8c003099a00020a6c0090996002a0a5c4bd001105262538008828b128c00441398942002209bc441001104d621e800882670e74004413187320022097c2e7000904b61728004824b0b8c002411f85be0012080c2dd000903fe16d800481f30b6400240f785560002075c2a700010366152800081af0a8400040d3853e0002068c299001102f614b800881770a5400440b98526002205bc291001102d60ba8004816705cc00240b182e20012057c16f000902b60b68004815705ac00240a582d20012051c1670009025e0b28004812704dc000409182660002047c131000102360978000811702f400240818176001203fc0b9000901f605b800480f702d400240798166001203ac0b1000901ce057800480e302b4002406f81560012036c081000101ae03f800080d301f4000406780f60002032c0750009012e0398004809301c4002404780de001201cc06d000900ae03580048053019c002402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x23d4520466d936a290a334c9b11485199e4d78a42821304245174107820e28ba239c4731485196612c8a3884b7096c51c448b891628e2328c2d70a75171e2e38a2e8b87170c51744c58df628e21e8c6f714710efe00484c4864f0f441df8be305ce2f645ed8be50baa2f1c5e58bb5173e0c9a1dfc3bf0ca20efc5cf8327176e2e841dd81cb06920ee418885f1076e2cdc5328b388ca32ec45da8b9f064d193e13e825e874737342968dce85f328fc44383a285ef0bdc17c82a88c9b1c2c2a685968c9719ac2224649946606340ad837483c328cc0ac81e10391191e51f8adf0ac91916519815903aa0742086c10d145d18f64b08ae08be317c45a5448989123a22319c4891d0d0efe1df8bd086930d245bb41cb83962e12318c98912c118be73289931ccd0d0e6c083431b0518b665986d7196918ae51a86d10c021aaa314cdcd10b2373a2dec27f114616f40844243848615aa313c00505951896679827f19e1188e6608cc3196632d46538a95193d18866c087e71b05187e3608a368c3b1c2437c461b861e298c185408f811e02341ba451185820da2030c0610a2228ba30cc9710b89073e0e78a328c1f26fc4dd8a4e8c1b29044e289c9147a0b041e6460b90aa214452745fd94820b0424383cc851b10c40be840a850b18dc31f82aa84ff09fc142828d14650a163968a2e84ff28e413f8285146e1cc451745bf83fa07ec15443c38ac216fa19ac37b10b228f2196c33514750ca6320864305550c8e52083a108220f32190ca350d562b24353431f946a270c2ff86a285eb200c3ff82aa80170c842fe82f506460c94605832900162e7c18f8ba707860b9c5dc400b87860b9c1968bbd17a6002c5f645fd863230d2190cc49188e17f461b83208bfb0c9460383f908020f9e18c8c32864b0f9c2fe83bf17a60c941968bbe8bfb2fa41df8bcf178a2f1c5f38bdb14fe2f621dfc32517762e7c193c2fb17450c9617d831f17510bee1df85fd0c160c9419385f105f5182e1a48b788bfb072c5c345f18bfa17c45178b470a222d222feca3b14662d240318b468be32d1c0308b488bdf33fc0038d008bd334ec0028d3c8bcf28fc6a487aa8bb328fc6fd88a31bf1135626a8a411cb625f472e44d59cb6108c72e448989123a142bd8e828913290426a8e8509123a0a26ac4d514850f0675282e51d4d0d1675680091d5d0cb618f8bad068a072c1968b8a863f0f042ec8349063d17660e58b88863330a418c8a390c8a30aa10bc217146d175e30386a283972e0404e8b82838f2f645ed85e50bbe0b3a051ca33038e028c0e545cb85b60b2a2e4c4f70cb917164b08ae48b831aa451a45b58c0e1aa21edce3f07b639022d8c15d013a1afc10b45ab948223ec56c88fc8b53208451e45a58d4228d210fc21f146d1226244857b148111de23b8a428b3f290c4f688cd1359164646488cb0555161e3cf8a3e85fb0bf431e8a388afb201451f457b93ae28d220ac5cf059d04b6187804714820f541e6812d015e0b2a206c40d082a2932030c061146515e606380c9055115de1d683ab055115d651d8335067229ac4578a2e8ae728f44138ad9105115c651785c3037616fa2b7c413061115b60ee8a3284ab095412f8a970e0515ae4118a3c8acf23dc52044c1909a1304421456590ea28fa2b1c97512e225dc52082c1060d156e2f085e3149d155649389231242249416785db0aa31774527454f9c7e24a472043b5947a10ec41182c5076914fe51c82810a7305e42454537946e11bc22f82168a6b32cc1188cb48a6719a43368a4e89db28cc51d84ed0862135c19781c701fe028c16544bd902e12f2298c791055513567418e8509aa271c51e452f8e221be2296c86910c60b3a295ca85039914a646888cf05550cce1998a3a8a4f319463d4525909a2b0c423410f821e28ba28ec82b147906e62ae81b908d10f8612a8a3884070f8452642018406080228cca2f0502044228bce6f05c239c228aca2f04fa0442260c1bd0981143e51c827b0995143671f8e41126e24e4167450b945e0a1c0884509822228ba283c8a108d1042e5178a730215027604e8563145d14166d28db88a07381416f8e0689d73a3c27544f5945e0a0408544f3954a11e221cc3a108e50b4e21c82d289db28ec218833289a3134474c44eb89a23a5a274c9231242293a273c9eb13c6293a272c7110b291386388863b09c1138e4f5872b1435138632b820b0ca9137e31d896089bb16042e244db8c060b3a26cca3b08620cd2261c875147d07960f284c289af28cc218846489ab3a0c2488e8489a7219452744d19d260b8c74a44cf8d221a3c15544c990221322266c63b12c1132e51c81f304a5080610086548993203c15541d183a228ca263c1e9041a0b3a166c7750599130e13782ce89830a0c16742279966089c65a44b58e2212d212bc257147111362268a3c84a7094c51c44bd902a0aaa19bc337147512a617184a8813b02742b28a3684bb28e4140825c8977097451c44af8e2218ec25744b988ea290a25ac88d0b25027e51b8565013d12be27e89750ca9129e17782eb05510bc617982f084d7210c1358848894b0b6434285fb0be5128e51b8159043d128633086670889126e16c85fb0c6e17ca24bc7711085122e12e8a9304ad11a64258add109111960e58a3288a727144e4836888a3235446b82aa8333) (ReplayFast.packedGroup 6 0x389c3e3ce371c8d1f0e19a82ca8f831d042ec84d10c4a0f9c27584008f7f28e4132853e8f7b1b4c16747bb9922329a3dcc66b0ca51ede2a186508f6b28e41298a890cb11ece27c85cf0b311d4e520896f117e1d4a3d8ca3d0eae27542b547af8aba19423d6c89109fa1e962a687190b2509de51c826304ee122a3d1ca3904c609d432c449193b2124451e41c18d3207042e047a18b9a15242cb475394821e0c3a9479d9482181c4be86b08f371c2431c870285870b141618a3c8f33105c01f83068f270864542821a8eff121c3bf478f89c61e0c27b847a8c7318e431a82aa8f1b0c2454e830c8ea7290435786b10ea61e2e30282ce84f31ac413c85668f131c243c3c63b0e051e1624884870cd11e0e4928927059d14be0c882fd0a5d1e0613f827b0d9114ae519852b08c91dfe24886668efb0ad4156477b8d821c0c0f98727146d1de60fc81f705511dde01a87628edf0ae4156476d84fe09ec1e8476782b604ea3b2c1d503b20b2a3b1c2c108420c1a3b0c3a90af7121c23e44918af6124452046198c7618623aec033032a1ad23adca3f0f511d66444838b14791d3e7108e3087fb38546f883fc8e9b37446f0474b9b5a370a3a4cdad1b7d1d1e6c38d9c8e8b356c6b843cb9ab635da1dbc3b707951d0e65c8cce8dab32e466a46718a2e328a30ecc8d194517c66468ca887f70fec63d43198632315a2f7cc3d18ad17b618c8c508bd330f462845e78ad217c466845698a7617bc65d453b8a2e17a465245178a2e179c647451787f6145c63e43fb87d20fec63343e986320fa4629435f85ae004c217835e86330f2418c8c3e832f064451c81970c3900b6007800d05a2016c253802c81070b5c063808703e2020a291c8110a860b5c343855d0a751486458852289cb266429044d593fe15a224eca0913b9103e5048760872f2824338428f941217b2054c28f01510b561cb82d4814f0e5c053404d872e01320a7c49d029d0bee17d86d486230bec5e5831109ca2f821e4c2fb0792103c5e6448989aa1222306c60d09111aa626a86a88e831834354473f9c7a393239ece3b1c991cde71e8e4a8e6738ec72547319c3638b2397ce1b1c551cb66f484048e4b372c6ee47179b923772387cdcb1bb51c066e48dda8dff36946dd46fd9afa364a37dcd7f1b251be66bf8d948def0e3c6b3438d99b60e32377ccdd07191bae6588cc48dd332c466346e799063262005c00b18e51b6e0058c708dab2f2c1e442fb8daa0bec5d246d597422eda1a2ce9d0689100674d834487f33a7475043e79d363a82192c32518b50d261928c5880170c940058c5c864f0d2462043258daa0f9c20083f9064e0c9460446d586923112355c34918850d1674f834489a33a4426844899d021222354ce7f091118ce73e86328c4b39ec31944d59cb21352306ce5709a9102672a84088bb3394c20444079ca2101a202cdf708090ffe6fa83fe8a0737cc28185d91bfd140e2818e0a871f34ac1c743f19a520fc21f7cd2507dd0f2e69083ca871b33bc1c643bb99da0eea1dccce907710ede67283b68be332dc2f7cca10bd3322c2f3cc790a2f318c1fdcc4f07d30c6461d43c997be0c4218cc4e506320fec1f48c0117ba0f2218cc319185913965e4840f97422eca0e5cb3903950f0659b81ca868b103c1a283c11d550d161a28eb2881f103c27283c11d5113961a28eb089ab139473684d51cc5139628b8e768813102473584d51cc1102628b8e74880f101c73484d51cbd101e28b8e72880b10142ec8e02880b140c70743ff87fe176470043ff8a0638321fec3fd0bb237f21fec5031c110e3e1fe83ff071e34e21ffc5e91a8d0ff62f38d5487e30fc41fe838f1a6d0ff62f48d4487e3179c6a943ef87de0fc41c78d3487e317a46a143ef8bce35421e5c3cb07de0e3c69943ef8bd235021e5c5e71a9d0e361c683cb0c4a33f21e5c5ef1a150eee20483bb0c4a33ea1ddc5ef1a110ee620383b90c4a33e21dcc5ef1a0d0ede20283b70c4a33da1dbc5ef1a090d261a483ff064e30141f84349863230c2188c31107fa0fbc1e58c0286230c6461741cb8776072c1a483b906220edc2f84395915e28bc1ca88ab147500de019803709c9150616b85410a75156e16b80c10136020a2aac9c30c19138e49089230ab6155226ec4dd145d002600484e2873709fc39941118cfe0e6a014ca2f009200a4088447b8b2a2af42cd425994720f845458258814328d43558abf0d5101ae035809d014111d6521847b152611d2085c10b021d02fe16d80be88f311e4521447188e2290a367c47b14851b163628a368d4f1a9c51a46cd8d5628d2363c6c7146d1b0e3618a3686d30da451e46cb91f2290225fc2e3140d0b9617284be8d931bf451c46c18df228e235fc82514790ec604e83b0855b000415646bd904e28f235cc2df11790f361e68a4082770b6409d436786ce28f21b5c36b14790db61b68a3c86e30dc451e436f86de28f235bc2d701051ad6168802c839b073451942e9800a0ba21eac3d514810f3e1e78a4087a70f4c52041c9839228ca03bc00300ed17ce16c85f28433086451b421b843628da14dc0070535087610e8a3686630cc451d46b391f62902358c8fd14811abe47f8a408d4b0b945094339867228ea197c32f14751a8e4d98a428d43002450d469d935a290a34dc6ff14711a663518a348d2f))) (q (ReplayFast.packedGroup 6 0x250a4d8c41f083629324d7c4f70f0504d609a8a4c935b1a0433349ab8bf61a624d4cde507fd269e46988cd08e526960c789a380ba1ad24d0ca430f520d7434e499f8ede0aa227ec4fd09fe0c1a4cec4f10871266e2ff85f2933328dc13d815b043d265e492876b122d26564e986a4932711cc35b8760931b0f3c1ea8609084619524c5c98505551d861d383a9055115ee2bd8761074e0aa248fca35123e1a62495c92b1481261e2a388fa83db28cc02f843708ca07b40f38a4c930b058c0af867501b5107651f88870839260e06580cd05511cbe1fe872e93030e0c526495b92b618a451e406180c228ca4bfca3f101a10bc51e88a112f7221c2b24977945e0434535850890f7374c281c87b1bc6140a4b7c1ed149925a662f853318c1259e62f81ed18c1259609085d5145d13d6517805f09e91e4e3c98a3692c7165c55a85988b7b25042de495f8f561e7c18788271475192e62f8c610cca192a4aec759110e28f41608366842b0854167495b9b9a0e046e7495997b62f64090883b145d254651f879e9293273c352474d9b022a8c6c143c18e9a0f024a3ca4d085a076c23249458f4e0ca2298c7970a61250e02f81089283017c51948df9466064446f4491892228d249fc2ab0f4d24ee33b855f0f6d24ce5cf82e7178e2f1441d80c517620f221cfc991073d24c6155892d8a8619dc47d492b8c0e25c42b3491f95a21692482c1250595240e6538cbc8f93176443c87c891ff14d41138a4c8fb711043ed48fd900e202c15548fb9016157c32848319482270c41848f980660c1a311ccc30c46327465348f784b629e412948f58f06246a479ca3f1012228432348ed819a1ad2101ce3f1c820f6c10148eb99661b8465a430986162a6c184488988a22222288c759110e144451e48af87c60b2c49b88ae8fcf27143f348e98eb21592473cdd71c8e379471b83ff11c721e471348df88620dd246eca9b06d9236e2a582ce91b3041c53b810891af027442148d5813a211a0a0ca3502821c2434c47518a8a1d4415548cf947a0dc4537836a9187056c10b47e7947a230c16087e71481230e51e838906e122d60b08151116a28e230fc7270c3d1b2e3658a40917b28ec519805708620ccc03284d69177015408548b988260c2a45bc70b0a9a164a45ac7090c721b02459c681138a26da365c6cb158e1aba458c681146915be176856e915f000c16748ab94820b0409648a9938626da452c52d108d086651b821d14e60862451c05f145d226e1c4879891330e243ff4895947e1d6c3d384ce896b13f425a488b918222264f689b690430ad4154467b873201c408341f58cf607d451b44158b9a1052229c9c308a60b0452047ff8582104418347c185760c3a396c1170232293235fc12f059510e630389710ca9018e521848708710186031806114751aae1828aa1061918be51e87ff0d7d183631787c08ad318bc30643fd90421cb21e0c3c110420ff2203c62f080d140e4108502870b0e1435543b78fa60eda1f7c7d307dd072e1c281cb0ad233521f8c7d307e11bde3e986f686930e141a44327870a0c9a18cc1cb070a0c62192c385064919c61c281cb0ce114ee1c281cb0a7517b60e583850bd9179e1c281cb0bcd21fe0e583850ad2333a1fdc38503960fea1f4c38503960fa21e4c38503960f22173c38503960b9a28bc3850396145c65446e780161b9a3a0c62f0e81122631784888d5318bc35444098c5e10222ecc62f0bb11cc61e087308e5f0f0439743ff90420ffa202c8211bd6101243dc3c11c2d21e61e08e1890ef062c0c782a890eb188c6438c9090e7259c4b68a4e8dc31b9437082ce90e31974563865690df072454681d090b32554360484b80661e3241ec34100760c3241dcbdb0baa2f62418c8c10f061ac2417ca39032220b613d825a905728e413e80c50cb120a60e58385189a0fea413c33d067e293225dc6790d0228dc0fa827b0975209651d83431b1d207e3178e390fd61cfc35485d9103b134431284eb103d1b6e3618ad10c3d19ee33d8a3480170e1436d88251896208c40e800a904b0d24005482383ba30da1e0ce1111a6384a1c2c3851469072e0e584ff078120866f7838b1bd9207e7518344903b0c9c192425794720314140825680a3014401786b4903709bc122884a8f7f28e406287be902b27bc46689b681b70aac29486170935016e07180db06d100c602d80309023231c4db47b385560a142fd81a2806300c435a44f98b9e13e43d9880595761652401c5d10ba6293a162ca3d058a15342b547ff957a1472027c02f009e1ad23fbc42314811fce51a87190bf60702106c699041a1a9a1c5c38b112a28f23f8c0350d691fbe1c082ca8fdb11fc23e47cf947209ec3e747eb9c9238bc71947e998be07ac630448f989a17a2188c41f091e0b9217dcdb11b82374a173c2fb05ce0c423f3c9c314691f9604487648fc7362c3f0cd5f1ae9199662f866518c1077662f81dd18c11f7e30086650cb51f767118e32840f322464841f18d8e081c30f41ef83de07c415447db813202fa12bca3904ca05e412b41bd909a06f442147d999661b8465a45f584d2098c52645c18bea17ca108c2110b811f5e5178281020d1f566e28dd68fa7346c1618d1c8fa328e414087cf8322094a164c2c905591f3613e84ca834719540d1865a8f9725ac4b98a4e8f93) (q (ReplayFast.packedGroup 6 0x249c3018919040a0d62545ca390c761b0248fc607123d2a263cf8a3b086228ca1b0c35706c20c72542c2d913652a0e0fa81f30d8129fe0cf85968fc735b451d8d5706861f8a53ec8870b2529de2af85448d9f153436748ad8dae0b2a350c8ad0d41291e5208755148d298642988da94bf0b6c167495392a6199a529ca5b14ee165a13ac27514711fb624987ec84eb098413a825a8c4b24bc49a8a4e826b18942754131860e0c2c098813488ff290c23f849308f1120e23f8483149926e63fa88a11371207e530881e9053294c5cf88288c1b2984306474794be1d1a0e5cb9f14a6072a37fca5f0dfd141652f850486332e7c18c4671973e294c338453b973e294c29d45ed973e17b22f3cb9f14a6179a43fcb9f14a621fa1fdcb9f14a60fea1f4cb9f07d10b9e5cf82e68a4f294c293451794a62e7c28b46e794a61b9a005ca530016320c64d44d194c21342275ca6109d5224652f8da08f7b294c64047b194a631fa280ca5f1b45010e2808043061d140644885010b251b3e44887b08537075c14d431d94861b3c5488472841b0834226410b863a042a263c43b098d010e1c580428da31b443de4a7b806a00b253cc099021129de1c5830694eb04fc09d415782ae04ea40eca610d522072539c06f06dd29c65298b9f0bda149c41183fa8dab1b541dc4a6f9486270c4d64a6b953e0c12157c2cb08260abc1864a6992e22582532c7270ce61e22025c0810096241228ec7570a39298e21083048e9b35ac3a68d6c94c33a2c4fc8e8c94bf365c51f880d1b31188e656862294bb290c46686a28eff121c52184910efe2bd43344a5b8b2e2adc2cd42118466084236bc6d7045e28da52cc17f1465131e34c84c70d4d295e09f876694ab28f43fa88870d79294e63a81f518ed21d651b8c9f195621d2441ca43110611c2528c127021128667198dd31431292e01e83410611289e1608761004a0c1a49bc8e31c6d05b60b8816d0f0624dc5208411144d292627f830691f30e2447c4a4794822494357432394820b041914a458e860eda515ca41058228aa518ca3904fa260c3da4a2b890e0f52021c0430b2528a6160830e8d97290449286ca944f121c16083a107a92896659822b1969061e13e818704ca031425b825e9447211c575884494172e7c5178bc510760fa21e4cb9f07911a0e6498ca7141507d60fa86831471288645e8d78943f28f4448854d0b51018e24383a100c62a4436747c993521f22441caa908ed1d4633e867f05550f261e482e710762f1a28eca3d11061472317ca3d0c5e1d442b9491b8c8217ca48cc91915ba246a50ec02b00960c2a50dc3b9197a334a50cc5031c45279609f83cc80fb0da403e8370877327941dc43b793ca0eda1ddc9e507751bbe4f286ee871b27941c64a17868e19443438a3484a728e413d82528fcb0dc41b682bb0fc91216240848513b90b9624282e48f9f28e425b87ce942b28bc02f87d69427290c404869c94231c2c3814a0f9196266a103ccc10c4618b4103482f8eb61f6a370c6e114691f3e51c882f14f21f3a506cc5f0cd631823ecc7d91469282e65f8c870c3908560d182150cb528264898aef1229278e71f8e411272278a304c609146908c6118821c91b7236c51e4a07800a0b3a052ca3704fa086c0528216940b20dc32840e381be038c1834a0394820c8c20880af815e0f524c9c4cf1115236e46d844c90a728f44298992940328bc51b809904fa14544ffc07f0435136651d841309b127f651c81930a1d27d604c8976887f28fc3d4435d94760ce4535832c81ef03dc233834b147a117c2378a35087e28fc4068001146a28f451f88870a9a1af451f841d0f5220dc41a89ef0f6e0d724f7c6850d0e0aaa1aec35d136d27ae30b85f293d319e440a43eb886e0fac4b045e1947e1e7a211c423148225c22edc5db0bc214324f2cce10e3e337a192c325189a31524f1ce3f115e390221bc437132228ea34bc69715de159a4f0c927147a1e0c2a5844c93bf06dc16741898e1210e2018c18900611a0e3418a3493bb076c0eb8a4c8a8b151432849db90862b9c42249d98b7e1d8409d498d9b6a391c6e28e371bae26a447147cd8f9a28e23c3c7270f0d203e407849690bb13dc4c644d390ba134a4ebc3470b35273e1b283749003200451f49938eaa18ba4c6c19d10e10f8651c83e114f6096a375c9cb097d1ba637586e9196632d46558c9f152a327223ac761090e11d243cca411386159a0dfc595037e164a415c1f310551f4e5e28b9f05cd1cc64c98a42880b2634520425584aa1b021fec3fd0e610fbe202873087730ee41f74349869231b2192c32518dd1cc643c873087e321e4714438f87e21f4c1c78d68927f0fc46b248bd87e2358a1ffcde707fd10de21b8a328e3f1c7c51a47db927e28fa3bdc6830c761c243bd44ed917a13b2010c0210fb51f9e24887e693931e9c51f4031818600c22e2c411084618ec2e2479d88221e722a3c67f0a8e19423aec2f30eb90d7e006835e938f12444ed498582ce26124e0c80b0f5d22be1f288ae91ef23dc51c486f90de28ca188c387062126f633e85fb0c6a17ca3afc2c314521d7a2f7c3850bdd26e651f88870ac9043651780990219257e3ca89b112bd26d616c82a8930f19dc4c346db8db628da4d9c7a90f4e0aaa336c9ed0cd9043e517810f14f604224a1ca2f0502) (ReplayFast.packedGroup 6 0x29043c186b1148e136a10ac2150d6115c65218681138a19a21cec5c30ae20e7259aca2f14f22cd25a5c7110e052d260f182ca88870a1c221456792e2231c2b34b47872a130a5a2c98f149d055609e815500252d0e111882695470e5423449ab947e228432344b58a9a12d221ec67d1355065621e8aa2831b06540c64b4182ba0dd256bc48f10df208c568478f83c621ba23dc4f708f606dc438454b8f1e138c2a589628d871b0c3628ad7146d1036249840c967f290430189270d65172e2e5821492431574421439d9242248c1ce4b3d8eea1dcc19649f58e121d4436049039922240c55e428d882e0a32247c5ef091e1ec21e1c72707851706517811313e9047e30985c081f303e408f835c831b06341544b298d021c243604af5990e32445948a348cd319a457a8666967709443604b398e161b0259bccbd07750f7e5ed8bd9024e0f7a540cdc115010f7e4ac83df1561185e51b89f70c2d17e60b586050bf12cd609382ca96671e7c51f4a1f95ce287a598cd8f0a0118863108d56900312dc4008a42965f28e40fe80cb0f692b966af83f9947635b41a18ae4868b0fe41a24b2d8e161c0a580c5bf16012cae24889c506392ac65588bda95ff1b5457f81ca9603031458049e78e0e165a375c9e70dd5156e49f8d7883f307e42ad4b0d8e5e2c32594c5f10fa517e633986d10d5910062fc85f287cf0f9c200464f9306193a580c26502f22c02593c2e70bd12c966c787bc962f36f43a4491b81361ada465c9d514c120b651c817910591a261738249178d184646586890bf2184448d4add8ce62842085c31b02152a066e98e370a060fc253dca3f11421592516c16f02d2236a4ecca191c851f964f888108dff260c43f8a2e8ddf28f41c487e48027005c00989d88d1b1c4434645f791a219f42fb438f8dde0e3a1c6c38d071d1bde37786f689a30e3437b43f989a20fe21f3c4d107cd140628086fe937314046db47bd8a0236d21a4c3490f790c9619287bc877733641dd47b198d61ec209fc13f0f99264e4048992880b2a0420248a3962e290a449cadd147111d623a8a42830f07cc0c3406380c6290a415c89d14760e5445088a306651c764158a388043007c01042718e3e09c233ac71d112507de1d481f68187231433a402d818600b243fc9b9147d1b3e3678a3c8f2f1e5c51f43eb88460faa0a3c609028d0ebe03083ae8a2701845168512874b01841d24185830a29ea1dbc87f076d22ee3b08b168c3f28bc08a88ba8c2f185c30f46258c4a390202ac055024e0e6230fca370ac2187a591c2c705592c8638f82650d810f7e1ef83dd05952c7e389870709d12ab65568e3e963b124c4ee48939126265253cca2f12ca29e249ac21700e60872021c043061524be65e86d48aa338fc72089351c8214342ed892f0aa11f4e3e98682931b36f46e043b99af21ccc6c7860d0a0226320e5c1cb07712c6e33d8412963322842b24b17890e10bc18e4b158f06247239cc76108e51396272873891e3375c478484f8b62213a589ca3b08260b2c1638336962328fc3cf4b0f917e2904243842f134d2c364d48aaf9c5e290470e854f155d1f1e39987c696171d8418e45278a4e17c217dcda905f521fe643887e9613108c21083eb117e2902583c9e710e509264dc8a3e848309041248216912336344484b0584fe1a6a3e9caff1979095e3e983c904ae2ec2581cbdb024e2f62540ca4107aa2a041e74a7b819a29ea580c28104bd295e0bb8a56915f22bc1ea4ab197b228c60948ab0898f124424384c68a8b1514155413f947207cc518815b027d2bfe3168c9e95fb22fc4b047438e860eda1f1ce3f1c8214341f283e30b9504fe06580cd130604fc4ec4afb807a298a57cccb3196a22b611588ac8ed324943b4891c83ef05dc0fb478b8f1616aa559c287020d0bee17d8502845f32cc65a88eb045e08ac313481f8a060fc439fce37103e1cfc7118e1f0a9e2aca57bccb3196a08bc115841295e30fc471b475d89fe164a3a1cac70e8519d633a875c95df355c51d8d6d06861d1a53fca7f0b2522be49c88ae95d31f4c1e487bf17612b966ba8acc95c728fc3ca4ae185ba0b2a56fccd707752b76339870b0d912b6e194859112c12b66032890495a331a43d8431386260c1a567c33b0f812b366c5889086270c4c182439d873a1e0a3d5c7ab147d2b2e41e82ca85d30cec1744aad955a3902478c9a9155d23be2938c928ad723c4477856a958f149c30e4633880e13ae31984ea958b35846ba4ac38a06357c6e98d751b822b066c588911b61139e27389b6957f00140e34ab591c639e455a4abd99a60ee255dc2cb08260ba255cc5271926329a55bc03d06820c2a338cbb1145e2f1441d8670956b38dc559ce470bb22072558c12b14991f8e3f1889094cf0c3c533830c8bcf179c1db4aaf8e66238c3e3c7c70c192ab61f183e505952aae71f89291c811d7630b899a80b30164061875c8bef17dc309891a83ef07dc52b402d806600b2553c7091469274e4e989cd149d2a8e15585478aba151a459c8cd13da22ca3a3c7450e8d19de33a867705552a863aa890091b3236451749ad948627144d645d7946a27542eb4a9999661b5c65a4a97947218ec34086c0952b057410f4a89947e26ca3c3c27b146d1a36346878681ab03541834a77951228fa345c68b14ed2a464f38a4e951b)))) (q (q (ReplayFast.packedGroup 6 0xace1598b22839720a4643861d0792123c57a8a350daa072c54c88eb000a1fa221ec43d14692e8651f8a4312a61a4434789b2973f28fc3fa8a3f018a28bc4438a7a973b1c8c3814157827a055a5cdc4870bfa0b0449483d6973331345198bb1107629c2105c20b04261ab2297c1910a5e28e25b6c6090bf92da6134825e96a72a6459c49eb9c6e1cdc4f54a6f85760c32115c9f913da220a050c22b0141230652188c114dd2ce631688eb146e000c51282ca95d3290445f892a94db290c4fc89f708f207cc51b49a3864a0d24193838518962ba461b4033819200cc4d141cf9466073c53681d0966b28e431d87a70f522e3a2b0c99106620e4c51d41258ac227dc0924b298f4e1ea458cc2850a52258258bca43092a290c25981f308f12a9e51c81f5154e1b0252fc66514be1fa2463c63b05fa094c5194095918e02523b4c9910ed12c361d180030f8527c6520860712e209e41428214838727e44f88470812b270c3334085810a025435b414383aa050c0e1433597b6145c5ec42bf857e0cd41b342799482181c4b8827895ab38746e3872512fa2c32306cdb11b8e1c94397873316da183243cc43716811a7643c8a408cdb27b43368ad50d392bb60ae88de95bb140c58b8dd48f0f28cc0ae86150f0e0dd2547c5db0c49074e143805f03a52926517872b0e46139a4fdc4ff0b35013e02782a88993290c264859e8ffb0bb452443498692317c1928327186e2a3c6304499946e27ec24c434f947a1ff41a744298fee10a2022c4ff008917565a98a328a7714ec51a45178baa2cd20e5c1cb07f70fec28b49a38022268a228c15f08a117e60b985f88fcb20243f247c58f8a2902400c8011465125e24b8a2e945b2da4519433193220cc24f3cb19147d1e3e5948a3882ab1e3c519400f801e05521e1c3c3145d22ce59c8a38851b0bb414647fb8e4e2b72351c171145914763fc88b289e7147451e4013801e004a238ca4309e611c2333ca430d462bb433343d187a228e20fcc34d03f10cbe3d5832e820f09fc083468b8ff61a2a2a3c7fb0a8d1f0e3e18dcc84eb28e40f982748cdb19b452148a78a8610ca011c01d00321fa200fc023003e1fa240bc8170f6d0026453898f00111d4e2e889e689cf183c27345538f421d4a29ec53d0aa52e5e4b282ca972b104402343ff87fe374c6ea86291b561d225c9ca350ea22dac34c4b918e2229fa4faca390c7627d25c7c9f514712e3616e83a2918724244214339946e09ec461433794760cdc5368338816302c410e44db92e2136a5c5c9ed10992e2651c863913e92c1e583891c89cb0e6c27283a4970f05c45c144ef8f6613bc3358656970b0b0c1b447c39b9e256c3e14b83945e105416785570b8d2e0638c843896ff075c0f3835896fb0b2c3b281eb06b12dee20b830896f328e438587510d812dde19d830d0f552d4e29581cf00ae2d4a110c08b00ea0882569c44104521cb21e8c4c515a60f425bacb41150e07225b9c15d06e92dc603e8ad906e1103624a840c83f3021c0fc47c58c0e270c358432f8eea1f141974a29882228a25b7cdc70e4a1cbc3998741068a04d42ec8b6d9c8e38dc47189a912fb26346ec457594760e542ba8a6d066d1fde4be87f696d712444e1831c8053028c232802905952bee42f8867149d1f061a08afa89f3223427c40ff81fe1f0207cca3b01f20cec30d4a038c5236aa46bc8d70a1122a634088a8892f0a1c2e0435d94820b0450141259142125a021c61b0085040607c88cf024a04041ae48798c0e21e25b0c07b16c100c617b803096d307540ac81ce93cb27945204b6787460f023aec369060e0d1c3ae4b6580fa04b2445c9c3111500860108225045a2932445c80911151b26519817d08622002108c1c104220b3a300ca330862017c30045bd8b7a1b22198ca3b086e0d941978a9f0661207e3de8dc51bae1c044d483ef1b6237046e9881e8a7328e4132853896c70aa425389a390ee268a5a8ca3302f22d4246eca3d11ba0daa5b0ca3d011623745594ad7870a28cc6268c5515ad081e6488875195a081a087ca3f0f2901e65af810f010201e41b54b5f80de01d41b5491f946a1c6448f4b498a9a221c2cb4aff94761e7a559c08b00f60daa534ca3f147a221c3fa8a5510661592509c2fd14d11f4e0f18a328a2f0f241c28c5515a2324c28b87d3146927ae723881d8bb220724d6c67f0ca1212604e88488a7714ec57f46258c4a38fa2a0ca2f01362aca0ddc1bb0a81154e2a986508fd3317c6308a330fd22d22083c09d0b6e041a4a9ca431012167a4a4ca4313da284a400c1d900ae14aa2ebc8851291065e17681968a6714cc32d419793d6290c51a819711a61fe44d6419793d6290c51a89c50d021c242eb8431032e10442058a971002254a5aeca0d07c52d6e0a584fc93d727ac51a867d0cfe28fc4d949eb8bae1c44297863b074210c436084b70822102a057c0af0799114622889ea96b31f7c2324b05945e017c27a8b0507312d0613f8b408f1f05643c745d7946a175c33e867f16b1175e5208a350e1215342eb4b59947e26ca365ca410eaa1b2a301ca4112e222fc3014b578a0a1c025aac15d122d2d4e0ac82ca96a327740e74b4f82fa1d940e9403180620aa25a6c665141a0b3a334c7090c0e196a301ca410c06249c2d54601850e19222e1ca350c02196c10980a089b7) (q (ReplayFast.packedGroup 6 0xda434089f906020c0c18b8079066e0ccc3ba8437134e222c457891c827328cc1488a35147a0c4451f813d0a86089418b8a2f1466017c51e82c1077201e409c43b986660c2c21b8423165104f65178a3300be0a443858a3d058228fc2cb859309e204f42b287a7072a1d441dc8a3d00f229e42178a3705b224c21dcc13906660c2c21b842d086a108c1f58b19119a1edc04e894311f628c423f8a36862f04f45a34225947e10bc5424139882604e405182a9085e0c5c3be413d901a20242394139801e28ca055ca3f0eb228f41888479146a28fc3ac80ab0846108409c84ff0f1a04f43a887a6827b28fc16c88fd0e2204f416c89b3127628dc0ad8a32827b04ec304813d08260f5c4d9413985b223f438886550c1204ec4d9893b146e056c51940ab947e1c4451e82c1060e0c3c27e80ab02720b6447e8b81036229d41ea83b9055624ec51b8a57146504e61e684050c12023425a86810ce611c451b8139092a02644138225043d12d651f82d911fa1c441eb87da891b108c208896087af150c3db893b0d9a027436b821e81570b0418788ab08262e0409e8a7501560f5a23cca3d05820aa42178001164611cc23e807d119a202426789f9136e11e43b184210362155451a447988f213f44558189146911e6466842308220fac26f83650146119420982cb087700e418643b9919205745cd83b887ab27e44f6847887731dc448b4009947e1e9c3d483b900120b6415589c10a8628d2004c63b048e094405f8a3d001228fc521848708e6203453d89ab12a228ec3d387a907720d0c1608933070a0c940058d6d1aae1d641a5806d1b7a377c73c8dab0af20aa44c18bb1004a1ddc5e2883b1102223c3ff83070f1a30dc4148e4f08462d2c24787230e4e1cac64b8875146e327c37486f715ee1a0c37e8e2f0776141431288bd1af2363c3de8c870c3a1b546af83f91b62207c5b78dcd1b9e387c57d88bf0c610ee63a88a348013002451d879f147d0d6e24884870ccd050e1c4803f0ec5002651a863b147e09340a1825114660a4400488cd0d022844318872306aa055e440815686a3148c4d94335868e2572148c4110862102a0a1c8f308461c2c0a180bf147a093411f82c101aa0b4c1a3854305c20cd404b841306a228f424384910d020a421a8c0bf147a0b041a8838b06a90d462118a330d02091c1838367004a022c03a868d13320d421aaca3f1012279a1a8ca3d06d2204c2178a3f13da26821a7ca3d091a0df41b34097815a025c0e74335817e0cd451e84230bfa25c219ac4230aaa1a0414842e1861e0e2c0dd42d393f6294a14bc0b30156073a148c9ed14b903561c480d483770c2c27f861b0b29050e05f8a3d0ba2174c0a184230c7625ac4b88973058206ec5a5872b0b5a293c51a860f052e050c4b585d10ba618ec0dd8b4b0e5628d430785ad0e22182434c858105210a5e1e682910e2202fc51e85810d4e10f414b8785147e1ea425e4291947e20242b241bb8d0228d20a1c1430dea28d451f86430c8212f40dd85810f5e25120a1c251028628fc00488cd0ba61744148828d14650a4631887a90f4e133c51a8a110b5a055c40484c2837728fc3218641097a130c2d187b71289055e447886d09cd050e0a186910d1e28fc4d941438286160c388863b0e0616b451f88090985050e388863b0e0616b42d08655147e1ea451f8809147e15942c087a70ca20aac2fd8a3481b7150c4e040bf946a02fc51b8a3f0f5219cc4e4868b01b502fe5cf8247049a2e8411c8249145e28fc44380cd04a21c445718a350a9a2d2445b84b5172213c427f863b028625ac4b980bf0a9a0334128816302ce0b6433e879b114608f420e889f0c16113c4e68a54817f0bd405f87a71366159416e81570ea206ec16788a30e0610ec11e89cd089d02fe31d8a3f0a9a11fc388888705ea1e7c3d389b30aca28ec3a8811105221c0c263809d047a0a942398b170f9602fc4e6835a8287050c1268251173e091c5d0823f047209245178a3f019a032c5718a35096a18ec44388b709fe355c278854d17221c445a4847f1cf22ec41e48385064a002c61b848f192e1ba46ef8bc705a6091c1268251173e2e84124823f145e03340a18ae3146a28fc25a86750c76355c44388b709e215345c88711169211fc73c8bb107920e14192800b186e123c64b86e91bbe2f1c0008017056e1d444518a770e0636f46d48e4f047a18a43fa85e1083a131c51d8d6d072a227c44b8473162e0d0c06c8e2f066218944b08b19117e1a2c0888e1f193e21d404e88370dee295437e89cd0a0a113c38082e10e5e1f1c47189a91bae37143de8d8f1af222f41dd8683146620a42ba89591562104c20f84a3016a0f52169c2a905b2055c17a879f0f4e26cc2b28a3b1ada1d4408881bb06861c0c263809d0d7614342398b17193e21d46de86f70c5220dc71786fd017e36a41a785730a0a0d4470f870105a61cbc1aa8335059a170c5034335872a28ec61b8a331052017c2ba833b06690d563418a770776393c1aa435b90aa29521aac8bd077102fe1ad831106c20d543c6833f104e104c5188225017d29de2088a7708152b8e28e8a34828709345d0823f0472092420e8395173e2e8c51a8a3f15c6178451d8421056e2adc443870b169222dc27f8a33084228ec517805f02862bd25d1c6ff03ee28ca57aca791625) (ReplayFast.packedGroup 6 0x1ac45b5842f02b60d6c31d4449889226ca25aca3b00de00245208251049a12d4176863b0816106420b88bf151a2532158c2b1164512d62188a3288f318044c144018c261002224c75101b510d66e683771b9d0fe6030815d11bd01a6727879f00d10f5e4748a6687ab28fc3ca43cd892a0efe21a83be87670cec53741c591421bcc37a86410fb623f42ae89c109ba29ea037c06f146906fe521869112a5035e3838b1f01ad04c6030843706e903ae3578ac90d65035e583896080cf357c033406f80de19fc33e8a3f136501fe4ce87da80e328cc0e7876500e201fc10f409385762dda037ca3f0e16234c0048a41049a08fc04a863b00de228451780c5019a032c2bb809302ba0d6a049c86b15d6283c4d985430f6e14f453f8841107e0eca037ca3f0012290404a863b037e1eac38588d3049a091c11f841d147a024c38588d31482036c2e685d3017e1fec3cf8a3b1366059c4cd85ff0bee057420a81cf000a035c51980db012a0714037876481af27c44b889d1139614ca049ca2f019a032c2bb879f1476024c0ae835a8127283c519835b00be024c4c1842f01ae03ac098893d141e234c48c89b311ca23842a1869882631ea44b088fd086e0cc42b0856511d2028c23283910b0604c45c043b98a861edc29e8a7f108220fc3c1808112390ece3c1891686b72904040896112e10cb606d87da837f18ec3858a3f037e28bc0628b491b5624cc1c2832500162f1c5ed8bb115ae325c374832d10ea043c6ab86f70012290404a80cd019615dc3cf8a3b068635b437e8505193e153c727888b1cf238bc6ef87ab1c3a28cc6268a710d060eec45e8d791b1e1ef45b78db107f2357c1ad80c51466234c3cf8a3b00be1c2c0048a41049a08fc4b88961086e020423280bb012606ac4d989830a86035c169435b986e2e0427b81ca86a3321c29d432d8012290451f892d13660c0632080c2837f28fc06d81bf05361fea0dfc009148225c43038a3f037e18ec0878a33049228f406d80950f561c2c469824d048e08fc3cf87a7136628ec16c899b02ba073c180879f1476234c31d80db1366266c0ae81cf021e28cc1248a3d012a06ac0d481d50612104c19d81c500dd0c065c084ef0fbe196c27f81e303d6009c4bf806f0596104c00282bb059e0c342a483890716165a14dc6410471009e0ae824d047e009c46f8b41050710dc59442398c861f6a039c79f13662c4c4da406f849208e4037807308920872037c07500de21fc51e8b5f15360db211cc217043e11245b041c59466234c588845b128a26cc51d899b02ba073c10b821d00e61d92098ca3d038a0cb42428b70817f27cc395898f0d4102ee5b9899a812b02545214081886e273a034cad500cf0fe46d8400984a200241808a43074e0ea42bc89831bbe28bc5e2893304920e140878a3d1b560c946ab800b15ae325c3748a35189a2e6464986230dee019c5178a431c5e0e847278e7911a60ef41d985c50842387c71f8a3b1ada30dc1a1863b14ca1bf41818c9f0a0a0eec45e8dbd1af2363c3de8dc516de1c946d8872f07f21f1c6af88e31352375c6e68dcf12b60dec43187e9167202fa033c7ab00120c0452183a7075228fc4c18a2f049222840878351146a01b4474880b166626cc4a287fb0c2e091c1808009148609441d383a90af2260c5178249147e2284087806d11d22034115880b07160d4451a870b11a609343d488fd128a17dc5968069068e019c2cb87610b421054013876b108a0a0c1dc406980120c045218239048e09441d383a90af228fc6ef8983145e2f1412488a1021e24cc1c28ad7064a325c00586e906a228d43d48a3d00da23a447e85f7101625143d38dab1aae2e6464986230dee35b451d83430dfa141464f8683077622f46bc8d8f101a220c24a8493155236f4385838b0f420e0c51982c1062239e4126823f11ba02040348075041e1d840e78027004a0dd4185813103be2b62040cc9f0102321c30e40819b561ef46e28a3d062238bc1d08e4f010225c470f835b07b6278c47f895b0daa2b9440f4081947628cc51e83111b5638bc1d08e4f11a6258421b80bb1552278c286820316c20a6c03f80810f26112446e429b85361eca05dc35b1c3e266c2ff815d043e2d440e780bb0cb50ee648b8879123902ee05d896e86b71c943978b6f0f8e36c447183f91352357c6eb86d5144a2c32036ca3d05822aa4513806d00ce0da21a8ca3f0f4e1ea43a88a34862f2bec6e743018012234c180806d00ce032c51f8a2f1012228443f8565147a1444458835a860728d434187fb193d0c060048a3f10120c0451f8809001222844d585650eb210fc44a830305b20ea42644303801220243d5830311a6093437f82a9147a009c01282c1060e18ec0df83eb168228d44de8350860328bc06687610602167a181c3a70b3d0c06348868f136506fe31d8b4a827b05744de4139944a189c475400980121eaa029ca2f00a6294205fc6710da9002605f8a3d0012121c5218a350d02254c51f40098012290c51f89530d0228d2055c9590cca2afc3f44009947e002451d879e80132c4451f8795001228bc06280cb019a02fc128824d048e08fc11c81390472094405f8009145e28fc06580cd049a091c11f863b01561ea209cc63b146a1c2c51e82c1147e28bc519805f027213fc2c981bf068e150c112847308fa))) (q (q (ReplayFast.packedGroup 6 0xfc519805f0d12043c51e830903562c2423246679346332c33384d0897728d45218a3f0cda0b9c5e280c5186e099451984bb12a5199e00586670dd119b661b81791465199e6438c948cb31c7c13286c082ef05dc0ad81d08cab1c2454b462f810a0b2a313c365086e28cc0e48a870101188e519827f02ba2dd230bc2c9077d1856176818d05210efe1cc839511ad0a2e1458393077d1846517805f0a81114e51e838908a60da416182c1125517fe4b586308bf325645818627038d17a603b82ca8bc328bc062827d0b81174640c838114e6111a2e2ca2f018a187a2dac63b0f1d16b6020803f0ca9091e3398705048d168e0ee8a328b432b34448874d0e89167e1b982ca8b3315840c185c6806b0aa401a8b628193225c064458d86f20dcc4ee4257864a0d2419383851896095c61b458185da0644148457580be135a2b0c8050b3115560fc85768a671c7c384865889df27e44f6847082e705cc37044ed9466017c46f44eb946a1c642da41ef83de246a26fc97106b113766b68a3b06861bf2223c07d09ba111c10d44dd811601ec1b7425d82f20972269c20715bd133e4bd8a3e80df28cc0bc806e84a721dc129442580de28ca18bcb8d0f850b9618b8dcc84cf099c256842505c9133637c86fb0e9a35e2264c3c90bd1131e385854d13aa17e2261c95916062b840e3429f98aa2b42075c0eb14810a6614f82930532293a179c2f311f112d60f9882c8953293449484a888f327b43fc89b688e71a5c52043d5922e2bcc48a439d8b2209e2119ca410c0a08cc36f86d910e61ac2181c4a711d21dda17fccab19810bd651f8565101626ca128c4d3059d09363d58a4a848f1c84381423f8aee0a320eaca0d14bd071615a8798837f221c0b2c54d0b39058651f88870f520bd42b2415183061e0a084c9710999035e1ce8a2e819322042b2407f8e0a2e72037c15903aa073a034c9f91085009e31d823f048e0934128800900de0c0c51980d7147e28dc013810900d203345218a41117e1c444b889610f521e9c040815b085e28d42398b6b0c0e1d4445384bc80d304241818a3704a2035c6de8e79047e0934004806907aa24cc5888d6d14760d0c1c2832500162b5c64b86e91aae21d437b86fd004e393c6ef8a41117e387451782491b561414388897112c210dc0a88a330012290406b8a3f1266091c128806f060601fc0848bc5145e1c443d487a714f6290c56b8c9f0d0628d45cc86070ea203242c6843301b611cc4d982d912fd05461dd88bd1af2363c3de8dc50e4a1cbc55789a91bae37346e7895b07462c341bd85d509ee19ac51688708213091c128800900de28cc03f8a41117e27b44548a34804f0934128806f047e091c00483031466035c51f807f162228ec17684310816065c51b8a41004e05440b281bf02c2033402f860108f20dd405184d7085e0ad4164815d021222840e280d4821312d41ca882b09da0cf417f8b7101321244084899301a2130a25ac009148225340e28a0882c305940a88a2f0aba28d43a887b6804f009c0b381610fb5009e519806f04a22c4451d828d146a002452089710e22091c128806f060628cc06b8a3f00fe2c4451d88bf146e23044ce86070ea20aac38182d9141e009c2178b9316d612d2261c40d08e107164f681c4896b15244f8407f947e290445f88091016201c4068473146a124403f84c314761e7a03fca350e160ca4520807f096a27c2261ca3f051a12f61948a41117e25c430389610f521ac44d9890b0ea2283a25ac67d0fe5101e3368a4280cf35b449f8d790df2209428287bd1b8a1c9439787331bae26a44718e371c8e176424483e709d6101c7218e331c46140c6e980671b81035e51e80d7110e28fa06bc0d70fea28fa06bc0d7147a153451a40d7896a28f40048a41117e28cc2b9885510a228fc12485e10aca28bc51d889f1066065c0628a7f0dda1c1c38980d71312113a25aca3d001229040348a3f0fea221c53089d514690ee629e82ce83e31c440f8435b92822bb2181ca3f0012290451a892d060226ca0f8c63b0e05070e45f899680d301a451b806f0012290412882470c220ee451e81c303e21bc451f8a370c220d6c30a86c5060507c60348a3703e219cc51a41f1801229040348a370c2228dc51f89f703e20c0a1dcca3f0d1626ca1adc17302d61b4451a43038abe26ca0e2c06f04a2091c4fc8471083a28f206ac80b124101a62f083d50012290445f806913da28fc40488a9146901a63d58a3b0686355c0048a41096a22fc6268349001635b43ec825106b60ee45178bc505ce2b5c64b86e9146a28fc6ef8249147a36ac0e287fb193e21d437b86fd0a0a01a45cc8971167e0b0c06a40699cf2355c18183bb117a35e46c787bd00d2357c36a8c870c39071651f8a2f0c8607121dcc00900de09441268247047e031406684bd146a11c44fc8a41147e28cc49386050bee0ee43858a4302e605ac3d387a910da26cc3a88543125a26b4219809d08e610bc4cc86e10d9912f60048a41147e28f444387f5083a27243d48a350bee27542a687511366281431743b98e1628fc45f89c90f5226cc47e87510a8626b42b283b9107e2d521adc009148212d445f892700de0944126823f08460d6c51f8a350bee1e9c3d4844886b728bc066835b147a16ac3028a3486b7290445f8a330846290c4938a350c0a) (ReplayFast.packedGroup 6 0x19940e344cf9bbe202438580090c76393c6ab8dbd09820efc05c82548983377c31d8e4f09822024720850d121a14f425289b28983019c6e783a3107217dc3ad88170fb501de5938c9f146e321c3d881cb00ee2b1a198c19d03061a7c17c42559476355c6de80e500ce373418b81331362287209cca1b027218b2072ce3f1c820f8c49c84c1068228741f5882a81a7034c12a8a3e81a7290406983a701ca28dc51f870b00c21fd40048a8b10ee083612484cf072a1502069c65714760394520851d041a034c51f420d946e2904595831d090e083451f41bf80462d7206ccc9f0c7228da069c57d0c7628dc3858061110e002454587f90316063c4bf82a5099e28bc11e87ab03020e540df8b490a821d1408384ff01ce178c08880d301b214a41838331091908362a6870b0fea221c3fc820c8caf1e7c51f46499abe1a62072c0e5147e0952072ca4101ca28fa055c8ef01560fea12ac9850d1626ca072ca370c761c2c00488b31506039412a45e3945e1d1408385e3022213fc4d982d916c5039644387f90f3e28ec3858249083a0a941ca823d0e8a03945a441c3838612dc45989568a5f06740c1865684232d0448941c38a5e28fc4ab81c3075a0eac030879f147610c45a088250e1622cc5078027042200d416b89b2842310e427f8b6305ae26ca0e1c0610f3e28ec2188b4105da20a451e882504fe1c2c146840b0c76217421c899d1166283c30384ff004e26940e1892d0fb5070e51b8649150622fc21784ef16d6070c108879c905328fc3cf8a3b032d20965208291147628fc3cf481f947a0b041b88a29172a01f4482478591de1e1240ec863144520661bd87e89027241c260459d8e16066c0c1859d0b91198e33182e48f7b06f458a42f983361ef2152ca3f0fea0be443f841d054a1392357cbc70b762f1234fc69f0cb912be30384ae8d331a64357459d8a86167231ccc870f7618e235cc85b0d71201664f8ca7146e2cdc1dd81390fff321c56346b5915a1b3231cc62d0272286a306cdab0c1900de01b86b48b93067431c85c88bc7221c38585e3116d1fe60cd818302c91fce01f84ff14f91e3e3978a210e662c943c747df875227923ecc72712691ef60c1859a82ff05fc3de4371947a0b0424383708f7b05e445947b7918a266a1b4ca3d0582121c1b4456d84fe04243038971086e197c2b684648f632f1c1738c871922329c51a8a2f039624bc581822e8013002454547af83e602923cdcab70f55178e08d81be8bb7176c28685e30c491e661a18b248f1f3714473881c8f0b329c316473f945e28dc04c873e87eb0fd4183475791a62522221c443146d1d364068a3e83b30dc4467836b068e0e2c385859280ef25643f4405783b2015c03b4745804e13d2348cd5f0d210596385816485230e84148473f93fe25da390c4ad16d11c4e0408b28846328dc2498230800f001c3074711948a04e41db43cb9ac20f2a357cb250d5e1c1e3a68d748e0b00cc154433589fe27ec19a85608ceb0cec33a46fb904e0c2a15ec33b057a0c2a37cc4b70742102a363c31b163511ce520860713a225e423946c38d8e2d0436146f58c12181c520848706451a3e50d87e287930f243d88c4d099118b66438a3514361a3c3168c9f158d11de24889c308ed1bce2498495104d170e2e181c10a070b3c3c18aa087e33714392872f12fa37045b789a91c7e39041f889390a062c346e946f19466017c14080a28ddb28bc5e2883b0bd91b9e568882305cd0fc61f8873e8dc32b1c41185ee8dbf10dc21889608db30edc3a344ed94660a0427646d78d1a21d225fc4bf10ca218416746d5813a15742af8a2f146e09f40f982168d9f28d42a689d5123d0ba615e82e887a70f4c54e83ce8d7f28ac05786be85cf0b9c3d88c4d164d1aee35d8a3c8b470fec47785a3186d1aee3ab89d5143e1b3a1c6c6e7071918d630e868d0dd221d431a40738f5601ca05dc8c501750c6625d83188d5f36443de46a79b2226e2280cd910a011a866c789b8899b24fc2664699927e35ea34bc8bd09991a4645e8d7a877732fc1dd468f997e2af21a4c349192d002e1a4800a864b0c9464a468d864a325a30ec325001517c641485f08bdf20a430e43fb9052324a1e4c3c90bdd0e161e4838485cf0b9c2f7435187f60d42129c253147107be00681ee85230bb414842bf857e28f229dc3fb0a7503260648a3e8aeb15d4519425d84ba28e2344c99115f912d625a8a388ce327b4536466d83e62a9a019c2ef0065195632a8a388b6b16d451c4267870e099a200c8c50801035645080d4801f062c007417382d605ca333c48f1aae28fc3ca44d398aa04e4568438d8dd2134a12bc2571996199c64b838d15be321c103463595be0e32269c4d30719123e2478a3f0f3d12ee1738384891f123c66484d10cda31341a4448f8ce212ec1938325001628d46438c950dd21bdc1038635091d1a0e04480f28c6b0b9c5e38a65146e327c6558cc102722b446268c5482732a640118a0d0271114633981630c6a17ec2284675857a186a338c4bb064e0c94665866d09a112ee25d87aa8cdb002c3748c871929199e0058c970dd112ee25d8385064a002c6438c950dd21bdc56b8206897712ec333866d189a0d22336c2e7178e18ec51d866d001628d464387fb192a28dc64f86e919561bdc6608af7186e0b9c5e28a3704fa)) (q (ReplayFast.packedGroup 6 0x346017870b147a15344ea87f5110e214c3fc88db0c0a1ab411b82a4806f1e7c51b802f038609fc3858a3b006e0d341a580d102fe22fc5458109004e04c40ad803481a3070c13f870b0c762a2c5418439004e21dc27f8b630ece023445f8131021100de51b802f03861c2c5b5803701a205fc45f80610c7625c4303856d0d6207040a840d196d61c2c31d89710c0e21744ce835901a210cc27581c10a86084c1ce82ce81a3222c18e4037946e121c445831c805f28fc017892d130a26ca017ca3f148203441d480d3147a1c2c030802f02fe00dc588834d085e28ec25387f1001100de31d827f005e28dc030817f0c8a290406880d3147a121c160870b11662a0c3cf802704ce097c51d826101ca0e9c1d48035084228f424382c100c2202422e879b02ae16e42d9850711d20dc403e803682af28dc500854108260e543d583d681cb220c2498495128e0e0c1b887c100fa167a01bc37b059500be52080d11c5e0ea41d38c4d00161abc25d8c550dce0d243748d570dae1bdc51b80d3147a121c6d58e1f0386393c6de827f0e1630dc31d800915162c9c541879f147635b41a186fd0a0a00bc3a6845b08d60d342178e791bbe129c43b8b630e0a01445d880ab100a28845928dc5099e0f8c556819b0e7e0cd42d983810a0d00be52080d111a6070c31d879f147617fc3858a8b0012034c70f8e4f0d5e313425d8c550dce039473c802f0e5616ec39185a70b7216cc01b870b0386393c5208e1f01a603440048a8b11a618ec3cf80e51cf200bc2d985b90b4e1c8c2dd872b0bfe0e9c3578c4d09763154373818f10ee09541984037898201dc06d8a370e1618ec541822b1476002451e848705820184198825105de00dc0ab82d2899f1c94397860d0f8e1f8c47189a91bae37346e7831710c605ac50681c706a113061d483a708a709543824331946e1c2c31d8a831c5e28f42438ddf00ee1eac06d883b045628ec61b8b270e16002400583490dd2355c25d86d70dee28f41608dab1b7a2ec4055880504a20b4c170834706760d0428887310b322d7c1f183170fd20d440334255947a0e24043836884a318ec4698423091a14bc43689b312c61e842fb849b068e0b3c488881d11b901de28388e913ce0dc44478afa805f36ac6b68c4d00161abc25d8c550dce0d243748d570dae1bdc51d83430dfa141461b8b271c5e0ea41d38a3d090e36f46ef80770ec22d8c382802f09fe2ec4055880514422c946e287250e5e094418b83e311e109460cd82f90b2a055e1a3851080ef28f451d8a2f1bbe36ac6b6800b06921ba46ab84bb0dae1bdc1a186fd0a0a30dc5938a3703de07e41a38c8717620be4648825500ee201432440e5948228dc385863b1506034411588d3038617fc0698809136e26fc072872b0e4616e42d9850715f623a41b840e59012290451b870b0c762a0c068822b11a611741d38a2f01ca053651782d70886057424d882e81a328dc068870b04fe29040698a3d084217f40bf833081a328fc38580d3147a18ec0c18a41090e070c545867101a21d34128863b146e1c2c5418a41029a1c2c520863b1516034c51e80d1069a0d2c3a68487038619c422f88cd0bfe0394517872b0e46055c4f3414d9516034c51e8e79001209fc068834d069621dc12f8ddf03861e7c51d8e2f1b5635b4626800b0d5e12ec62a86e706921ba46ab86d70dee0d0c37e8505030630dc5938e1f1c9e16ec6438c91100a28845928255176205343d54251945e1cac39185b90b66036c4f3850704d606044d9888f0a5217dc2ff8250866318ec0d7800915162a0c12f419d8ab61e620c1c19d030614bc32e842316d909566d58dbd00ee1f8c6d8860d07e2006c1f1414d8bc20532072c06104fe070c51b863b1482034c51e870b15162a0c3cf8a3b10ee23343d586af0976313462a86e70dae30dc5938c87192220144db800904be38bc00583490dd2355c37b8dab1c3e16ec1458a01029a2ec419880770e1600246de8d57119a13041df8ddf147618ec1608e4f099e039406e8066829b0b041c480ef0e0a0c34007841281bb37341bf8dce81a329040698a3d090e28dc18e88090e162a2c0e1863b150619c44d389b7137e17fc0648a491bbe034c51e8a410e162a2c2be82350622121c51b831d1012018413f81c30c762a0c3cf8671134e26dc23e84950fda38bc0048c4d0d5e30dc593800b0976315437383490dd2355c36b86f7058236ac70f8e4f1b7a16ec31c85bb146e2a0c5208a3d090e11f424a831d1012269c3f68a3b189a1abc61b8b27001612ec62a86e706921ba46ab86d70dee0b046d58e1f04fe018417582c916460efc06880dd08a503465d883310156201412a851d029a03445588c5f06a11476379851d015e28745cb82e08c7321dc04d81f90f56321c2848bb10662324403b8805098209522beca4101a628f42438a37063a20243858a8b038618ec5418671134e26dc4df85ff0192292435784bb189a315437386d7186e2c9c0698a41147a121c51b831d0c761c2c541806104fe070c545879f134e002412f857d01da114a2becbb1015620144048671136e0cc423e84950fda38bc00583490dd2355c37b82c11b56387c2dd8077099e1eaa28eca3b07d626c41c8833284ab28ec0728d571b7a019c12a8123062d01de61b8c9f146e1ec403b8005186e2c9c64381cb158e) (ReplayFast.packedGroup 6 0x327c3c242098ee6264448e8209073d07661fd882311dd07461d08a7683872f141738a2f1076282c0e0c4bb0dae03940ee8c3707f620120cdca41117e136a032c0650875060e6438c9083030b9c1e48bc503f22ec20baca430d02254a0b2c0590aa9055e13d802704bd0546340888a829b1b8c25f414188ee1ac2072c8ef01c904c633e8641165904b651f80050f1219f433f89b2822b0a8454840ab994e04e203bc2dd03c619ba002c0050cfe19f451f89b280a32b34353404d81d612445c24005805e0012024ca43090e2c2a022c0270d8100be51f8794800b00144a98a3e800b28fc002892d130a26ca008c04d008900160028a3f0f3d001600288bf005e070c31d897102120a8c51f8181147622fc36f870b04fe018445987a7049e02ec155854301b6144c290873b073608dc1904005800a1e7c51f4005947e00bc385863b1676001451e854d1476290451b827f00c21fd44438a8b0ff2279c4e48565049e0a941068a2f074a06041ca823d0a361d14083867b0bc61934207811100220e9c15b8115076a14a403984910261001651d8005147e00bc385863b167615345208487146e01843fa888715161fe44f389c90aca093c152820d145e1eac1ca823d0bc605941a583a702a21dba002ca3f1c5e28ec5208a370e160184002817f03ee01241a6842f094e1fc40044049800a09fc51b806102fe1914520842114761c2c31d80510f56018413f81c3005e28ec2dd80490e162a2c25984ad1482002451b817f0c8a108416081810f4e144c28d849d00ee150c4d985290936057431181d10d8e06a418540778e162a2c0c28a41001210840bf827f03360e9c3b785fd02ea06c40a64051945e169c06d87ab146e2a0c520848705820b840c089b3082614a42fd8ab316be2a542f9400b93ae1442002ca41090e28ec017870b0c762a2c0048005145e169c2d980db00161d34230834d0696141c0c189b305b217dc5b187050a5a0cd2005c005145e377c62686af186e2c9c6b6800b0976315437383490dd2355c36b86f714760d0c37e8dab0a0a387c6de8051100a28845928dc50e4a1cbc3d580db0b6616e42d387230e561c2c017863b1bbe2a2c1278a410582387c0e18e4f00c206043d389b30a5217ec24d85f70bfe17245a083a300ee0fac6eb880905c226a473c834111c60f8c4f54051990e3242002c0ab0f5616ec385863b005e11840c183a50a360a3c51b8a831482002451d827f08ae1cfc3a680c9069a2a2c25984ad049e121c1608061000a15242a1812d05a200cc47680510a5213fc0988405059604bc1ee83d9066a28c40ec412d885e0b644d94005805e28dc385863b150629040048a3b04fe115c39f846103060d2c1a6874d08ce2a2c12784870582070c00283a50a3612745208a370ece18240a086cd053a08dc4e382a709c900162178b630e0a014427f89fb0b26101411e838b052e139409682cb0546108c00284e107722ca2055c7ab0b761c2c5458a410012121c51d8a3702ae06043d385130a3e148426a873b01560d1c2a4854306d214440f788dd07620aac1c482d90bf617dc5b1859d0a5a0b3c27f876b0ac2288c11e82a1073502ae2dd806104fe070c0178a3b0e162a2c12781810a26146c24e8157009239e46ef84b3095a31343578c37164e29040048d6d001612ec62a86e706921ba46ab86d70dee0d0c37e8dab0a0a387c7278dbd03360034019805117620be41f180ab062e20140e041d9847a17aa0e0c7010f1d066e3858a4100122a2c31d827f02ea066c47e8a370e162a0c24989b3058228dc16b89ad05520274083851513320e541c880bd11d2257a0cdc47505ae1f6a0bac1630bf6234424d843d0d9a057414e871312e6271a0abc06104fe00bc51d85bb00921c2c545824f0c76290424382c1146e00540008011074e1dbc1648b2308ea060c4fc83a50a3e13540ba83470a92150c46e83b11446055c4d9417582a205d420283890bc20a5c565417594760d0c6d58d6d1aae31343578c37164e12ec62a86e70dae2ec4055880514422c9451b801500c209fc0e1802f0b7601243858a8b1482004423a8493074e0b04591876f000239e431d8ddf096612b4127800b06921ba437b86fd0a0a121c70f8e4f1b7a05442028593052e0e2c1f88b6501a236c420d87e90fc62ac41a841578bee14b20a8c5bb0e162904004863b058209fc030817509fe0534468849b02622d0436383eb0615053615588fd135a041c1ca831511d21e32024c70b1516093c51b863b1506290400484870582118c22c880913da23340a6873f0f5604c40a882c916460efc1658049143a0fac232415182a20aa45b1805109fe0b2c202812f03b105463858a8b146e0b640ad8241013a205c4d9413181460fac057402f805e28fa072cc9f194e1ffc1dd40d38cc60e8a01bc9c30fc900be0178037125a0c044d94037806e1e7a068c2c1090e01f201bc27f01a628dc030817f01a200dc469802f0e1628ec31d8a8b12e22a0c01386df04be069c23240d381a200dc4698a37005e070c13f870b00c218ec54589710c0e18640848a8310ba10e44ce802706b21eac3d38a3b086e0a8c14a84ff075e269411d84e50a36169c2dc85b301b60e5c20789b305b2283c44585f7017610bc4878911121619bc11a8a2313b6079c06982c1077a220c18886f305c1034e075826f0ebd))))) (q (q (q (ReplayFast.packedGroup 6 0x39e409a41ef868e19420e6c0cb045507164a38a32833b1b2412640bb8cfa02ea026c5ab009900b6295802c832f2424409417782ee28ca03bc077146503460688a3c832b0a241e640378cf200da0c3c0d9146905f63d78a3682f70e843ab4165819607ba0abc2d1147105561e98a40806704c42f8400d801a00ca0a6c19d054d04c61e483fa81f3329c3478db0812b0cf404a40f386322b4204ac0951479035e4c389b281a709fc3ec40c18a0a1c3a04ac17b090a0a92049c3a30cc2034a038c27f04f60f42010c02f004100c6209882701120d3a016c1cd08ca057413f86da805313ec3dc40218c7600a45178249005228bc51f80210f4e1ea43a8802d0cb200fc0188a370eda1e7c51d87ab012a28f41c483b3117e1c2c1d28b7902fe01145418a0f00de09340ae82cb00e21a0a016ca3f005228bc01087a70f521d44384860712e21e2433481a30e561c8c01689d50fea0a742a3819514f6164456d8a0f10fa0a54102890b121e293c0a68502805b00a45178a3f0f4e1ea43a887ab0f3e28ec3848045031201044fa89a50c0e00c451b80950cda1db44508a3d07120ecc09683a50b0a162c16c8a0f0b8e057404e835f043e0aa436682b5107a22b2014c021006228dc51f879f1476024c3d387a90ea21eac59080290182092451e4029947e00c451b80210f3e28ec049802d00be0a1c3d387a90ea21eac0148a3d0e16221c4598b2d008a109c03785e10c3e1504083811100e5030601f80950712030408980890e1601140794029850e025406080290b81030601f8389076607e445f802d00be0a1c3b2817701820aa44b8883d055e25840ac8626812728fc01080310f561e9c3d4879f12e219a445f8109131e28ec36f85ff0e12181c0d18751008a0624381823b01261fd414e860b01ae16dc28340d7947e035c19d882b0839024e4b886690e121e9c3d487510e061eac3cf8a3b008a062402089f5134a025445f8109131e17fc30381a3146e28f41c4809301ae16dc1d2858b01b60b642008a0f086608940608911121e233c2968a2281af08ec020805f146e0a1c2e0839b0e6a0e5c03b8b7d0882104c2f440c183f22082018ca3f060224b44d940298e160112010ca3f02a2290c11c80d7004228dc1808131006201640be82ed11360ad40148210806328f44c389b2805312dc5804021847204c451f81511486035c01484b10956008451e819680430a1c02f8059007e0bb4218838911360ecc5bd81c5056a0cfc19e815b00622d3c4ee808906fa0082014c0d7026228fc0a88a43030e08e411f81f9147a0e7451f813102a2290c06b8239047e026c0608497050e017c20b817d05da10c4014858701f104c65178131147e05445218157096e1c2c0aa41578e16255c51f81511486035c0be82410d8219f433f89b2826304c451b4155947e255c360867d0cfe26ca06bc23905da10c451f87090c0e065c51e838901ae017c131815713ee25c431d85ad0cb60ecc44c832905b60984143816507e605542b7416580b2065c51e81511486059416f43298e1225c4303863b034622fc4fb867300be10c4545828106b62d644cb82ce809b0134358415780b2065c51e83890c0e1c241768151148628dc0b289710c7616b432d83b31132055c16fc8bf02a2290c384860712e218ec32d828700be065c51e84310c02028c295842f03d62dac16582db0429055e1768a3d07120ecc51b81f9050e017c02c84310c02028c295842f055207ac15a815684c71c240c882630ce62a2a131c0d70472065c51e8a3f02a2290c17e83890c0e1c241768a3703f2063415a89710b5a0fd20abca37147a0e24165866d0132111a06bca3f145e228406b812d0785035e51b8329147e1c240a88a4301ae12dc545867d0cfe26ca06bc239032e28f417686070e1225c431d85ad113228bc05f8a3f02a2290c3bd8439117e22841c48431025a0ec413d802702ae1c844d2826301ae0bb41d683ed085e1ff418482c30de611dc49540d788e2102c379840d0d560b7c161847301ad0ec651f8709151619f433f89b28653064451f82fd0e120ca4384867d15150ca6360867f136508e651f8afe842327dc339870b1166224c57f892d10b2253c194843100be1dc41084131947e1c9c3fd892d026208e21d7c7df14810e963d38448873b151c16889b28717221c45b428b892a0a2a179ca8f0bba176a178c2c105e50a8e17787b083b3068c2e141d38f3e160451d4031886205f4018815b03a507160fc838905e2071415440ab870a315415185ed03b202aa1b6ca4113aa291c3c1878a86b31d542d4405380a60b2a1a4c7a713e90cc65a184128543199450682a086431a8438386a685df2f6c2f28bd885a319f432088b2854f35ac51d855b054d0936400843707d618f412642ab8f560c2a06bc0eb01ae1c8c27441cb83960d4203fc68100fd05ce65a81731965072e50681ca854f2c943108648812b290c3408094854b163437742a390de0f22150ca070fd105ee51e89dd090a1d94044837d06d900b60bd802c853b1c344b685d6847f016411f4143807e0e241608143153e298a14bc52d06e10a3e0ec8ca684c328dc33985590da61b0a12fc49308f9094645a89f4842b290431d89710c0e09e410a424184f6099401381f304bd08de293862c84571bc431742138b4236c2018c1f90061055e0f98156841b) (q (ReplayFast.packedGroup 6 0x3141b8847500b605141cc85090722083c2fa842d06e9027e0048a39145e0a0406280d3091609a413b807f001a017c51e82c10712121c51f809f06960d342df839d11ee12cc01887ab0f2a20f43c680e901be0d9c1cc850900ea0e44165837912bd027e51e82c10712121c51780c506e20954068847500b605141cc8509072602a404f4031947a0b041c4803081531264054849e81a70024517807f1c5e0d0c51c800d00be28f41608389090e28fc7278dab178e12ec3df8c3705ce1a3414080c51996064c0c5842f012202d41b8825501a211d400083a705d6321c0a282b31b7a081c648838d1bbe2b7c3cf8d6d09ba141405087951aae20f45108aad05962c940598a37193e0c7458b8af902b2329c2568a1b0fc636c40898e1f117e1b7c0f081c90e5a077c1cc839112bd02ce3d48985131619dc47e855f03dd02864b889750fee2d9203fca3f14761e7a031c9b10d7d01066d887d51b8226a443d83fd15e21ccc15240219c3e0902004c00910fe28fc010804100c617843d387a913e9018e51f8009146e01fa020ca3f0f3e28ea010ca3f00121fd42b88a2f147e00240108a410e1218ec020805f0f2a018c14380b3072a236404e809b02221eac3d387a910d601fc4d98a830ea22e3c29482d90bf626f40228b05001a1714382815d022e046408d876100e60adc0508219092a124c4d880af03760cfc24140b3883a0022056c7e3025d01fe3d487a7130e262a031ca3f001228dc4c280d6808328fc3cf8a3a801328fc0108a4100821a0400488d312921e7c1d383a90b6a024451d4009947e0104340870900422904004826300c610c43d587a7082205d437c825080c728fc51d879e801301044f68a3f001222843408809147a0084520879f0c7623344a985b5017e28ec03f85ff136e0b04006860f087e15943d5829300c6228416c87db03722702031c42f01220b245c5400980821a0451f88090e1228f40108a41145e018c1c482c10efe1e7c51d805f001229040bd8a4105da104433a8a2f00be28f41608389015e22ac31d8441011201141a74009801201042288a3f0d02202431d88cd102a17fc4df89bb0f12091c394844f0eb61f6c2b2855f053211a2004c63b119a254c0048a3703f21e042e08655001a1eac3b0883d115604ec1f58101059605640e480ad01660f3a048c00d147a10bc229408d813a2852031c795147d01063848a3d00422904521848700820e840468063071210441ae82f101220a9c21882ed0c76207c455834d069610bc0c686150ef2056c37c84c508ae034a153ca3f14761e7a048ca65146d018e51f808d114201045218063096e191c40588070f2e2e22031c091008228fc0468021148228f4031880d135502460468a65146d02365218021148201041d08a3d090e1c24517832900be00bc1c4841105820c8c1ae805905da2b3c40f88ab08820d341a5842f01121854046809106ce115c0458075054e19cc10c4329947e28ec3cf42df90460a7a0f1ca3d011208841b34155826a0d12097cdb1022708e46e0872f047e0ca205aca3d07120da2020c021148228f45218487147e18ec020879507120b04089880d069a0d2c3cf8a3b0f561ea43d382df107a1d445c7842f073a0b644d9855d016a141a089c021148228f451f80410f2a0b041c48a65146e18ec521870906d20dc40688255068e0d7c1be814308462cd43d587a90f4e09ec006883d0ea201244e0824f136614a416c85fb09361c142d6865b02ba0abc0f181ce816b07bc1b382bf0fdd010651f8021148228f452184870e1228bc1c482c10082022408983670f3e01d451d805f054e19f433f89b2808328f451f8795071228bc5218021148204bc51b81f900820d2c3cf8a3b0f5604ec3b0884b074a104a020ca2f025e28dc5218a3d03f2327c51f879507122f1c25d863b1c9e377c384802114820dc4643835f028636f461b82e70dae3244653837d08461eac3d4879f0f4e1d4402083a9074e1c1454540419b56199c1a18d6d0dfa14140108a41147a0b041c4883d155a050c5218369068e0dc451b8287090e28fc71780410ea228dc6ab8a431c3e0b745128b3714422c9411c872f0e6608441a281350bb2391c49b89a90faa0e8c0d187b30c12202c32881551506027405a84a2854f18ec00482a70a1104ee51f87a70f521eac3ca802114820d2c5178a3703f20b041c4863b090e1c244558423074a104c186884b0b5a10bc3bc860902b604ec43b89f4874b28fc0108a410e121ea43d3875115160e76007870486fb29041608389090e0df21afca3b0f3d04be0108a41147a28fc3ca82c1071218ec52184870e1219cc4c2812f069a0d2c3cf8a3b0f561e9c1af883d04a20d1c38283670752003c020412f930a19cc5208a3d07120da41a3835e8083104c165830d025e0104202437d86fa1afc01dc03b06820c121bec2c107521d8425388f886bf23ec4d9434f869e0d9a079c2e7104603ca1a7c075054e25da194c73313522ad218cc86905410b7e0068b3485a3102409a42419c460902153c51904fe1a6a152c2111c8e0f9c2ec8134853b08443ea83450f9204d2120ce1f04821fac2ec813507ce122414ace2f0e790a26711824084c7064417e86c084c31d3c722424d91c61cda120c8e31c7108fe6e38dd88473371438b422b8c3a1ba2108ce790e81081673c86a8826b) (ReplayFast.packedGroup 6 0x12dc72784ad09662a4c2a78c4d164e38bc0c387e30d421f544d483ef0e6608441a281350bb2391c49b8af11c3a21ec6e08db11b520e240fc82c10ec2257c24980ef001e1d9c20980de80b7290470f820301661cbc02d40df878e186a06bca3f130a24b44d9408d801228bc3df8021147212dc51f81930f2a063c0c580290fea030c14080c501c628dc3d5879f0f4e1ea4076808d01be27cc4fc8a2f0c0e27544b888bf01e225842ff890701ae16ac07780e681bf038427a8977072a02740808468811b00a40108009147228fc3d387a901da1e7c3d580c301c628bc0c987950fea031408887ab0186002451c8a370bc200a40108a3f0fea12b425b8a2f00be1efc062860712e222fc4b085ff0dbe263c07880d7011a037c1978b3d022e03ec07b411181c2040406f40e78a9a2952070c0c3001228bc51c8a41146e178425684b31526045c07380e10f1a0cec19f84130de62b4c0ac8218820300a43148dbd01860d0c6ab848f0012332c5e38a2f0f7e30dc17384bb0dae2b7c34b8d6d14422cc43808a391bbe387c3978a41146e178442b864b13c6016c1068c4d164d016e70f8d571bbe12dc7278d5f0fc60c843ea89a9049a08441a281350bb2016c72340f788261bcc0be40f1910a1c6c4ca40ef885e07e423a40e3930a28fc49689b28083181c45f81a312c217fc38a871b168900860048a3f147228bc062828101e2030c1a18009147200346658bc7145e1efc61b82e709761a340628281190e081c56f8c91005228fc3fa82570c5236f402c805f0322062c7278ddf022228dc64f81f30e3a1e8c6538269008225c44ba87f71482387c6ab8697162235b45108b310e021cbc05987e30d421f544d4802101c628dc517805f03f215047178da9072603ba071c4a70e0a1d8415b80f70592038c4f683be81e3132c0808a3681df080c03340b381de1eaa020cbc7001228bc3df8c3705ce28e46438c910222327c6538a370e3a030c006818b1bbe06447278343199612ec346820715be28fc12b80290c5236f43d5879f0f2a1e9c3d48d6d09ba355c5108b310e0203c401486291b7a030c1a18bc7001228bc3df8c3705ce095c66584bb0d1a28e40628281190e081c56f8a3f032606443cf84dd0f2a355c6b68a2116621c043d487a7022228dc0f98533001a062c6ef8e4f0fea181c4ea854f117e02cc2eb89610bfe27bc626898f164e035c0c38e2f008103c65208e1f0e5e03bc3f186a10faa26a401080ed938a23344f784788043290407682fb004103be50d8af701e203bc3c64111947e04064c2892d136503b60fc88ba81bf28bc14084f512ee0e544244041808207e445d85ab120e242404640419b5213cc59287e30081035e30587150942196a069c9f91445030e51d8b108167181c4ea88bf12e2076202dce2f126d00c64d880ae805300c40048a39096e064402d80290522290203fc955129e244a02cca2f018a0e4408c84f4805300c40048a39096e064402d8a2f0f7e25c430380c50fa207f4140819905ee132c51b835b0862122c38f8a3d13ee01640188009147212dc0c8805b145e1efc4b880c50fa20a0451f81f50916132c51b89f70c0e28bc1ad871f00fe157c36280b3005215d2059c8bf13ee265c368405980b20e2438282b5085e15dc158883d059222fc48989170de2265c4a785ca80ff1e4414280c30a61016e51f805a806f391c7218205006d01f609a834480b728ec3cf403785a20d12018ca3f0062290403e80311482153c0048a39006e07cc51787bf1c3a28fc7278dab147a2f1c25d8c3705ce1a3414080c5199636f402d8dbd006229042a78a2f147a00dc0fc80090f7e25c470e8a3f1c9e36ac5e384bb186e0b9c3468a391996064c43b8689000228ec6b68c4d164e1e543d48ddf1aae0d0c24786fd190e38bc282820715be288459281131b621f8c0c3892d1315016e13b848b0a1e1c842598c871bbe1e7c626820719220e3451d8d6d164e2b7c2f084dd1c5e14143ca8d5707120d0c5108b25022636c43f18187046e259c3f482a1013e0aec2a480ed00b60d9a03ec7a90f4e27bc445405b8922247a01bca37130a28fc49689b2806328fc51e8009145e28e414080c500fe20243cf89ed147600dc0f981f900fa09dc245850f0e4212cc2318467006228fc3ca4031871202d402d80e9001e00c4054c78d0f55016e517805f147a121c14080c50582129c048805b0c2d01f60048a2f147e01fc3cf8a3b147200dc2f08a3d03f2017c4f68809090e0a04062818b031e21dc3ca842f0ec2000415c88cf0712129c15982c9107a0efc04687a90596045c08c805b13de0b7438e888b0966018a01bca2f001228fc03f879f1476017c4f68809147a121c51c8281018a28dc01b867913d202a413b848b0e3e0e24160800d00fa28bc062846f03f607f423685bf00b6129c30b407d91ee12cc2318467016a1f9c03e805b068e0e64284862b072a0e4404e846900c70b04243852d06fe000c03140a98f3e28ec51e80091472062c0c7842f016a024400080b2813f0dcc1bc8a4c811b21345118395011901fe51e8487147e00245178a39050203141c482c100fe017c00680d30916027c28781f90bc212cc054880d069610bc22b839d05b2056c20987ab0f2a26cc41e878d0daa0b2c07480df057e2a8c1cc40a9945e28f40fc800d00be0b041c484870502))) (q (ReplayFast.packedGroup 6 0x123c03183431ada1bf428280091472035c0f9827b01c638bc0208a41001a09543b08a3d071203446ef82c11c3e1f3c7278a3f1b7a332c3d589b3107a0b6404882b105962be40ac8a1b042e116406a405b948228e451f88a10a0e28f424382c1119e0ddc1bf837b0712034412a84ad096607cc13d8a3f0f56257c41e82cb01c20564111877500d2087202cc29f1205001e06780e90915000651e804114820b041c480091472018c006848701ae07cc3e7827b004228fc450802911ee016c587842f0122064c40489ed04aa0344467800105d60e9c2ff89610f52030c2bd82c9131e27bc0b184951716047c444885f000e0162026ca3f0f29010607180091472035c0f987cf04f6018c51e8a3f00421e7c0738041095a1e540068389009a118422b834b069a10bc43b815b0ece085c49a80970826051c3d58153029e0b54053842b00d6017c0828375066e10b4166842901fd01360108009147228fc06b81f30f9e25c40268dab00c6002451c8a3f01ae07cc3e787951aae123c3cf8d6d06861bf42828c4d1bbe039c70e854f01c6393c61b8dbd1996202c4048807050a1eac0638adf14422c9411c872f00ce28f41c48e1d12e222fc08b854f1c9e249c71780ef0e66373414e40679b9e1f544d4824d04220d1409a85d91c8e38bc49b404d809a157459480b3129501360738971117e008451f88a1009a249440d80ea809b018c0048a39147a28fc06b81f301c61f3c45f89710f2a36ac61b879f01ce31346ab848f1ada0d0c37e85050f560e246ef8e1d0a9e327c72783271b7a332c0268003004620f4475829f058638bc36b869d15be28846438b25192203e4089404d80c600840048a39147a28fc06b81f30f9e01043ca8dab186e038c13d879f01ce22fc4b88c4d1aae123c6b683430dfa14143d387ab009a0a1416b850705fa228431b82f500ce1c146ef84ad1c3a153c64f8e4f064e36f4665808305860aec34e8af903aa38bc14f8c870dae324456f8ca71442286c59280ac8107056c0e78a3d071217440418767012e051c165814f159e10ac04340d59aae192405640c7864e02c464383248163327c08c4087826e10a2033ca3d07120ad42e8883d01060ac416482cb01aa05644fc8066810728f422a844b119e0dec165815900cf02c40e7404d92e222fc08889608083039c4b88607117e002451c80d703e61f3c13d802100c628f451f88a1005223dc0c9818f14261e5421787ab071204040208063001228e451f80d703e61f3c0738dab0f2a355c247879f1ada0d0c37e850512e2313470e88bf0a9e038c64f8e4f186e0c9c6de8ccb1012377c0418d57091e28f41c48009147207cc3e7827b11ee064c6268029031e10bc70e86070a9e393c61b83271b5636f466580c7010e07e40c08533009a2f1436b8e2f0346249c5938adf0746036403340838106002451c80d704f607cc47b8063147a28fc6ef88090f9e039c014818f085e36ac0c987951aae123c3cf8d6d06861bf42828389189a1eac70e854f01c6327c7278c37064e36f46658877056a38bc643883d064a03ec49380ef1b9a046a041ce2f190e373c192811a8083044404e8557010621dc15a883d024a28f41c4897101f6249c491819700820a4c2b24125824a0e2415a883d0ed62444484849b0d6201343498089034616b416782dd055d049642689f9120e050208dc7010e5e1ccc10883e7026a1764723893713521f545928a2115be046636b84d305fd044651e8795071225c445f88a10a0e044408bc0eb058620f407d4111920e230a080ca3d001228e40c9879507121eac45f87a9142626cc47e82d70aba21dc28382b5107a03ec483890901a903ee4b88607117e28f4358804d09220224467837b15c203ba073c0091472035c0f987cf00c628f451f879f1ada153c0718c9f1c9e30dc1938dab1b7a00846658ddf189a1e546ab800d06860e24160848f0dfa141407d815f02ce0b6431b8091085e1eac71783a705620dc4068883d190e2be43f482cb064a0bfc14f818305ba2b7c6538a2114362c943f182391b62370411f89a907de1ccc0778dcf10f62bc472385d909120d14073813481f728e451f8795147a0b041c4800d03e628fc4d982d70aba202c3b085070f5602d441e8089142e03ec4fc8475069610bc1a98877073a1d9c16583c5078e03fc17440fb947a022400682d70ec20b040f98a3f01aa030c3ba80e1069610bc1a9839d0ece0f1455d40ef92e2219c42f80410a5903860068761147a0b041c48371055a0dec07040e793de222a071ca3f130a24b44d940b5947a0b0441e8a3d0712121c16080b5057e0d9c1a5838101c30e7416540df900e0492061ca3d0582003451f818b085e02443d589b3074e030a06bca37130a28fc49689b2818b121c39c40c385920352059c9e70b1e2e02046caab062e2762031ca3b147e1e7a02dca3903e609ec51e88f70052063c2178255009101661bb8062805328e40c581fb11ed00860048ccb178e28bc3df8c3705ce12ec3468a3905020314046848b190e081c56f838d192209dc0148021147e377c25684b30c5236f406180590686035c51b8c9f0bc2329c3cf87950f4e1ea46b684dd1aae03b45108b310e02016c1a184bb0f7e30dc173868d199628e40628c87071a081c56f8a3f0f3e13743ca8d571ada288459887010f5628dc00682771bbe) (q (ReplayFast.packedGroup 6 0x2f1c38c8a7f12c603c420e8ddf113e26a43d5855107de052c7178733029e0d1409a815f126e387c4ea885301f603d4055414b9b5228f43148dbd17620e1462680210d1a08ac66587ad1aae134436b8adf0d2e2d5c51b81f91ada288451d8343164a1f5451c81ef1bbe26a41f78a3f110e1fd42a6871914fe07d4519804101f209240fd81f3019a032c3b0847f0f56109c0ca828100be258c53c8c9f178e1e9427f86ff10ee07dc007815b1c5e096c6438c3708260dd43dd84c90f1a10b409c814b156206fa095c25909ea1844094812b04a60adc1d382eb08fe26c45ad86fa837f03ec0df41fb947a271412180ec83f328fc3cf41f5947a290430188ca83df28f41248a2e83cf290445f836c81f728f43148da90d7603ec0c141d9938a233423c86850d0e2a220dfcbb11c3e076449b887b052a37040a78ac107ce0f2c09a83b7037e057a0f1c9b10df501a630384de80672ec41c283c90d1a08ac26886fd16ae1cbc1038adf14422c943ea89a9001224dc43d82951b82053c56083450fc204d450d815f00d200ca0f0c9a903c100261448295029e00241a241e190f6076670f81d883b7221c51f41d985120a540a783e7001304d40048e2f0fb907564e288cd0a4611e434289b2830328843f08051028a05ec3978dab0e6618a40c041c19352025c49b87dd1c8606aa0bdcac1032e02540bd41ab8e7a00240d5415580a22b040cb809502a9050e6d58ac0818701440978095135224dc0af81431b821cbc399814707ce054c72180c30fb904464e88110837703a41a441b981e60a3a0d5c153028e0d120d0c2f90b8d06660a3815307cd01f60b2807c832f36f40a1417b8e5e1ccc0bd41938d2201443f08b331ad9055639789a902a906364d48097030500f64ad8317082600f20c1caf10e7a053c1a281350a9e057a0bac7d5029e26a40ba834482ab24dc126816502be05520c0c7d502f7053c4d483e702eb24dc0af813480430e140108a328013392400441679c9210220b2ce470409057e723800882a7393c319414f9c9e08420a3ce4f0ad1051659882388287140411c41418a0a08e209dcb310e0104de598870e826316846d9412f959a36ca02ac055145d049645d8a42818b0314521412181e6070208dc6e1146503c64b980f082331a1c40b4015802a059208bca41030a10841d782a8822703fc3cd4111911e25b4352410d94820b042438421075e061421741058cfe1f6a080ca3f136503fe51f879481eb2f644ac8b03038e03d416e8b1281f7355c56140e98e3203a207cc4f10f4903ce0798a3281df2bdc57c822f0576173c17040e98c7e2672073c01f01c719942fc40e1844e14d40e240df976228bc5e2883b0bdd02266268a33145e20ec04440d9978e327c5d884c9190e2b1c51b82a30a75035e2a68a7c81ab15242ef8596819f04c465340c7841a1f82061c87b1406025a05aca3317620e14626802100ce28bc41d8bc50b46329c4978c87011102c651e860b016102ce13782450a49016e2a4805a8163274c35e40ad890e0d8c39840a78902097a04fc5430b25025e3a58adc812b263411f40919472260c3e6408997622f1403386e0809f129c0274057947a317c6308967007e079c4c08370807b00f402b408789fe2d8a041ca4d085a20aa03ac325045501560358055059501ae5178121021901a64ac89e280cf2ec4376406396060bbc18b405b8b9a296a02cc3c104c100060008041147d00ee6e68dcf12b60dec43187e90075013616182c11482181c4e185668083290c40488cd080d00fe62f8c6112ce1fa40f3809e80772d4c3a140298c0e25c4281402185be0f22004ce4f0bb10006010887f0001001e1148330800300840318009147228f451f88a1000205e41328007148200a43a68aa5069600ec13d81f3096a14e425984ad08c2115c2bc87670c8e15940ad87ab0eb225c451e803f0766002451c827b148222fc0bc81cf03b6075c3b281a10442078c18482c3067a209c075822d095100ee51e802900c6002451c8a3f0f520d341a58a370e0a0b6449687da8053018c0048a39000200ec08787ab04f614e413284b5005228fc3d487a7125a262a014ca3d007e0e241d984ad096607cc13d817900de010451e8389007e06ac0144041839e056c2bc82b5107a0b2c223808900ea0dba01dc021147e1ea451b80df125a262a014c095061100367238408800f00040318a3d0286043a000ca3d00c6002451c80d704f607cc07180411482121c026800d07120b0400087f7007601641a5834d085e21dc1ce87610052056c22b89350d7e104c1b380070609016651e8a4105820e24243825501a2233c3b086be800301346ab848f147a010452082c10712018c1a180091472003470f80e3193e035c0f987cf1c9e30dc1938a3f1b5636f46658ddf0002202c404880d165209540688e2f13221d846438d6d189a1eac4d983250dfa02c441e82d90a0a2b7c556809101aa0ac43f48af900b100060048a3900020134031800d0082290407180d703e609ec0108a3d147e016c22b834b069a10bc43b839d02b624d410b8413013a141c3d58a3d071228e43c680070169016e0048a390002013451e804114820e2403180e3193e035c0f987cf186e0c9c0108a3f19960344643832500b602742ab855d0542278c5948991189a02c414f818315be329c6d5804d1aae) (ReplayFast.packedGroup 6 0x18d434b854f1c3a0d0c51b827b114209240128dab0fc22c9403684c9186e12d40d381771306129c15a8a3904f605e425a81a7040611940df86370dbd020e5e38ccb17620e145208c4d00421b5c56f8d570f3e35b46ef8e2f0c6a1a5c2a78e1d0686020c61b84c901ce36f40c0408399962ec41c28c4d004218d46ab86d715be1a5c2a78343146e327c25a81b50366321c18487bb15ee286c0ca406d9c3a0834011801f0f8603046de872f0faa26a40fd406599962ec41c28a3f1482313401086d715be355c5198a37193e28bc41d8bc501561a4410b80111c5e18d434b854f1c3a0d0c3cf8d6d0fc20092026ca6b040500960288ddf049205ea008ca3f0f4e1ea44f7888b01da1eac5198a39008228dc008850f031e00cc0c5842f03e6096410b806d0516017c10c8487009a20244f688cd0e3209ec0128217147200cc51f804100da202406489ed119a1e9c3d489ef136e26fc07687ab146628dc008850f031e062c21789fd0bfe07cc0d68219090e013438c827b1142148c1aa88e9136614441b885fb0936184c1a3815d0d9a019404d8443043e117436e80a109ce263c59440659472143c0c7818b085e27f424381f304a61d8416480a10a4a068c2964025804a0b5c30880fb013600544d983910eb2142c1a385fb093602e4366815d0462110c4d8845d16c9009651c850f031e062c21781f304b2121c13d82530ec215ec16480a7077e02e4012837116ca04cc4d84025870e0e0c47486f30105004651f879f1ada355c6658bb1070a06b461b83c90dae2b7c5108217068628e4019804100da037c6d58b25146e086406680cb1b7a18d437e8141146609ec0f9805f05161d840128bc7101203246ef89ed119a1c6464f87a90f4e27bc44589b71c3e26fc4dd872f189a132471780e70fc22b0404a8dc1135224dc39e8011113e21ac4b480c305e6165c2b0854909ee1432008cd57147e1e7c6b68ccb146628e40198219035a01b406680cb189a28dc13d804103e6085c02f828b0ec200945e38c371762132407387e11c5e1ea43d389ef1116387c3d580df1b7a377c1c283c90dae2b7c51083430c6a1bf4243804d101227b464f88e901f21eac51c8a3703e609ec16c818b001e056c4d9825b039e046405b8065013a004429b8b7081f3260c21782c90efa0b1c0688b65014e06f43f489e30836107c55881ee811f09ec0c5815b011e004a061cbb10186057c5778199076e390c0318a1881bf221c07c89c901d900960208487009a1e7c40488cd146e228429181d501fa040c21f88e90fb61eac16c86370d0a126c012842f1116057421b80d116ca029c10f8333083e0cc2036ca3f0f3e35b46ab8ccb17620e140d68c3707921b5c56f8a21042e0d0c31a86fd008200cc10c880913da233438c8a39146e28cc64f8a2f178a282c41d88a10a4607540dc813911d236ac62687e10c92065c560809501be00cc6ab8ccb17620e140d68c3707921b5c56f8a3f145e07546d5883b193e282c5198bc5037228dc09c8649042e0d0c3cf8d6d0fc22b0404a86350dfa28840cb804d189a202445088e90a46086446680411bbe032421f83550fb626a43d5888f05b218dc342849b07fa222c4448e1f137638bc012898f121625a472083b700d9037e287818b031e10bc06883691c5e0d1c64380df0e222bbc6ef843f0fb626a41fe868509360c7c70f81c11c82278c4868557041d01b657781c0804b121c594848d0ac601b4012842f014106b610c8033009a085c51c8a37147e01040f98a3304f605e41338275096a1ed40da81b303ee06b40c28b2f085e15ec25386f30615086651f8a4111161a1434389b2835b28fc4048421008200cc51788a10a460754474843f0fb61eac342806d0ec6222c0d685fc82f736ac0bd4217947e28ec3cf40118f1a0c3c008841f04e609c2109c87b15de08466e68dcf12b60c641db420f93b621144348370840b286c0c04203896a06cc0da830683fb223427c855283f7290470e854f049a07e649b814f02be04d41a2417d8142034422e817d082507be1db8aef018506fe3ac82f482eb01440a281550e5e36ac399862902e906567178ddf1b7a06020c1c14116ae19246e68dcf12b62064106414b90f604ae0c1812a82630edc43d8aef0262370209fc3cb042504ae70f800881cf327c51b8bb10042083407380aa806728fc0198985125a26ca07dc611072a159207aca391bbe032c62680211466332c43b813f1c5e321c61b87330f7613240a7813907ce1f8409a8ac11502057a019ca3d0c5236f46d487ad1aae332c5d88c4d00420e1436b8adf146e07e46b68a2114760d0c59287d5146607bc02f868d0456134434b8b57147e221c3fa854d0e3229fc0fa8249178e258c07c8a39050203c42138a7903f603d46ef85651352227c1f785510256092c0bc84f5186e035409384c9054208bc1068e2f01f6387c643803282571594519805f147a15347178733029e0d1409a815f126e387c45f89d50ae627842268a69106a0f5448e84370f0d03d651e854d146628fc44381ef00821fd407c8249146e07e451d81fb084e28e40f9871914fe07d43d284ff12c61eb40ca812b147a15345198a3f110e07bc3fa80f9049228dc0fc8a3b03f6109c3148dbd1b521eb46ab8ccb1762313401083850dae2b7c6b68a2106862c943ea868d0456134434b8b57193e)))) (q (q (ReplayFast.packedGroup 6 0x1a5c34881971bbe31342a78a3304f607cc00980171b7a019200fcb25028a1cbc5608155012a370400f89e2807b28e40198a37147e01040088a2f146609ec0f98013002e085c717842119962ec41c28bc5107603cc31a8d570dae2b7c34b82491b560b046ef8343193e3134037879f015635b434881930fc22b040cb809513520fbc09581130f8621ec6de8dc0802f092445087190082121c16088cd13da20242338459002e148c21f88e9084610843d389b306e22ca414289ef0f66129408f852d1222213a012cc9f1532286c64387ba803f26a44ad814a803728dc04c8ab30f25005e12488a1008220242338463087e23a43d587a713de222c5b24013947228fc02080111bbe12b42598217068628dc6ab8a33193e00cc6658bb1070a290470e854f117e004c626879f004235b436b86350dfa2b7c510801b1c5e005c6d582490c0627543658bc7038e02ac3f08dbd02e9005e520879f1ada355c6658bb1070a313401086d715be28841a18b250c6a1bf42a78e1d02aa1f8400b8c3709920834011801f0f86030439781fb135236f43ea401b947e29043cf8d6d1aae332c5d88385189a008436b8adf1442085c1a186350dfa004c2a78e1d1bbe28dc5198c9f145e2f1441d8249015636ac3f08e2f02a9005e02f879f1ada355c6658bb1070a313401086d715be28841a186350dfa387451b8a3904f605e40378dbd028a1cbc0fd89a90faa10d406e8b0d0f8607140b581230079004e5208a3f11161a1434389b2802328fc008879f1ad900466658bb1070a28dc51c8a3304f628fc02081f300261ed461b83c90c6a355c36b8adf0d2e0044012850f031600cc0c7842f11061254249812504b236f471782c1042e0d0c64f801700be026c0428ddf190e1eec00d8bb1146e28e4519827b147e01040f980130f6a30dc1e48c9f00660044287818b004a063c092842f002e321c3dd82171bbe026c66583850dae2b7c6ab8a210c6a1a5c4518b0f13fa36f471782c10e320d0c2a789710c0e0444509843900d20ef462681a3131e13fc2648093027204ec3f080510faa26a41f78733029e0d1409a815f15e221ec6e08ac11b5602b453584fc8037387c00d80a7082636ac12480ad0a16184405c839113620c3c3d5401b803628945568204802f332c5d88385146e28e4519827b147e01040f980130f6a30dc1e486d715be355c51086350d2e00440128dbd1c5e085c1a18c9f145e2f14505883b037204e43f08051028a005c70f8ddf04921cbc6d58082802f28dc51c8a3f008207cc0088dbd042e0d0c6658bb1070a28cc13d80130f6a30dc1e486d715be355c51086350d2e2f1464f8a2f1076282c0dc81390fc201440a28e2f0a9e31346ef82491b560192009c013162235b2009c0b7147228dc51f8041146600cc008804d01960094066812503161d840ad8013042e017c1608719078e023c00b80d706c213fc18940179b56005c6b6879e802f28dc0198a39147e010400880251b7a085c1a18ccb17620e14519804d0196033409281f7186e0f2436b8adf1aae327c64387bb189a132409c86910c6a1a5c3f08051028a030c5d88a37147e01040128a330066004451c804d0196033409281f7186e0f2464f8761190e1eec6658c4d099204e40ad8217031609ec0e7805f011e004c1e38971117e153c1c286351aae1b5c56f86970c1202040f984ef00921d3400780171bbe36f416087190686228412489e71b561d640c18649062613fc01c86530f8619ac3ea87bd13521dcc1f78d6d01e9030e5e3854f002e377c7178ac100ca025403189a907de03d205bce1f19962ec41c28a37147e01040128a330066004451c804d0196033409281f7186e0f2431a8d570dae2b7c34b8c9f0ec2321c3dd81f308fe01243a6800f042e0a2c02f8ddf1b7a38bc1608719068609ec0538dab110e092407880d716920d842b28bc709fe0e5444f8a7905e6104c0c08305030e106c20f8ab107d1029e5108e1f164a05143978083143632cc65a817315321b9458689e30faa028639989a903f1020e70f864903021f8471f8e41158224e41f280951b822c340f040658fc22b0404a8dc113520fbc399814f068a04d40af8af1012e21ec1088746809b332c5d88385145e20ec5e280f30c6a355c36b8adf0d2e00cc0088025146e28fc02082491b5622846ef8dbd1c5e085c1a18a33193e020c1608a3903e605e41338275096a06d40d9804d11d21d343d580651105020e61b8a0b019e060c09c86490f3e35b43f08ac1012a26a41f780a11c3e020a050c6490fc206045608e3f1c8202546e0893907ca26a4586814a8107355c5d88c4d0f3e35b43f08ac1012a37044d483ef0256084c0c640658de60c22012c011042e0d0c51c8a37147e01040f98d57146609ec6658bb1070a290470e854f12e2313401086d70c6a2b7c34b806513fa1ed43448c371ada132471780a11bbe00945e380e70105028651c8a37147e01040f98a4112e228cc0328e2f19962ec46268d5713fa1a246b6827b0f6a30dc2648011042e0d0c0128a2e810736f40c0406d9482221c2a585aa804b09246d58ddf17620e145208c4d004218d436b8adf0d2e153c70e8a21004a2c9403687e080cb1eac0198a33147e010410b801100ca020c6658bb1070a290462680210dae2b7c6ab8971117e1e7c6b68a211472377c065805f1c5e) (q (ReplayFast.packedGroup 6 0x28fc0208a33146e07cc0088013090e1d341a584570036221c00740239b56060c592872f030e0142003ca39146628fc51b804103e6085c00880130066121c01e80090e9a0d2c22b801b162235b45d88c4d0042355c6658007084230dc2648023030e1f82011cccb17620e1462680210dae2b7c6ab8a3f008200cc0088009162235b45108217068628e438c834b14660d3443b803d00be28dc0f984610026121c3a684570036001c1e38767094e10bc47684ff084210e431b80231b562c946de86350d2e30dc264818312e2181c3298983009e03a471780031bbe2b0404a8dc113521f6c1f7812b0a8621ec2cd81b7062d008e443809f0201006e51b827b01321e4c19c808b00f6260c4ae89e70e7d00266268bb1006628cc51f8041042e0044009803d0076009400d8c370992387c6658385004218d46ab86d715be1a5c51c8e2f00061c646ef84ad09660d0c3cf8d6d1442008c6d5804902de05c42a48009178e1e8420a875913f60dc401f820d0fc2055455683410151002666580331466355c51f8041042e0d0c0088ddf0026000c5d88c4d004200f471783850c6a1b5c56f86970076387c012801b186e13246b68a21004601240b78171038e36ac59280e7001101466d587e100922b040b78169012a37041d189a90295012615080c70099008e6658bb1070a313401086d715be355c6b68a21006628cc51f8041042e0044009803d0076009400d8c370992387c31a8697147238bc0018ddf095a12cc1a18c9f0c5209245e380e71b7a1f8409d805102ea1cbc3ea8e3f07b62ab44d483df004604c4095401b890e0b0451b8a39084207dc00d83a708aa260c02487aa804b2ec46268021147e332c3cf8d6d004a332c5d88385189a008436b8adf1aae1a4416d803b1c3e18d434b82171c5e000c0098ddf068601643f0804c8077332c5d88385189a008431a8d570dae2b7c34b8a39006628fc02082171c5e000c5198013090e00446ef84ad09660d0c51b81f3193e1e7c6b68a2100c600ec0318ccb17620e1462680210dae2b7c6ab8a3f00221e7c6b68a210c6a1a5c51c80330082085c01e8e2f0006004c2438ddf095a12cc1a18a3703e628cc64f862904922f1c6de813b00ae108420d83bd186e12e4264849301ce2ac43f080510faa26a41f7812b10f6370409787470e22321c08d405799962ec41c28c4d00421b5c56f8d57147e22fc3cf8d6d144218a410b83430c6a1a5c51c8a33002600f41248dbd02762f1c2a68719022225c40198e2f00060b046ef8c9f146e015c13d806f0826019202bcc370992039c3f080510faa26a41f7812b10f63704097874713aa221c303871917621e9420e8b4909fe227c27187ab057a24043f48755010100ee6d58b25000e10841de8c37097213246de8493028a015c10687e1158202546e089a907de04ac0c6887b0e8e321c01d4007946628dc51c827b147e01040f98217002212cc256803d00be22fc003808312e228cc10b803d00be00cc00982c1147e28e451b827b02f201bc20987ab14960b2c38c8a67057a1d6427f81a9013e0a0c23240838f561c640198013058228fc184830f09fe1d6421c809f0c6e26ca003ca370826001c0ac86f303be073c0e484371425020626183b680cb1eac021406399962ec41c28c4d00421b5c56f8d57147e1e7c6b68a210c6a1a5c10b8e2f0006377c1a18c9f12b62a6402c8dab164a03046de87d513520fbc095887b1b822b043f08a1b190e1eea02cca37153225644ad8ccb17620e1462680210dae2b7c6ab8a210c6a1a5c10b8e2f0006377c1a18a33193e09245e385ed015636f43f0813b00a21f544d483ef025621ec6e0812f0e8e2914643811a800f28dc2098159000e0872024ca39146e07cc08b853f013606cc05288b88037121c1608a3903e610840fb80af0bfa104c0d781b104ba0c2c1758982801f0d2c1a6887706ae017c16087a509fe1eac18688ed0826003c21740178f4a03ec04340039466085c01e8a3f008200cc0098487058228e40088ddf095a12cc1a18a3703e6355c13d8c9f19962ec41c2846708c6116458880171ada2f1c62680211c5e1b5c31a8adf0dfa2884001888b0d0a1a1c4d94003800611642318467090e0b0451b81f304f6108403785fd03b206c400d84130555000e61b84c9000628fc06f4003803636f400180e70fc1000e6d58e1f1ada355c5d880511582065c04a872f135224dc6e080030836016471f8e4113c62ab41ef893902d2008c1d183b710f62bbc0244059935224dc39e8bb10382057c3a38147068a054c72187dd10f63734031803f076d000e70f89a9126e36ac6b684870582355c5d88a2b015e0164001802316060edc57780970e9207043ee8e41035624e45b3826080b336ac5d882cb155a0f741ec81c11562015c36c40498fba1d2402c81aa807b004c51c8a3f008200446ef8217068628dc0f98d57146609ec64f803319962ec41c28a2f178a20ec12480f30dae2b7c00b803d186e282c06781390326012470f8c4d0f3e35b4717800997620e1407986d715be1a4431a86971b56327c3f08ac1032e01340aa80950e5e05a44d483e30012008c36c8096809b36ac6de801e809338bc0198d57042e0d0c51c8a3f008200445178ccb17620e145e2883b01e61b5c56f8c9f007a30dc0678a37141604e40c982491b561e7c6b687e10c6a) (ReplayFast.packedGroup 6 0x104086818514820b04519817f04fe03fc54184210b5e0cb4169803b068e00543b04049978e36f45ab872f0092058c46885f70bf217b40728a21164a1f544d48937052a013c02f8809168e03ec03c8072809f053c1a2813502be2ab4019813c80931ea4519805f136623f45a38028808728f43bb842f007900fe07f88fd14661084385854d1692107412487f313920e5451787ab057a1d442a2828700be02742128a7900a500a62a18107135900263d58bb1070a28dc62680210dae28cc0ee806701ca000c51f80ff1aae01040088a4100261c2c022870304fe22cc0378025147a07dc517800901b600a4468879f1ada28840bf819d00461bdc34b8c9f15720d0c6ef84211c3e03bc717803d0eb20d543d0804d0fc224bc6438088807b28f4160804314cd00ee4688a3d04ce290424382c1146610842fe8b650c120e0c3ac85f306aa057425c8b17163a073a012c0ff049228bc3d5803e802728fc57f4011800628fc008892d060226ca008c01300061c2c51f8111117e05440208a37004a00ec0dd84af01d218ec3cf85ff021225c43038069004e09f40f98189146628ec21b898f06ca1eac3d384ff011e1d444d28703047600f4243842f002228cc047842f058207cc13e87b70176057411a824f03920c44451828b11062dfc1de84930df5004647e89b301920b5c2a189ad149e1d84062810705c62c5c12784ad002100ee001803b0c75010e06884128037017c01387d704ce14641ca81bf003500ee0018a3f007619f433f89b280771eac51f88bf00061e7c51d870b0e0600f40128a37116605440098a3302fe067402f827d0076011402180bb086e0422021c185008228cc0fb842f00be09f40378267090e1ea44d988fd05ae150c4d68761006a11d404e8107162e0acc249850b07220b2c08e81c4807f1084385854d110e2d243f98427057a015201ec01300061c2c51f8111117e28f42a688870fea2d244ea841d0ad61af411e889f0c62182a01dc025146e000c51f88b304fa22fc3cf8a3b01b628cc02f817f005202ec21b8108804b2ec41c28023146e004c001870b147e04440a88041145e2f1441d80bf11421e540798a33189a355c36b80670dee048434b8aff0686009451f8a2f000600ec3208643020a0cb201dc003147e00ec33e867f0fb61ea201dc7ab147e01040018013146e28bc5198aff00e21c2c54186c100de092451e82670f2a036c01487b702ba05fc0e781d7007628dc20986f3126900ee21083090351009661b81bb01d218ec3cf89710c0e01a43bd802704f606246b687ab0f4e068c04984ff14421d444d280db0e0626cc00282d90bee1edc4bf8b8302ba05c47178025147a36ac1608487164a04dc6ef803305420d443f08ac1012a26a41fe812b10f636f46e0403396be2d8410f40298fb61ea2009c003147e004c49683011365004e014834317620e1462680210d1a08ac5198e1d00061c2c51f8111117e054436b80331ada00ec0098c37095e03a431d85ff021225c430380690992355c4c787a7034601b40498e2f1bbe1bdc3a88dab0dfa07c411d803d0026000c31d8069147e03a445f87a70ea207c411d870b0c0e25c40d18109131e00ec2ff811101b60cb42d785b7097a17dc3db89cb1216243c4888a4f0d66220451181e50b2d00f65e3839b1b7a1cd45ab83970e5e01dc0fd89a90faa2c9451080e501c60482009c003147e004c33e867f1365004e001863b146e28cc01d82870052000c0bf805f117e004c05d84370211004e01480331ada28fc00187951aae28dc519803b050e05fc21288bf002606743e180411166099c3858703008a054401e8a33146e36f41a18bb1189a00841c286d70d1a08ac37b86fd1bbe38bc143805f193e3874083839507260e440b080e11b562d5c39781fb13521f545928a21166e321c3dd403d9366150c40589ac807728cc001870b147e044445f8a2f017e228401d8003147e00f433e867f136500f651f8a2f0006036c14d8003147e1c2c5198a370f0200a40bf8425145e0d0c45f87951aae00cc6b68c4d00ce2f145d8883b024228841248dab164a377c01083850dae1a34115838f0dfa004c70e8151033a1f0c09b872f1c5e07ec4d48dbd0fa900ee074863b0bfe04244b886070f4e068c3a880db03e21f6c25e80050e4617dc3db89cb1706242c52788030d66220413686b8806728fc3cf4029947e28ec3cf401b946e0b4c1878965025203da009c8bf000628fc3858a3d0d7615343cf838b110e1fd45a489d51476067c00d844d0d4628bc2638215084e28dc519805f050e1eac51e8a4113aa1534385864d14fe11341628a7900260b7420984230085006e51e802915ce28f452089d5117e02fc2a6870b0c9a29fc3d08753003610542e9836d0f0608cc37588728053290445f80bf147a1534385864d14fe1e843a985730ba60db442a8872804b153445f89d500d211ec10580288047321c03a401b947a27541ac4013947a29040f389d50d45000e51f8003125a26144d94011872207b2005c761094e10bc4cf400991420d343a6842f021e0c0a003c00b0ac1000e07f8a33146e00cc6658a3917620e146ab8a3f008207cc10b83430022377c0098487007a000c62680211c5e1b5c31a8adf0d2e00243a6834b08ae2c446de8d6d1442006c0038e1f021a30dc26480230012085c0198a39007a))) (q (q (ReplayFast.packedGroup 6 0x227400440158e3e1c2c25a40139482181c38c8003147212dc4b8827915d207f435882c3124e080c20a87590ac21e844d7400b89ee002a008c3ab075a100c048400f85121f7401b4003800628d2005c5cf0b35002644387f50ac9001e3ea80950c52050a002c12f012a37041ff4003947e000c49687a90f4e262a001ca3f0006001433e867f136500160098a3f0082000c385863b0f2a0044022801b001e001400382d911a217dc4de85fb0f3e28cc00b8809001628fc02080030e1628dc004863b15061c0c13f800711a226f40ae80111482006c243800f0582005c3a68033101200146de801306862ec41c28c3707921b5c01187951aae1bdc3cf8d6d0dfa38bc62684c91b56377c70f854905420394510801f01b21f82005c74d10da1eac3858a3715061c0c13f815d1482121c16080331166164c2cb8a7f09fe002c3d58a2f00be0b0413f8a37013a041c2d880150a320e4c1c88493070e0092005c029134a28bc02f815d14820b0451b8387070600ac1c9800b0136110c28c84930049002e00581250656093c5a0402b934a28bc02f8a41090e0b04308874516c61d8423a8129024e2c4c58b8493006100a63ae8371091a14b4488890f1445009609481e2802f000c51f80c9146e004c0028a2f0012001c4688a3300be26f40ae863b0bfe17ec2fb82d9001e01040088a410036121c160870b0e0609fc02288b315061e543d580170eb200941a385890a222574100865d069a0d2c2118877061e2d040e7810b0fa6012a012c86b111e1d643d58041002a11a40128583047a197408a826b03fe277a012c9fb0b36269427b842f052d005e3d58003147e032451b8013000a28bc004800711a228cc02f863b1166010438589bd0bfe17ec2fb81630022290400d848705821c0c022856501f60e5444f8745020e035400b8347004a15fc11e85e504020b3c4b987cb0ed604544308846804b28fc00180090c76001c3cf8d6d0f2a355c5d88385186e0f2436b8c4d09921c2c02280050e0609fc51b8013145e28cc02f8565072a19ec459874501aa0a840728a21020e03ec1a180230dee1bf4020801b1c5e17dc16c8163178e003c0088a41090e0b046ef8e1f17b615841a884ff09ee1f844d28b63009a08943b082c913da22941b5401784fe28bc519805f0cf61eac52085930b2e29fc27f823d024e26941cd80730ec21cd40578397084601dc32d40158f5628bc02f815d058209fc51b809d020e16c428c821f07260e4424980bd1362011c56786b4800f28fc003880b1365001e51f8003001218ec38580450e0600145178a37002628cc02f8007111e1d646de834317620e1461b83c90dae008c3ca8d570dee2c446b686fd001e36ac02080111482006c24382c104fe22cc6ef8a831c3e1eac4d982d70a8626b429e809d020e14641c983911c5e3134264801509fe00ac4fd823d0252179418b801707c625945ab82a10e5e03943998a21164a1f544d4893702be051c1a2813508be11ac10d88ab080a05244d8401780260d0c5d88385001230dc1e486d7004628fc00187951aae1bdc5888d6d0dfa03240028a2f001e36ac02080111482006c24382c10c7622cc6ef8e1f01a2278c15080e514422c940a2872f0e661f544d4893702be051c1a28135119a17fc273898f091a25840be830e802b0b044d2830d06360c54047800a800f0bd44d98395005100160078a3f00820044520801b090e000c31d870b0e0601144598a370026036c3918a330f520cb429482d90bee17fc00285af0b6e005c404874d000e13dc436800709fe0b043d085970f560b3c1a389a50ed600541b584750a5a034a00bc8a1017e0104243870b14f623a4283888f0f562bec1b88335004900160018a3f0c761c2c3818a33000a1ea419685f71142005c0088a41147e006c51b804100061c2c004863b150600ec717870304fe036c51987a90a520cb44de815d090e003c160874d006620243cf8d6d0f2a355c5d88c37038628845e2801306860e141e486d700461bdc37e8c4d1076377c70f82a1009a0d443f0403b80260d0c0078dab147e0024001879f1ada1e546ab8bb1186e1c2c51981c314422c9431d80db0e061ea429485ff070a0f2436b80230dee1bf439180bf1bbe004470f80c914f6223c172862509ce04dc3978dbd0faa38bc0504025934a10ba00bc169170d003e51f80410022290400d82c1000618ec385870304fe01144598a3700261e541c588870fea2d2420e824901e213dc27889c9019208f41ca8a2f0f5601ac01282d911a217dc2ff84451466045400b8a15001e0e9c16488d4804b1fd42a2809d142a28ca00dc0030c761c2c51f8703008a22cc0098a3d0a9a0e2c44387f51692107412480f109e22724064823d072a227c05885ff11a2151404e8a15146500260088a41147e000c00486410c86004c00d867f0fb5006e3d58a330c8619041968a2f00be296451b870b0f02109401f8a3d058203fc02081f711fa108402189450a8626b404e801b05820b4c3ac81bf0b260e542de84ff057a145a004ca3f0006002433e867f1365002651b8013001238bc0088003147e290438580450e0609fc459806f004a28f4020810d030a121c1608dab01fe355c5d883850046313401086d70dee28cc0ee83431bbe2a0c2108e1f0f561e7c525803d1ada1f0c3ac86fd00921ea43d58a3d1166) (ReplayFast.packedGroup 5 0x153c70e822f062e03043978733001a332c0a8879f1ada1f846de8ac1000e37044d4887b011a24dc3ee816700f900366ab8ddf145e228451a8e2f0a9e005c6d58003148a04fc04a89a9126e008c6ef854f13da05941a28135001a02346de8dc0801f00e4184400b946e28cc13d800500060fdc20181f3075a0eac00d82ed00121b2400589830c9e06142ba8035005e10bc0d281cd06762dea005c01b146e000c3648a3304f601bc3e18a3517620e146438325189a00841038a3f000a100c1fb8c9f1c5e234c1a18a410a9e387400b8dab001201d45178bc500ce20ec4508121071e00ac51f8a2f114228d451b8a33002a09ec00d8003000a100c1fb81f3075a234c1768a410012173c00786f512e2007c27b800b0b8e1ea41a3809d004a197c33584d7039e01740ae8577085e1adc01380130fb61a5424d402b845e02d42668ddf01fe355c32480c10e5e1ccc4b8801f00561f146de87d5135224dc0b28345026a00340468dc115821f846b6879e8057000c0b689271705008e0118165068a04d4006808d0e962bbc104839f0ed20fe45c140258c6e1f6a011c88b0d0a0092007ca2f0b9e150c2ae81a0800b28fc51a8005125a26144d940058006006c1768a41001228d451b81f309de28cc0c88431051a09ec20588bf08321c6437a800500be15d427686f102ba265c015803105b6104c59e8a09129900160048a350006006c519828d0dea1c640c882ed0862102c20c8a4101d228dc0f98a3f04f6008c2778a2f114200a4002816f05b605c42a4805b0b9a1e842ab8b8313f61d6403083f9076600b405184d916fa1dd403f4005804635b45198bb1146a000c00d828d186e070c51b8bc5145e20ec64f8a41001207cc27782ed147e064462681cb0ab60e1464383250792081c03a838f09ba0d0c00b8dab029a03a4218840b08321bd4014800511422904418888b0aae203c4f740059b7a051445f8e2f0a9e38743c1879d01d62dac40680b31bbe279c4758b4d0e5e22342f387331aae2b1409f8747012e0014007403191ea0b3c4a78b58805713dc3dc40298e32002c0d185430c6e1f6a012c9c310121d6c40886870fb5008e51f879e803f28cc030812d0a56069c25a401b947e28ec3cf4017946a000c00b84b7008228fa00bca35002e010451f40178006005c0c88a32802f006c00b87aa8037000c00d81911465006e51a8a4113aa006c51f88870a9a002400187190dea1b3c2d28a37003e2d240f4819a803f07cc53f871f0e160f8200dc249145d005e0e880028013002451a8041147d00265198003032212dc51a8a3d0a9a002414881db0e3228fc3fa8a7f03e9002651e8a3b147e)) (q (ReplayFast.packedGroup 3 0x19fc4d94001800228ca002c003146a001425b8041147d00160028a35008228fa002ca3f000600141d08a3303a5001651f8a35000a24b44c289b2800b28dc0f98003000a0eb41d5801b05da29040048a3508060fb41fb8a3304f6002c37a8007130600442ba88c7095e2e0426f84ff03d60c244d28b63067610bc0e640078012000c51b8a3304f6001420183f707da006c17680ff000e006400e8341001e1752003c0171b56002c51b8c37176228bc41d8c4d193e2f140e58a33146a070c51f801b000a234c001827b00121bd4520897101d200a407f8d570c92377c1c28c87064a00841038075071e13340448e2f0686) (ReplayFast.packedGroup 0 0x28d40008003000a28e2001ca3f000600144ab88b302ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000800800000060002400000000000040044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000800800000060002400000000000040044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000800800000060002400000000000040044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 102, 154, 157, 173, 174, 203, 215, 231, 235, 250] 0x400088000800800000060002400000000000040044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 101 ≠ false
    have hv : Q7.OrbitH7.ext p d 101 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
