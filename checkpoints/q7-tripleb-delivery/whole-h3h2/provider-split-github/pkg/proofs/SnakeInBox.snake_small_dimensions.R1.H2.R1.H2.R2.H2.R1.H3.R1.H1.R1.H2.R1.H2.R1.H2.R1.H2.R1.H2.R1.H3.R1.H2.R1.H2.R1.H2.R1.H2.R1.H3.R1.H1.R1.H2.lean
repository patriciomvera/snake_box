import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1da394568a5)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1922a444809) (leaf 0x148689288))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x12789e)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce38c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc658523e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12f82e)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce394718c3)) (.fork (leaf 0x1da1b435865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb5d64234)) (leaf 0x17e2bc5388f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x16228448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xeedd63aa)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b859) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd55a3246)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c62cc51883) (leaf 0x153876))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10960b414)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b23544c859)) (.fork (leaf 0xda1ac2582b) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1b235c6a8d3)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x19a2744680d) (leaf 0x14685c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe7dc8250)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf21dc39857) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcdd94242)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239452865)) (.fork (leaf 0x1de1bc3582f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d88a)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x85)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d8aa)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043f879) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda1ac32863)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x10e615428)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433829) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63cc5d8b3)) (leaf 0x10f1ab))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744688b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x128820)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d432855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc9d8c240)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x15222414809)) (.fork (leaf 0x1ba2744d895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ce38c51863)) (.fork (leaf 0xfe1bc35867) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023fc778bf)) (.fork (leaf 0x13a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12c828)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1de39c678af)) (.fork (leaf 0x1021f43a85d) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd8daa248)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee19c2b847)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10c611266)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 20 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x11518f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeb5cf252)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239464869)) (.fork (leaf 0xee1cc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd1d9c244)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xda19416825)) (.fork (leaf 0x1822844e821) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105e04262)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x6a054)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xfadee25c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14624c41803) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11161b268)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646b8c9)) (.fork (leaf 0xd219c32829) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15623c45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xc7d8830e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfedf63ea)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xe21bc35867) (leaf 0x13a844))) (.fork (.fork (leaf 0x10213d) (leaf 0xb7d68236)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x12e25449883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf0dda256)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e43a839) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x124818)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x154878))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10a60d418)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ba3546689d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3cc728e3)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3945a875)) (.fork (leaf 0x19e2bc4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe95cb252)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x105147) (leaf 0x122814)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x103e003fe)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c437869) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc0d7a2f2)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x5702e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10615d) (leaf 0xf8dea25a)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63dc798e3)) (.fork (leaf 0x20220438841) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c440871)) (.fork (leaf 0x1622a453889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x110619268)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1d21a432849) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be35c678c7)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe65c5388)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x101dfc260)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbcd722e2)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e460881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf4de2258)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1021f42e83d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2b452825) (leaf 0x185703604))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10d613424)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1181df)) (.fork (leaf 0xe21b43582d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11a804)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xed5d3254)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xee19c2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x123816)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629451883) (leaf 0x152874))) (.fork (.fork (leaf 0xd219431845) (leaf 0x107607262)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc4581300)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfbdf03de)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x15224444809) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xe05b924c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13583a)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 21 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de39c578a7)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13623445883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe24e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21d439855) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc758723e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfe5f525e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce39471863)) (.fork (leaf 0xda1ac2682d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb6d66234)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110a1f)) (.fork (leaf 0x1a22c448889) (leaf 0x149862))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12b8a6)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1021e43a869) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd5da4346)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c23746689d)) (.fork (leaf 0xde1ac2582b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19e2444788b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x129822)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc33857) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844e899) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1035ff3fc)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea39462865)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xbfd782ee)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x87)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xf7de825a)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63d479873)) (.fork (leaf 0x2022043e841) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xde1ac33863)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1348b8)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xf21a432829) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da394668c5)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44688b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe5dc4250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x130830)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ca38c628a5)) (.fork (leaf 0xde1ac3382f) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744a893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf3de0258)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43685d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ce12422)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 15 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 19 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12a8a4)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd259d338)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106605262)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc357f2fc)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x73066)) (.fork (leaf 0x1422644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63cc71873)) (.fork (leaf 0x18628c41803) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdfdb824c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x111e1c268)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23646b899)) (.fork (leaf 0xe21a433829) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x105145) (leaf 0x120810)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12222408809)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xff5f73ec)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb8d6a236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1a625449883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xf1ddc256)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd7da8248)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1942a845)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e41a)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xea5cd252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0xee1cc33857) (leaf 0x140850))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd0d9a244)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x151872))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11e80c)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x5d03a)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10c15d) (leaf 0x12e82c)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1f63dc79873)) (.fork (leaf 0x14622c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12681c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a453889) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x110e1a268)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23646a899)) (.fork (leaf 0xde1b43584b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe6dc638a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x108175) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1025fd3f8)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xde1ac2782f) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbdd742e6)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x20238460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf5de4258)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3783f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c2c857)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x10de14426)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xda1ac3284d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb4d62234)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16224446889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee5d5254)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3946686d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd45a1246)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c629c51883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x108e0a264)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11f80e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22844c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xfcdf225c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e634c59873)) (.fork (leaf 0x15226444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba15422815) (leaf 0xe0dba24c)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17a2ec4e89b)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11361f26a)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21a433865) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3945a8a5)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11e23445883) (leaf 0x148689510))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe25bd24e)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c53867)) (.fork (leaf 0xf21d439865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc6d8623e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12f8ae)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1b43582d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb6565234)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10f1fb)) (.fork (leaf 0x1a228448889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12b826)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x141852))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd5da4246)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622b41882d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x109e0c264)) (leaf 0x1ba3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c23746a8cd)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe7dc838e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc39837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xce595242)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150870))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1035ff260)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da39452865)) (.fork (leaf 0xde19c2782f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xbf57723a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7)) (.fork (leaf 0x16a2744a815) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf75e725a)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63d4798e3)) (.fork (leaf 0x2022043f841) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15787e))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x134838)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1d21c434865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ba354668c5)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744688b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1288a0)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x19222424809)) (.fork (leaf 0x1422744a81d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1005f93f0)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ea394718c5)) (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xba56d236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2644a893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12c8a8)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1021f43a83d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xba16c2684b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1558fa))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10ce12266)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x11718f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12a824)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc33857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd1d9c336)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844e821) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04406)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39833) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f23c)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x72064)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xfb5ef25c)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63cc718d3)) (.fork (leaf 0x18624c41803) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22a452889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x11161b434)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec578ab)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19623c45883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc024e)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc32855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x102145) (leaf 0xc8589310)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x18620c21803)) (.fork (leaf 0x1422744d88d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xff5f725e)) (leaf 0x1de33c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e639471863)) (.fork (leaf 0xe21bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x10813d) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x13625449883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xf15db256)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1021e42c839) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x124898)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x20230440841)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10ae0e264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba3546685d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc738e3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe9dcc252)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1dc39837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x107147) (leaf 0x122894)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x131832)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc157b2f4)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x5b036)) (.fork (leaf 0x117197) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x10915d) (leaf 0xf95eb25a)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc798d3)) (.fork (leaf 0x12622c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023e440879)) (.fork (leaf 0x1722a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x110619430)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a432829) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1de39c678c7)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44888d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe6dc6250)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c728c9)) (.fork (leaf 0x102175) (leaf 0x13666527e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xba1540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1025fd260)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3a472865)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbd5732e4)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023c460881)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf55e3258)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023c4768e9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2d452825) (leaf 0x15687c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x10de14266)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1b435865) (leaf 0x139842))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4561234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xeddd4254)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613425843) (leaf 0x123896)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x132834)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1d239c71867)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc4d82302)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x610a212422843084)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfc5f13e0)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e638c69873)) (.fork (leaf 0x19224444809) (leaf 0x144858))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b4558a3) (leaf 0x63e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1358ba)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b859)) (.fork (leaf 0xd219c32849) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc568ab)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19623445883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ee39c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xc758730c)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12620c09803)) (.fork (leaf 0x1762744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfedf625e)) (leaf 0x19e32c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1b43282d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x11b806)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x340580a012223846010) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf05d9256)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1181ed)) (.fork (leaf 0x1021e43a859) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd65a5348)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2a4528a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x10a60d264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xd618c2582b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c728e3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1298a2)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23a473869)) (.fork (leaf 0xf21dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101147) (leaf 0xcf597242)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x103e00260)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca31452865)) (.fork (leaf 0x108a0f) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc05792f0)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5602c)) (.fork (leaf 0x1ae2644b893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x10215d) (leaf 0xf85e925a)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2022043c841) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xee1cc33863)) (.fork (leaf 0x15229c52889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10fe18268)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21e434865) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea3946a8c5)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15a2744888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe65c5250)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1de1bc35867) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbc5712e0)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf45e1258)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c5786f)) (.fork (leaf 0x1021f43683d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10d613266)) (leaf 0x1b235c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x116a2b)) (.fork (leaf 0xe21b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xecdd2254)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xde19c17827)) (.fork (leaf 0x15629451883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x106e06262)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xc3d802fe)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x79072)) (.fork (leaf 0x1722644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfbdf025c)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc69873)) (.fork (leaf 0x13224444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x111e1c436)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a433849) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc5a8b3)) (leaf 0x3543a8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a2444688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c124e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ea1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xffdf825e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1e639c718a3)) (.fork (leaf 0xe21bc3382f) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb956b236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xf25dd256)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x102a03) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd85a9248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c27847)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1338b6)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x11018f) (leaf 0x1478de))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeadce252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a472869)) (.fork (leaf 0xee1cc33837) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd159b244)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1422741081d)) (.fork (leaf 0x14227448821) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105603262)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61d439833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11e88c)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x6704e)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12e8ac)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x18622c41803) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x110e1a432)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646a859)) (.fork (leaf 0xda1ac3184b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1a233c668cb)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe75c738c)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x102dfe260)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d2394628a5)) (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11d80a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12d82a)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x20238440861)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10e615266)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c728e3)) (.fork (leaf 0xda1ac3282d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb5563234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1a224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee5d53a8)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3945686d)) (.fork (leaf 0x106a0b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd4da2246)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62ac51883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11f88e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfcdf23e2)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19226444809) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xe0dba372)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x17a2d4568a5)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x113e2026a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 21 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 13 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3a285c79f0f320e82284c96d03f606141164507872a1202282c3a70a0712bc23b44ff8ffa13fa280c4f30f9613fe40083a0857b0af41c644fd92d612bc047820289f703f407f839089f312c423b44f78f561ebc1c744f58f2625ba279c9710f8e0c143e5448f891e1a52233c2bf08cd13c66f58dfa87ff0ffc62344ef87fe3112276c3ff188513ae1ff8c4089d30ffc61f419b83362d72273c19b16b513960cd8b5889c7066c5ab44e183362d520a7c14f169d13760a78b4c89b3053c5a544d7829e2d2226ac14f168d0f5e1eb8b3089a70f5c59744d187ae2cb2265c3d7165513261eb8b28898f002c59044c588422b4a261c42115a113062108ace897f108456644a987f22ac2209c413154112962098a9e882f105c5494441882e2a421efca8308820f7c53a449d888229c224cc9650a590a964b182a4826b257c09a404f92c6013a24ac9190ac21a7a246c975126a1cf4444447d812a11b61c180f088d30dec1a2446786ae0d1a232c6570ba218aa20cc72311361d52200cc5918b60a8639f82a112dd0ffe61d800118790f860dd8968804f03c401380f687bb01e403943db9552158c55543d7964a0f0c593414f96862d140a6c14d0bca25ac0a78974829b25a40a6896a87ab2ccc4d98b3482ff2d7c5b0817382e605fc4b3860112d1066e5a883c916a5030e2c380c312d903be5898b11135e2bb2005c00b16022c3a005c46501de108456a841b158e106455b8413154e066c1eb83db07ba0f841ea800b1bf237dc51b400b801629121eac3d514a50f861ff8a5c87bb0f8453543db87ba29ea1ebc3d71515066e2008a9881df108420d83f90826105c5748aeb15ae2b645698ac3158a2ae45598aa1152603bc1ef83db14e629d45378a6303362982077ca8301de29f2232c42108360fe457e8aff15da113c5728ad3158a2ac4554899d1555113e5768ad713562b62220c44114be0edc530444187b6298a210cac9078a2b2a20dc3f908322ad21fcc41b08420fe41ef83db150a2a1c53f8a7314ea29bc531818f14c1108620b8a948837104c55144198832105c2008a968833104c5524417951a000c547441395360ee454e440187ae0fe454443d787ba0f5c53c43dd87c20f7453443e187fe0f8452d43ff87fe10046fb8df5146910060058a4287ff0f5452843f987ae0f7c53b43d787ba0f5c53343dd87c20f7452c43e187c20fe46fa8df314650fe60058a4087c30f5452743df87ae0f6c53243d787ba0f5c52b43dd87ba0f7c6f98df114610f7e0058a3e87bb0f5452643db87ae29541ed83dd1bde37b451643dd801628ea1edc3d514910f5e1eb83db1be237bc51743db801628f21ebca4b07ab258c523400b92be28e2004c00913de002a1e9c00913da002a1e8c00913d6002a1e7c00913d2002a1e6c00913be002a003c0091396002a002c0051326001a1e4c0051322001a1e2c005131e001a001c005131a001a000c0011316000a1e1c0011312000a1dcc001130e000a1dbc001130a000a1d0c96512c225fa1c8c96312be25f21c7c96112ca25ea1c6c95f12c625e21c5c00b12ae00221bac94f00150db64a6800a86d3252c005434d9272002a1a4c83b00150c5e3a9800686271d4400343118e9e001a183c74d000d0c163a5800685fb1d1c00342ed8e8a001a175c743000d0ba63a0800685cb1c3c00142db8e16000a15dc70700150ae62fc8006856f17dc00342b58bea001a159c5f3000d0ac62f88006855f17bc00342ad8bda001a155c5eb000d0aa62f480068537179c003428f8b7e000a146c5bb00050a2e2db8002851316d400142878afe001a142c57d000d09fe2bd800684f315e400342778aee001a13ac575000d09c62b8800684df15bc003426d8a9a000a135c54b000509a62a4800284b3151400342538a86001a125c541000d090629f8006847714f4003420f8a76001a100c539000d07fe29b8006836f14d400341b58a16000a0d5c5090005067e283800283371414001418f8a06000a0c6c0070a0200120b5c00709fe00120afc00709fa00120aec00709f600120adc00709f200120acc00709ee00120abc00309ea00020aac00309e600020a9c00309e200020a8c00309de0002099c00309da0002097c00309d60002094c00909d2002a091c00909ce002a090c00909ca002a08fc00909c6002a08ec00909c2002a08dc4d90011046626b8008821b1354004410b89a60022083c4d100110396265800881c7132400440db898e002206bc391001103361c7800881970e3400440c987160022053c2b300090296158800481470abc00240a1855a001204fc2770001027613a8000813709c4004409984de0022042c26d001102060af800480ff0564002407d82ae001203dc155000901c60a9800480df0544002406d82460002035c11f000101a608e800080cf04640004065814e0012031c0a500090186051800480bf0284002405d813e001202dc09b0009016604c800480af01c4000405580da0002029c06b000101060348000807b0194002403780c20012017c05f000900a602d8004804f0164002402580ae0012011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x95c11b480999f614d467e480592da1b5450586d88cf725b4377867a834306844b342cf858e0b3c1c643d592ea12e44ba814b07a9200e05f80bb07191ffe37485610b391fee4b4817b028a0f823fbc969027e07240e247f584c2011407847f3972a197c5cb47f1873e0e323f3c00909bd1f7e40a881d13051d9e3b38a808983130458446078c0e36fa3e7c6071b790f6e1ed8aac8e871d0c55e47cd92d6025413082028f8f25c4393882b0f8d0d864b883610f8b1c9c3e742e7995a0b9c65747af887e115c1c984308f5333ec4018cfc8f4f14843be4793804e0e423c1c66d03d60e843c0c00507211dbe610825f183d1cfe5f98bcf17ad1bf665687a1195d189e1a289a9069d117e37386d488af117c4b788d308ae25d2286c14b07f9140e285873f0741131e06082368387070c4b444a9922624344c1444f8696274c1a244218ffe1fec4c1441b8a0625da1fcc96b012a12e4101437186a60dc41a7426788ba059c21a425f84be099c37e896884bf097c4b643d783fa07ec1c6433f867e200c4b842e185c225ba1eac4630c4d0c9e1db850c83371a74501869882ff245c0a7c5cf0d2903ee07a89a101f503ae19383231301002e1ea876f0336053c2098b4107ae12a40bf800b07f2106c2108b211646113c0758ad91626162455540eb95622b142638ad7162203ac55c44c795a62b045688ae715f22c04585417f82fe2b8426380ef15e912a626380ef09522be4586800b16451dbe0bb8b6a87ab2dfc5be876f16da0f545b7476f88262cf426e84e709a705dc5b4441389a61dbc2608b0d082612a457d476f963e13045808b088983104c57b8af5089e105e1ef8adc88270f7c0bf8ae287bf13043b787810826105c3b383de8f030f6c557476f8e862afa3b3ca7d009629fa3afcc2d000e30ba3a9cc67000a31a23a8cc750ea231d41668c768ea325bc3ad8c768e9f34bc1c38d2c8e9b364445e8d8e8c0f36ec4948db8898b376c1e98ddc8987378c0048de4895305fc57384c50e86106c561417f898605fc1ed84a882ff1d0c560417796be05dc5af817f12da181c5b0417792ce05dc5b0440198b610044ba82a318b1080e101896a8e97245c3a4c5d70d291d1e0a081c903851d164b481cd007e14ca3a1cab9012e2aea0dfcb11162616bc2d483a08377329c65d8cbd195a32bc65089d9192d00e6290895f007101be4b481bb00de06fa3a0c297058e09ea39fc7210efd1cbe2ad869e8e2f175c34d47138f66155c2a7464d829a025c101425992d21934385825907411c464b8870d14461f32387c6ab0d46154a386c7c512e11c2e4b4864905521932355c6a70d56142a384c08d07211abe5f186af17c91c1e4bb88ff1446241a106c20d12d51c1623d89768e070c54051831a8c4f0a7c1fa44098c4e259a0b9c1730c0e25b2026c1490405012e026804b12d1101e203840907211b8e1da83b30719110e21c844313011b7e3d387a907411b5e3e389708d8b122c1cd84808d7316ac2d689828d67227444c889711360e842d285a713051ac66ba889f1aed1a8640d88210741192632489688a5710c44eb842a809b0134295896e8d27212c215469197c608745f2468b8b6216cc4c146778aae1662339c6770ce6260a2ecc96912de176422e857f05ba06ec050806f072119ee4b686030d121b5233ac93512ea0b0c4b5466f8b82224a335cdc1097a370a334c50b07421c5c3be46678dde1b5229ac81110160e82230c9690a6a1184331c9b5038119864ba87330b6e228445289828ca715a447f46518a161de216fc2df12dd193e5cd8bb08c9715844b8463d92da17f436e4635874e114c21446338f9e25c22dfc73d11a215121cac3950b7d18861d3861f88aa10a230ec27f04ee165a117c22f12d9186e4b481c5136e14ca30bc88d143622422dac5b512cd15ae146856a8c27180c300c5cd0b8517e621489e1085917de6d183cf1b4917d64e3822e8be70e6c23f45f199f60cac67e45ef9aea35dc45488ab074117b61d087210f9d17ae4cf80f48bd3240c50889088bcf333c67143cd9a720f3469d45c79b8a171a2f2c3a708ed177e1cd84788bb325bc22e82de8aeb15d46e745c78aea3732185c30b12e1171644c8897130514ee2fd85e30a751706498892d130516fe245847e8b7b223c4ba45bb860e0c4c3ba45b992ce189c15786248b6f25d44458a2b111d0c1613c83048b6b0ad41588622860b0c141d04595905e0d1a182c30506221dd22c9c67d0b850c2e18589cd06190c1613c83048aff25a422e85328afb196432e8982881735d42058d768af7235c21445798f2e27d43ca45778eee287c3ba45759b920f446e545738d161a241c745698f6e15a22b8c6d714221b722b7c79d116e1de22b6c96d03e608b22b5c2890c4915a63da838e838b07144b4456584fe0ac41d045538f361e744c142a1854225d22a6c9670c4a281c311454b905e0d1a182c305074115265f1821317c915164b7878f143e1e322a1c727122a21aa118c23112d9140628089708a8325d4287848c845b08b44b643fb87f627441fe42e585ca0e3a266c3d1099914fe4b783a10a161cc43ca42c392d2052c22a83e0857b0b0c15e453d92ce146c32d862c8a770f0c34285cb0b8514e64b485e30c9114de1948325072114d646888d30a6706fc4b4452d8d42142a28fc79114361e52287c84d109e) (ReplayFast.packedGroup 6 0x211c444c7370e29221e6848d0b0be222166778cd119b5220e4b685fd0dce1b4a440cd551ad521f66aa8d6689d7352469284ea908b34046894401880233c241bccd719e11e0e66b8cea8edf32cc663475f990e32723a9cc8719451d463af87508e9b2fa45ff461397d23012303cbbf17a5164e5df8bd8899313245d8417782ee2e32298cb73171913a60bb8b8689c32dcc5c344d789ae224468a44d7894a223c68144a58802223467644018802222c66c440188022224664440188021dbc65a440188021d4c64f44018802129426b84e918a110062008c88894b13842528887182d138626a88851801135626a888317d5135626a888117a9135626a887d1781135626488451765132622f84e11739117e0bb84d517110f761dc83dc82ef13240bb8b74816305f44b681670306117c4b34073877202c403c81f100e514be33281e30f0513c630488430786178c2e7859289cf0f0c42486890c25133e41b853087132514297436b87120daa24dc4cf09350d9e26783668493133c1244137899e04da08bc4cf022d00ee267803a87bf0f7c273444187be2c14220874d163113261ef84c909e22c1a2fbc5f70c0d22862fb88a08ecf1d9c45049019ae6360a47fcd711b0523e66b98d8091cf35c46c048e39a9e358246fcd4f1abd237668e84ee91b733e468748d999ee343a46bccf91a19232667b8d0c918f333c67248c5995232fa461ccab197d22fe6558cc0916f139464943ff98160ffa455cc0d07fd22a65f08bf6914f2ee45e5400b80162ea2452c00b174d139e58284c887bf139c1ef8ade89cf2b6c57944c39ba6130a26ecdd10985134e6e88dd68827104c5c8449d88262e3a005c41300162e4a20bc49d16ed104e45284d309ce137420b8413167d229624e8b7a914712745bc44c39baa130a2bacdc70ae9181e6db8606914336d430347cf9b661f3a449cdb10f9d17de6c685f68ecf362c2fb474f9b121d9a3a1cd870e8513be69584ee89db34a427643cd9a4e0f343a78d32879b0f3469f489199fe223e674888d99aa222e662888999621dbe64d875388023212272cc5709c9138e62a84e289b3314c26c4751989e135a200c4e90ea21d4c626840118b91d4e3a98c6a8ea31d4463c43ff983a0ffa265cc1b099512fe60c84be8ebf305425244e9910e13a43af8c130ede308a3afc75f1861221e5fe888597ce220e5e88881977a21f65d78845973213865c284d582ee2dc2264cb17088105de3a6817709c2135459b8b15099105de0bb8b628e9b2c0c278cadb15dd0f6e53783da898b29b41ed44c389e2130c2628de08987130c6f444f189e21d342628dde8e9b130c6f345f78bee36843a68d968bef17dc6d547678ece367c3a68d948ecf17dc6d447438e8636743a68d928e8717dc6d344ef89de1d3c69b44ef879a350a276c4ed0e9e34d2276c3cd1a8113ae275874f1a6113ae1e68d3c89cb1394275840118c913ae3a98c7289cb1d4464044e389c613942008c6289cb1d4c63844e38ea231fa26cc4d909c6100463044e38ea631ba26cc75118f9135e26b84d90802317a26cc75318d9135e3a88c7a87ff0ffc26b876f1855135e3af8c38899713bc265876f1851132e3af8c36897f13b425f876f184d12fe3af8c34894b13ac252876f184912963af8c32893b127427284171676136224ec17716cd110622084e309ae132c59c444182ee2d921edc4bf0e860f6c2528441093a1d9a1d6c3ad12ea211243dcd9908ae366a43cc8490b9e1a142e1487792de142c1d0877d05d213d2230c8d108c104961e1817b028a04921b0c35b06c121961ad8971122a0d821c0c38106951d06000874087330f0c1cc812b024921761dc80a9011e01ca389c3b90e2517ce4bb848b0be5061606081ef04ae061411b46018786180235cc3b9012601ca359c89711321ae43594179878605e40a381248cef160c33b45bf8b7e25ba232c46512cd1bfe12f86fe8833001420c45058a0a25da428c31b13a20c72425c31f13420c6241ec59b13f2168234ec69d13f61a6a23fc47f12ed15ae2b589668bd717ac07c453b909e14ea2bcc57912dd15c62b8896c88ef11dc4bb483b88fe25da1fac3f512e918b631689668e2b000438a4839911625d241ac89312e92076446897487a30f4449d4755800a1d5240ac88912e91e36448897489b71e344b743d387a6136a36cc6d912d91b5636a896c8b030f142c047c98f9225c213dc00104f51f2e3e589708a8f000c2a3451f8a3e25ba3cbc79712dd1e563ca896e8f1f1e3c4b747918f2225ba409c3c302490c261848970861f0c3c4b8430d861a25c2235c3b900e500ae1db802a838307044b443f787ee25d21fec3fd12e90f3e1e7846a837b06f44b441a98352259a0d1c1a312cd06960d28966834f069c4b345c38786170a103c20712d50826104896a840b08144b54273800e09ca105c20b12d518a631489668c47188c4b3462b8c56259a312c62512cd20461e9894885c70b8c4b742dd85ba25ba406c90312ed1b764838976801300244a946db91fe25da369c6db12d9153e48289768a4724044bb447988f225da119c23312d908d611a896c89bf0ee42a744d18dba25b201cc6d312d9009600484de8047008c0128038898322ec494886a806b00d42918966882f13442608b1b01de2c745808b0515e2105c56b80c315b1130658084c09017))) (q (q (ReplayFast.packedGroup 6 0x105c5c58b9e8bff21ec2ff48dd94f62372275ca7d14f613aa3a1c87b0e850f3653d83cc914713144514751880a1d4226cc40509b1135626283db09aa3012271c40509c522de20288b6893b131424e4aaf898a105a0bbc3db098a05da209c4c5082512961ed8405098a1292274c3db098a13a2556c3db098a13545ff44c9898a0f6c264445f898a0f6c22f40ef898a0f6c07748a78016229a200c4c5080a0f6c200476790f61d9a2fbc87b0bed228643d88a08e9f21ec3a748e394fa238a46fca7d11bd13b653d84ec89df29ec68f84ee955729f46a54aa994fa3532553c5830b0a0e3a25ac82d1021099625a845106fe09940124aa58292204a551c38d053a0c52550c14b04152a7e4b8838f153a1c6c36b4a2f8e7e2eec5e146a98d5a1aa41d048d392ea0e8449587330b790a8e469842885430a8c1504a138e7228ba3e5c7c914261f2a54ec7b10f660e3a54dc455028e0f82527c915149d2a6605780f6938306f44e081c4861725c429b830a866f11740c08428865f0cbc19b8980952f0d6c1a54a9592e2334c2f889fe952725ac25c814b04092a46495883f0c2d2a3e41f892b10e108d64b6817d04aa08d2546cd7d1afe1ac46b28d6895171bd43124a899aea22cc6bb4a8787b6131422f864f09921fcc5c149e588562794216442f888a059c2174a858296070a173cc9912de32ec65e82e71942320c64544c38aea224c2e384c295071d5c3ac838e9503227c208897494f30afc1ae8346914b0e1c1a2400b898a22945408b8114fe29e40054a81893a002a53fca3f16d929f66a283ad1a8d131659985db16690f6e1ed8521098929ee691882f1a41130e6ec84c294f3105c2094a778fe62dba53ac8fb11de2052539c0b713a529c64b8855f10421c32459c8b311620e82064c0cb01920c6a537c96f09ea1c2c2854325852a0c9442542fd85fa1e32536c71d10d529ae016802a94d30e844a5872306261dfa186c5630ac20c32533c9f70b351ca64b887290ac21b5a4fcc9f90c6529962b185610615298e0ad815f0baa252c15c869a94c3115421a4a5f8efa1dfc29088bd034115364b388bb0bae153252ec281010d0ac634a82b10d3126be37a89ae810f0a6413d4075810e01d217ec2fd1029296e241848094b305c452bc43f085529561648a5386ee189a4e8c50b13a20e82506c50b141927366658ce119e62732528c50b07421c8c3bf4a4f907e2032505ca0b0efd293625784809497259c32b85d108ca27cc3164437886e26024efc96d04aa277a524c657074107765ca81dd172d291e3f98b8309c1100e20184cd89221332522c49307a527fe66d844199de34121efc69713fe1a62077c3df01de1102521cc8b194119c65ca8671172d29066ba88b31aed28fe5ca81d1172d28f667d833b19f928ee6ab8d68947302540784a3789a6137251acb950cda2e5a519c37b09f703e438184fa8d4333ec3508cfc84ef0a1c13b87ca946318cc13c86d6945f1c6c38a42cb85960b141c64a2d83de07c41c64a238e4e22f41204a1b90aa1a523c8c96f0f22286427a4a17972a19945cb440598921cac6254403880a100a507c72710e9273646d888711ba346446f84ed139928361d085030e42282e4f9877c940f170c1c749fb85661a6a4f7c17312cd27b612d80f093d733cc684407580ea11aa4c6c2c9131927a64b6825b13bf05f411649dd88a610ca2b6c2570ad927564b7850b07421cc43cb49d386b60d1a4e8c7230ef508ee312823b0c5527364738d4d0bfe272e6ad89c79ada35f24dec37d0c4d26ee19f83908bff1d9c3a785751126134c2e384dc8807100c4c045fb8bf617fc1c749b997862f5a4dbc6790c4526ce3bc8a130ef526c62ac84de931f11544c749af8ba21a52129c5190ef225f412989f70b3d26ae2aa84de934321ac15988728eef25b411689bd046509063bb82410efd17b64b8850109fe157c2f6499d887e14aa4cdc9710e4e249c36b49938a3a22ec3bb4991905214742b086f50b31263e0be8428931b05f44c5c45d0851130639385d7098126263e68985130f053440a498592d612e40a587cc92ff030412b80f092fb094c120859a92f71a5413b869a92f324ac4a5497392e2249c3e349658dce18f24b1c477096225aa4b0c0b3016a0e324afc4570859136e22b845d09b52576438892b041e092c311495b840e26d4104430f83f207dc44641a992ce068c4d881a8850725c41418325061d187e0b3861e92b3144c19349578c1618241c749558c1a10aa396c16d07191c6638c872d0e29185e30b897484b3136c3c882eb04b1254e3028603071d254628a83269123200c448494f924e1c9c43646018c0618024a6c3a10a161ccc3cb494b90e621c439185d507412526438830710d5251e4208843071d251638e8714927725c42af8699050e1f2a49cc17d02ce259c373817309a124ce21e892483b302dc0b141d383a6076429b492f83de0492495c89b113a0e82331c17d02ce259c0b986668a6725a43318532924b10ac4e084328fe30e743f8424f849e098c4c0491f853a09ea1cac39512ed24764bb84b108ee246e0fc81f707192436140827a921307240e68536920f051440943af87620ebc1c64905839207341c84903818222461bd8350911f122c240416384aa08f40b1823686c70d8c4158970911b0b44169838c908f211c424838e9117) (ReplayFast.packedGroup 6 0xa7c25c8ab286530ca4045885096bb25b4374880496b725b4340880496b3025418a4b57897e2fb46014b55879a355a471ca950799132e29b83250636022c1c8439982920e6225fc4d7097d0f6e26b83da87ff135c4548bdd07fe2fc445b8c07118a132c2f384ed1192329446e8cbb11ce333447185fe8ea3135c3a84b5389ae132a455c4d711552d4626b83fe969f0dec04a8851004e14da5a6c97112321b5a5a5caf303de25aa53eca7d07210a46148827a9693358c4ba84051ada24042ff86b11af9264e2b08992968f25b412a822c968b02fc022802a8b8717742e182af0ca92d0e04a875a968314744b347c192ee24643d6880c8f7f0b2422e85f88377329c0dd427984f21f043df8240967f103c5408390934f11140b8842a846b25b411a89a713bd19e65ca8679172d1e9665687a5195d2cf65f78bbb0c0d2b4e5408ad2944f25d440a8a27107127ce1ee89bf0c6918b631689f30c552cee2ac86870d291406280897095a7103c5694b3992d6095c104807104052b862b185988a032b842804b378dee1a524ccc25704050b8e4ba814b15bd0b864b782e313320b82370c6e10df21b4a59ac6850d0e0e3a36fccad0dbe32ba231c96f08c6012416e4b33812a0dec18a44d798221bdc607441389ae104c4e28b8a8827104c5d149c5972a2e5c5c189c517012cc648b869492b316144ac4b2f908e281a596c5d70e4e21a64348a2710d52776340868312d625dc25785e487bb0e9c4ee40a981520f7258dc86d142a21c20e7c96f00920df416e41cb839e072c4c04b15870e0d3a554c37b004d264e48c86f50d0a2c52471ccdf1afa33cc6b68d0916162b9a46fcb6f0a62259c5cf8ba1147e2e0427045f592da02dc11e896d0bea08c22b6c56d12d91ea66828d070f52339c3c141db8e3a264a0eac1d503b614da454c8a9179e2f6a3c9c91710d513be48b897a84eb166c13a859889d70a5c1bb831489cb0dec3818792898b13bc26244d989de237a25fc4bf09b1127624e8ba289af104c5d244c59552238a202caa91ab90f6e275840507b6131426b44e389c610142728c94960f138c64844ed89c6323a063cd1b09d9031606280c6929b25344b74a9b82b62c1a1d7c015075d29ee0aa8a7a923f0b3c1c687f1123d2a465488974827b20a458d4069824e04f2033c06900cd284e3ab8a1294bb05ec54d4a4f949e25da04ec09d05de0c7a1cbc39714b925964b2896c92c71a044bb868312c5222e3da888a96570e5c14e890c92670afc499450d92ea12bc28644979252125a043c2c7010d02ae02280aa96530e7414087408f971f2c4b849c1938225a2593c67d0b96180c2e14b25925223943824531914614c2591c08901ed08360a6820d04ae25aa590c0c106952c7e1d483ab07192c763408522823310ac21481190892260258dc561162d2c6628c877c962f1c9c49387d0962b172c34a4b0f92ee1eb449a8a4e961b158437a874a857b0af421e842a810f0ea40434b0b9a3213b21d7c3af010d031e063838c96131eb44bb4b07925617544364b058b9e170a535c1f314990d461be8350817b02e405e838c932f1c9c4c940f981ee265c07c48dd91ba237a055c0ab02ca29aa581c6b112e92bfe22f84c90c9e28fc5c04aab9a0a0f365558d17079922b64568d7692b7256c4b54a498cb6292257ecb1302122c42546ca8d0e9d17be20585ef12e9276665689d9195d211642284ea95f725b401c89fd0da51d6e12b80f6859b0b343ad896e95f32f5c5f64a8b92ce147454549cb818a22323a3c74f1552272a173cd7d0e9d06ee0dd82e68d231d1c4b445498d2215244c043f587ea02941fe4af7922e2a3a21bc43b086d1b1625886c495eb25d441f892b0f19247e14b890c8a230ea448f43278a220c9a579c96b09720132578c0b915d52bbe5f186a917c907a64b3823d034507960f281e913012bae048846a815302a4055838c95d334246be8d191ada13b4573caa91ab5273e04a89ce95cb11741f04ae38dd622e44084ae18aba0e8256fc97508aa0fd256ec97508aa0ff2207c40f113e25d24d2c0f1134a03ca56dc14d10252b3e150884a939f0c6c4e78318825b04ac096886c8ccf25b44a98666940b05440978acf12d91766150829f05bf25d441a8a051039010e04a831a807b25a42ec896f12d2010c22e82df007a15fa56ac6e90ac21662569c8b315a3000c1c84acf8dce254c36a4a0190da28044394acd904224ac565c003066a0e42564c9190d292b1e04a896a8e771cec38a4ac5922e242a103c96b0416267c10341c192d207044cb81c28bb301242ec4ac384be2b0c4b5448d91a21232536c38f108e29b2561c0950405019e033812512d52b0613083e0957f20fc49a890a805f00dc01781a4957b04b434a89169577176c0d246ed8dce1bb40d14ab9812a03ca09ec13d02da204a55bc0f500b203c2188cab7004e1c0c1c842418efe090418883a083eb07d44b54ab781fa022c07b4ab592ee07cc27c41eb905e0d3a0f1cb95172e078c0f5839095670e0c081c095062901f60d0807d0345040608081031301177e4bb848b0bbd05be0b781a09563097c1054a7d87920e822c3c0c101861342115c22b0b0e134253dc84712891ca64b889190e5127e64b788cb0f3a1e424e6c97113f21f2243dc87b14f629f465e8ccd196e273220bc4c5170625a44b38b6f147e)) (q (ReplayFast.packedGroup 6 0x193c0028b8d03c5111e589810f16210f4e04a8c2300960f4a165c2cb14a50f4e4b7831506220a841e4850b09e90916223848706be09141e9416182c22ea2636cb11022704440894c6b923225da634c387184530565f18be5042f085c60a4c6792ea226c39988348d5705843554c6586f6010a4f1c97703e6278a631c09504c22692568c21715a1316e0c6815d02d6234a480cbcf17da2cf462d8aee8e9b1d443a6821b97c62f94577821b042e1e02261cd6d12021ac42614b6986f62da2630c4051ad9317e061837b089d1266025849898bb08e411b4c5b946a193a107c20f0b313166150831498af2dbc4b38969170628fc6244c479942312a19cc37b188d0cc667d8cfd06620ce44c04c5581d6214243dc96f192e1bf443d4c5390062f7a603cc0716a531461bd80c1089d2cfe6ba8b3f1aed313e19d8034973f2e7c5da4c4d8a5e2e5a625ccb7181d11f6130847c989313843274885910a34120f2ccfb19fa0cd419c833103c9311e0488314977320a45dc4c45850a1f42621c519125531060a287cc987f0dec401844e987b200c5754ae99976232460688dd19be239c6798ae89877193c5e24c398e060c54152c2a1054930de26283cd0cd530d63278606852714dc1494c3399f633f451e80348f9f0dec060844e8b8f1f3c2e34035904200d2618ccb7181e336a36bc9150dad30be49585bc90f7328443d4ae995d217fa616c005037d1c265738daf18590a4e18f831b05261c22601cc03097d30b66b684c39afa1d3c261411382262602615c0950fe909ee14b827a985302ec04880f0938f239c57389c70bfd2ee62858bb897ab14643bc4a1992de13fc4ea83a10a162864390875495ff1c9c48a8a30950f35d45ea8d768f53337467787a915fe3412241c96709062a1c0e582430345309e04580f896931a6434b86f716911aae0fb8ba88a5b1aac2964c258e820e32611c09513491dbe3af876e98431c9443a4b1d92ee246458e4c1f8bbe25da3a4c9270e912eb65f18bad17c9002637d8008927724ec1d04c1d84ae03041164999933225aa60dc0c117bd27a64b680c113d11a96352898298331c9c386456d818215b228bc9670cb6145c2044c1786063012444cb81111225a2107c20f0b3906e60dc80f0959715840bf414f8ac2249c0a7488989d22b2a38fc71f11111c3e2b0870e982b2eb41c84a378bee1f3c51b4335947a0e4467d833519f92b2e3278a770d0504ee67d8cfd147a2b2c35041278276049a36bc7270dad2a3e0ad815f0baa2a3a609c7251725304638f87390e291996332866d07412f365f18bec977326cc28c8502974f0dec51c4a9f878a0e8213bc4f304ee0e82343c829153d1a163428687153d296e2518a5a9693176c0d34aff8be2334251bc5750b8e28da449c8930b8d2a1e24184871301013e025804e8cd719ac5a44683974e1a0c57f43db99861a0c5d383da87ff330c33583fe90f7330c335887a918f2e9c3418a868bff19ac2ff476f99861dba26ac683174e13522f3ccc3118d135e66185e682ef1a0c0bb44a599862e9c34184d7094913a634184e8955b1a0c5d38aac89931a0c5d384c888bf1a0c22f40ef8d0603ba327cba70c9d229e5d388a680172e9c0058bb9179910066618ba70d06135c20045758cd615d22e3c66b0b8d303e6618cca976f2e9c5db4bb5974e2ed2606ccc31999302e41485210b311c3e414899a8a8f14642a344a192ee120c250883a8aa71cf441a452d8e1e14b42a94c0592ee20ec4e4847898031664061834497ff0df41a24bfd89e62eaa5fdc347135a0d3a5fbc37d01820d125fac9750bc2227450e4bf383ea07cc4024beb842608125f4c08901e52f9e06180c10db100c60188b4497c3200c1a24bdf86f60d12261c66b1142130a5ecca2d03b12f5659f83c51165001e003898085c712e417146138c2612fa5e9c977122e2c725e8c08107212f2e01b81c6824f049c40949d9992e276464c466b8cd625aa5e0cbdd0e7d2efe3cc879f0a162ef62ad81d597562eca0e9c1d303aa03aa5d9c59d13e216825d8c0c306fa0d125d7c9770dba20442e049fb857227ea5d6c21b12d51a3e34787ff0b32083c2b24bab8d2a159434c4ba98256241a5d3cbab03ea2eb25d2c445124928be5e78bdb145d2e8e4bb848b08f12e764bb84b113c725dc4f1847696ab043c0794a7d905229f231bcd691a0a2d5217ec6310c6e0bf25cdc7f108552e665738d6c9727226c439472d82ea1cb25c8c74d0ea101ce04980729403226c50049a38e6613d218ec31d13460c7a175c2eb06260b7a5c7cbe3042e2f925c6c21b17762f945e18af8971325b412b80c10eed02b612b8171047a02b411b4b8785da0c5c16f4b85826206925bfc5db10d92df645e842c96f70e6c4994b7989621f325bbc96f08ba0b2416e4b63873e200a56cc82f069d277e4b680c113bd2b5e5b1868395ae030c56c4307978a2f5c59e42e985d20c1c16f41f583ea1a0c4b6447b896211ea4ccc09513312dd62768ca496e325c44148b7096e725c41a7882b16e3158438645df89160e6c2ef89c910752dae1ad8b69815e0d2a5b3cbfb0d922fe24f1c9e30e092d9633e867f071d2d8e58080ee94fb144c3be4761888a10b23aec75d0ec2166250ec5bd143a1e320b7c967005a05ba01ac335103629f2019c03500661df25b0c257169d040e25c810296bf) (ReplayFast.packedGroup 6 0x32ec2f3887a8dd7339c64186eb0ea62ea446c46eb99061d4c2fa8b490f5233cc4438a36835306a455d8b368d1b0e6c4ce4349869225ba15ec39b05790b16162827a817325b40fe80b90eed17d64b78c970dfa1dba280c51118a5120e1aa8373069510864468c1a883b20a4289857686db0db428043df86f62a5a1e9c9f908410db639089cc84e70dec057834a816b2a9c5ae40b394f20afc05980b51735093e168839d0855091615f89a6848724f437586d281a312c44b383a502ce10fc1cd82d1048a2234187848112c21ae452d856301a20d5406f848281a30d2c1b7824f1302072c241824307be03441098272869b097c38543498a16323218fc92912323012176c2cd085500d618f803505da25aa18fc423076a0ecc62942ed92ce11544ba845d08ae0bb418f897512de1cf4493826116d20dec611836100961f742a2431f827a1ff42b0882912de1cf449387dd0a8a012c07f8261012a0dec374896301e21a6434a80c30d190bb64ed8c9a857722344b086b8806b00d421183b50766314a143cc6d162502165e784be806b25ac4b38085050e02144b582bb08ae00d420e835b16d100d61bd8b6b12ea0b44169891d107e29544b784b1124e25a4176804b0a4e308c495899f16d202bc26e831b06c200d42f542ed92ce17d42588a5512de0b3454d892712d22da40578c7106c215644ab810b0a8a29bc3ee825f07a50aee1bd8626850f03fc143896908ae1c3c41489750962249c0a7896313b6158409e86e90d2a1a6415882bb06ee2ec41a7831f0d1a305c1818317107e120416f88ed17e50aee25882ed12dd0a1e4eb80ff1052249c39382bb0aba1f4414389630fc10aee4ba82d105a6247441f82cd12de2a6c258830f09020afc49389690e4e0dec387888f05f2053c5308c9112c6158409e86e9154e142c5dc831f0d2a1a645d988b910b215e41a682bb06920b7c1b689828fc31ba40cd44258a52256220ec9270e4e28c41b18b6882170a8439e8b32810b25ac042892716d2158459e408592d2259c07f870f027a15844ed845312de12c449384570dd2053c4b186950d320ac414382ed08a625bc28585db10521144224872708ae0b3415f8425083a0c3c1bd877f0f4e1df452f8a4d154a216455d8519010a042c4468a190126315218fc2a10fc20c7a176c2ed0a4e13fc64d42ed86f625bc143850b0dd2158441483451802030c28c868d09fe0bb418d84f5012e26c45414c9b86f6010a64ac5630f8d090651882410c65324e1688c3d1119031e68280c6992322d444b8872974b0afc5d24351815e0d422fac96d02e217d2647cb07194921760fc885c991b149c27a4c898ac21ba41584c8795d61b8a612c6e3184927564b7850b13aa149c3c84a0792ae281a642c8bd088a10fc439886b05660902372c6e518f13206589868b162131fe2ae88010fa131f626b8b3518ed010e258804298f70e3c4a385cf10d531064b584b103ee31022a9c2f5063513764ba89350aa5134e26984dc989b2aec34a4bcd84fe1cba480c90117993046289838e93cf20a42898ad48cfb279c23c414f8cfa1ba40a74c0f81de1382606cca5181332ec59a4bff86ae2fea5dbc08f08d521f66ac8d691afe1d3c2fb84d310fa13723d2c4ad08ed1d7e6258c0f0f4a1d7c5778b9090fb171c3a18d791af6102c6a8887c965f255c5974ba9969233ca425cba910952ed667a8d0897430dec5c6c09501f12de640187f483cf2e540f38b968ea71d4c6258c0f0dfa32643af4b3d86b61f1a480cbcf12d624045c68b3c96a731345ca46378c6e35e2569cd7515a635da332cb950cca2e5a455c377068902a600980150151138e45584e296a32d4427148b7915622da2bacb51116d134e2ba84d28bcf30342f34b49981a338259acc0d19bd127624e8bb68827104c5db468f98122d4a25ecba11769121e25e896a8907121c241468d8d1a1a3a3e0c7c112ed24ee49d896a95ff030c5ff43df87be2d2236bc6d712e12a6e4208c108f572bfc4b8471f8f561c7a54ccb7912d502b60f980ac85c70b8c4ba45df8bbe25da23dc47b12ed29ee22288bd0e4e15da530c15f15350ebe00883ae943b054453d46ab8726059c21f8a60848f1bdc12343a5874a1aaa387c70f12e10a4650e897484fb09f414843fb87f625d2034c3ab00d1019e035806694bb29744b441358bb604d23d4c7a915291d4659a875092e70d6c4b9410182022a6263cc6b3125615745d94aad99b61aba160c08f01e100c61608030837325ac1bd809503721fd448d41b986f625ac130809503722de2357cdaf0d5d059655687508063059401846e58de61b942e24be98946072a49bc10917d1082e101805b0415002649b800898eb2fb43094839979e0c1a357ccf51a122c2c2628b9d18e913564318694897f135425f44c783e6095c26346a597c62f9435786a4856f0adc41c4c77919233cc46e8d09161631d66b189751aa21ac44e34c7389fe04f2327c64f0b252cd65dd8aac8f832cd43e040ff81fe25b261bc10501f528de5858c36932b1d3c3a18a3681ff07cc5c4403581fa03fc01a44418882031a0d3c1a7132a069220bc4171769237e46f8bb4981f32e46074c7192e62da2637c25f0da524ee2568b33053a0dec04a8b7903ee07e440187f515451a166458c4689e713cc34282b112752ea614a839093b71c3c4ed813c971b)))) (q (q (ReplayFast.packedGroup 6 0x157405987271422160c2c2884701a22b2c54e40d181861574414880d18fe1f44410828506f6121c5678597068a0c6c29082cd05a2024438a80d1168902ce05982750b3a23cc3d888eb0f66144c13f85a50b520a142d3838f0e1a0f0c1bd81ad05fe06bc1a288030a2225d464886e507a106be1bd888d0686024407c41ad99522fec0d3c2d1100503461e18aa6805b20a4393891911ee00b463f855d0fa2208464d896a805b23dc47688f5001a24644b3896902ce284449f893d035e00b406882c915fd03464ba896f14262b2c553402d92ce059c016845d059231c421483b313ad00b64ba882912ce25bc06888bd14f6304c28c802c81a325d44b78a131052259c0b380d112ea20a4393845712be10c416682bf05a61b8c1dc816f034d034663380d1005a176c28c81ad163503464b788290e4e319c0e683b3076a00b43cf8519187e034462941cd92ce059c492843105a225ac1878125123906ee4148727117a29ec6218872835f1c9c3108455074e0b3416482bf086225bc45e886b10e60acc5dc41ad8d66166a0d3cc79152200b44368799051229f41c7416f8f3e2c62068c2cd0ef900b64ba872718f22a441d0829b10d9003648c8969001a36b401640b38aba31142ce402d91ee259c21f816707361efc4b7891112ea269c1768b7b142200b44b3843f02ce0e6c218845b089a2494068896a805b00b45658aa6801b259c4b481af12d200340598967087e24940b38911034e093c3df8919127e24f40b7897512d225bc1cf882912ce20fc39381670ac22b543ff8c0b0eca1acc43a85cf15060ee45a2416f92ce25a40b387bf12de00345088919005a25a44b3843f016624941cd800d15da059c48887bf1a223614508893f127a1b445fc816e834f030c1bd8344816700344b38aed12d2059c21f891112ea1efc4b789191a223614508893f127a0b3415f80b317f2069c0b788f7134e2b2c55341a792ce25a40b387bf12de003415f8a1112320b34016416f96022dbc4b38969147e2e0c56b8c5712ea2c3c4b786fd192e2abc2098b8b173e2f245e28bdd0e7e002c4548c83116e231460384ed194a32ec2f38bcf060e300c64586eb02de162c589875082df20a439385770efa218c296849481670afc166896702ce1efc4b786d1005b20a43938c89177e158426a877e801b25a44b38167087e093c48c8a11127e24f4016800d17f202cc1698bd912d502ce4b3823d02ce10fc1278925078205bc5ec896a801b259c21f896902ce02cc641824f001a13b467381a712ce25a451f8b6f155e2e0c5c58b9f1072315c58080ee834f24443df896f0dfa325c6888d8516de2abc209800b147e2e0c5c58b9f179222a46018b51191623140dd8ca10bce312c5a48cf311b6221c58584c50cd60f340d381ad10c609e20d6c2cd12ea20fc39381ad10ea175413888290efd069e4b38167087e093c49283c1073e069c65881c9039a334419a89fe84f3158434a42718a1614b42af8698835b1c9c430889d0d3a1a5429682790efe33f43e18884805b259c0b3843f122225d441f87bf12de1eb449a873d19721a4c21882ed08ae06b426e885b12561e7c4d981b709e900364b3896902ce2dbc5578413147e2e0c5c58b9f17922eec5e18bdd0e7e301c5fc896b17b20034007802d168903f607e8c2682cb2f3c0b241af82ce10fc127893316c60dec22741ad92de1eb449a873d12ce32fc21f8167034e06bc0d688010abe25ac34c827118d21fe265fc5db12f5069e0d389668f2f115c3cb838701eb06bc07a4cb9875a0e6c4064693857e2dec349880c996f0dfc1b981ca968b0e344468b448cef20a433b49118726115421845f5990617d22b3c14d0385078e2b384de83bb1ce44a24081972a2e5c0f189670fe625a40ee891080f7020403d8204996b25ac09f87cc9967121c4b580950e0532c64b0835b068d2e164b3853712122e12655c45b0fe210c2465c79d119613d25d8c2c9176132a61bd834a993f25dc48a8c9e994705f42164c9f908e148a4f6c82f17f527364f689cc993b20fc4ba4c8d89ae2322638c013002e0ed450c482782ce24140e346f18de2209a637c5590e911fee13087fa8cab292432a4c6d859231b457f899098db0b2452945ed923217b24cbc829132d315645e8432981b0a8439e81ce965b249c596462b8ba218ac15a869c97db15843a44b2d91762cb249bc9770d0224644cf436f926e0dba5f0c8290a3a15da5d4c6ef1751173645d85cd1092150a56ec97502962b7221ac17d08692ea655386d49223075c1c84827904e24425cdc6390811244649e89111021273663780f08587098416143d187a2260a0c0c18113992a864b5826115412cf653f8b9e966f36143a748ad915a35d24dec2c913791d860b3876095f3249c63d4aa192d612bc0a5820294bf25ac2578aa0948f1b9c5b286d4946f2f0c57c8c02946314c45cf8a47097928ae287873a944305cc2144a1988ba0cdc4e6842893cf0124258847d09d702542758802858306040bd838d10060b024ebc37d17c127360bd838c93631ea40a784f6934f2134509499f8a9e28ac291431186f60c4248ec8030371223e5f6868e90f72c0407747fd89da3032385cca519ce1c2a3d4c58513cd0dbe087839086ab0d541b7834a81eb06b407a47778a32166a3b7ca2116e11c8665d85e68e1725bc64186fd1916) (q (ReplayFast.packedGroup 6 0x223426441359872109c20f80df01c20a9c03e81a1026e04d22e6c7ad08ea0ed41d9896107362a741d3897508e20eb42348427083e0dec1a58a9712d60d8c03a85cd0e4e245404986b90636158c06f80e10b9e1c4403e8acd163513261da83b312c20dec1a242d9870e0b642a240f18096095c078422f8dee1ba4117449d893a2e542098aaf16de2db44e18b9682d325a44b381690c1d06264b3817303110d964b8882b06c90db64b8882906d912fe25f83d189920f42587c18116891a76264869c8c5718ac4b34a2b975225b21a4c15b069128960aa8a2a816b02d44b648cf859a0d121e0c43f0781232e49a8cb29183232c4b742c3858625a209fc13f12d1077642081dc8e17210438547fb8ff625a2212c60b08491e963d289768487090c4b64009919e00221d8c3b103ee2a92291c9770dba289429145e98bd225da3c3c2cd0f0d1bc646086f0934f1ec44d34381905e0e024d9c9b319f528c651888de8ca70afc5ff43f782a2055c4bb89350ca5007600e801901010a56010801f0101029e4ba829507ee029c1904adf84c21542567c4b7094e072a565c2a10e721cdc08189748d27172c3494ac591a21ebc4ba4ab7908e27ec58d46e18dc225b22a8c0951551078e2a881e294fb083c5fe4a69885226fc2194a4b907e245c4bc4a4796ca1d2c34a4a2783021882444c3c910111c7e444871e933f267c4bb4a13859a1e4a503c96d12a6291a2eec0c316b513be53485cf09dd17262ee85c9140d27fe4b686810169011e1be804693770b441698a2c8a8f245c277855d0a16151a3b5c35906a6072a3b4c76b0a161da413a49b399fa28f44dd491d82ce259a479c681122e1b720e7c96f0592073a475ca2d1015073e22e81ce91d3259c2e58a8a916725a40b3838d168a01140ca861a910b0b245fb488393e21dea438c1d1038100a60e1802907c121b6374859b0b3a14642ad892a90d7175c48b894890431a0448b880c901f1a042eb86e709dd201e2eb891710e11e1e150878705b920066be8d6d15ce2c2c2f88d088f8712c418a4793917a10aa3a5c929122e30123a0c0c106f625ac12b8b331936025401380a30e7f2ce41c8473b82e218344b6471f970225a44b38b6d0fe6312238cc807101e260a385c71d0e750c66150873d06311bae4ba88d1144d1b964b6868111051a761e88c028d271b9c564467f8d022b1232fc96902ce115419287450c6725a44828391028207020d1c5d70f2504fe0e4813e81cf039c07481a2827f04fc0e145ad8d021b9c3a5407180e20822054c091015116ae340838f108e173c503442f88aa10ba2aec97b13f60e822a1c96908ba01243fd450387661d0202cc06300b20c6a26ac14d040512ee00f8019011614dc18d41d78cbe075c4b4449581860d12023c38d1006011c55b43d195ae228c5c58b9f10710b8e4ba829d07520b8a1e0c8bd0a850d7614e810286a302bc1ae8ca88673059c21f824e860f259c2fe8a4a8567147445d862e85130d6c1a842798cfe137a059c82918fd003600680b31232284449f893d059a0b244b782bf0ac21ecc3d8872715961a641c7852d14f90036006870f06b62da2138c455074e10c2111c167089a06ee21c842c816700341bd862680cf2b2c54e402d95061c7a006c1bb018609c44b38969037600342c18585108e030c0b38919005a02cc414872714220b3416482bf12de05bc1e888bd00ce22341118b0f125621b41bd80910bb603e41a5802f04f22b2c54e4279901a121c2a982890635088e4b482cd059225bc033888d0186059c4ba845504461eb40d68341035e0244428806312d612e4130869109c9088e4ba896f0b061614423880d0976088c5658aa684e30dec1a242238e3e1c54150833880cf160c2c2884707862a9c54e8a9b0e2a203424389750542019c1d58ade83772dbc4b48b8312ce28fc0b38919001a2b5c62b802d016636b4557841317162e7c5e48bc517ba1cfc41487271aa234446c28a11127e24f400588a904e209e44b78c970dfa088c16682bf05a60b44641816f116e2a2446282b3107e2c3c50981bb149e25ac5e78487060e1a3c1e0848708aa10c41f48b328783358c0e68c0317f228b41e0806713310f0644683b915961252159c96f12ce25a415f872710520b340b7816712ea11541e083d1117a10c41d5888d0772322428583a114fa1c64565838e844709c40168919142225a44b384d5127a24fc5088919001a00b44b4896702ce02cc138827912de1c9c6c288e9044620a439381670a32166c53d85ab0b5a10b422a897519221702111c2b3151225bc37e8c971b5a2dbc557841312ce25a451f8b8317162e7c5e48ad718ae2f145ee873f0e4e35440b38d11001622a422a89751ac62c3c0dd892b179e21cc43683070bb61a3c27188c50a0614843b981a1039a300c5fc822306f60d12281c82915a90ace21688bd10d621cc15983a1062e04f226ac80d149e0eb419a44958f520e3a1e8c86b10e60acc28143c192ea11543938829059a0afc0b78167075a10c445e8c890a050cd630f89748513313c319427990521c9c4b3896902ce11741648761085210b41d688bd101a21cc144897d04f10a264b4845d18f222cc4ba84bb12d6052c14f83f684f314643ba4271942209c42898acb153909c64148ad4839b325c583870a81a30ea430f40b390521c9c49f893d02b2) (ReplayFast.packedGroup 6 0x12c436e41918dde2d942eb85550d29051e0a381c30322204a483c145120e06440e1473589f225da38cc97113621c3a175c9750e6a2e1c1758418867b1ba4557431386261bda003ccfb19fa0cf4003871888c725bc14c84628c27184c4b34b1992ea20fc6334b0588a62c1231ac2c90c6914ae0b5815d12f222f42954b05859210a2501c9670a3a188a439c977095e11da34dc6810d35191e02584570c8e0f82437c873140621ba317c5d70c5d2bae5dd808495a332ec63e4abb971e1e045774aaf8ab62eca54fc45708612a2e4b38953150b22ec2eb8a8a94d700fc5aa485792d62bcc42b467195fa19c46168080946315542cc42c5891612c4240428185020b12474c37703d518964b3860311d1184e28e8624897f04dc5dd860715ae28c441c8613097e2eb457780050101153622b8a68856b259c373854c85571b9c637429b85360aaa157c2af056a1a7a52dc38f15061092297cb97172a2f8c5f28bad0d5a14ba4f7ca6913de10a2098c1310721286e47b88fd110a0b241be896d092a0d1405d80bf0dc6286c22e86630851286e4b4888506fa0b2424a88fd11ee2d72504ca150ef10aae155869a93a7175c46349c392d6051454c43fd82860ff24b0c42f12e91d7e6508c4b0ebe32ba43dcbbb0b2621ec62b4591975a1642453c3930861227e504862290af12e45514507895a141a2f2c4ad0bc9214e6b183f31ac91e9e06084688f431fc4499475b8eb625b41bd87cf01820d1416689968eb71a0458646c792ee20fc5e946c192ce14742a6459195de25ac0018b8f07210ffe5e188a707fe2f8c5f28aef15a225aa01ec03d12dd14e6167842880c3018410244c78ce22a7c040446b83e625aa1fcc1f50d02106a11cc809000626ca08cc9190ac21a6208bc8bd08ae10c2041c5850106045c36386d10b0611ac4bb4115908e2f4a041cbb112de04544ba83a712d607cc2578477022e030c3668171098e099412b823914d6121404183c310f2053427e888d068e0d4c08c43d7917a14aa106c8531435045608a823d018605c44e982d105a623ac4b54115841a0b4416980d7022e04541eb8969176225bc278808287af25dc1eb850512d50836061837b068904565d8859101ae030c0b883730f420dec16682d306960d4c08a41178b22035c061817107f21e841b982cd05a60b241bd8a9706960d4c08ac6cd0d8225d41bd896912de23440618ac712d625fc12b8a2d01e21d6c02782370c9214e40288239041a2a9c08b80610e7204542d48a6e8f430b441b943f986e6030c16982d107f22d844b543f992d6095c516814307f11df627b8c728e6f25dc3d88c9e8d6b25dc3d68c9e8b2325ac06182570aa1020e2c1858515062a9c2b480828b1f0244554446b908e245c29140838e6e287203bc077010611aa055c2d30155159e4e18bde84e322f413844ab9176068a247c9c312ed087e1e1821f02fd0e161c287e6879f28543be40d781ae25aa1b9c0c306f60d1206bc0d70186258211fc43f1221035e06b898512e9087e2b18c9281af030c4b5821f03e605c460d86b50d8e0b3415f82c912de163c446808f01ae095411b8239047e0dcc21f839b14b6227a1b9c21f018625ac0f985830b0a251c0b88c1b0d6a1b1c16682bf059225bc2c7888d011e035c235856304aa08dc11f86cd0b22108c2478c1b0b22107c211821f074e1ad40b8896b018607cc0b186c7059a0afc164896f0b1e2234047846b0ac6066c2c18585128e035c12a8237047e077438e8373105e1e821b9c16f03b60dcc0f9817104aa08dc11c823f1252249c48b8a030e0a25c424384ab09461e5c39c871d1302072c1e788570c2e0b7c2b3437385621a541b985210f4e01dc02f89711362326a3d3cabb120a001435487a70411123e553814f160a173c278817f12e2053424787050f4e070a44fc431089a116c4c047a789562fa21b9c61d0cd1035e1b9834b01ae1d6a3cbc37306a60d2a1e7c86f0dee227c1e745918d6a087c0b8896b018607cc60d86c7059a0afc164896f0b1e2234047846b0ac6066c2c18585128e09543a582b10d2a176c2eb85cf154e164441787a08b2325bc39c871d02de164435684b1041116464b7850b12f20e843d388bd000a0694218890500ba1e5a2c7c5830b0a0f0c1da8125074a2a9c2ed871d128e1d2c4bd8a610d2a142c2c785910ef929f616488aa93870e9c16882d307ae1e923d0c0c306f60d2a1e7c7a1079d028605083ce8e7f121c46584bb0e7d087e4e18977107e1b1c06186d1043e088448b86dd0a46121c65a896b06f602543ad805909c9270e061817104b608dc061896b12c307bc0f8888d06f60d1246dcb1306de2c42400c96f07060a7c23147a3859227ca2ffccdb19ea236c46e88e7100217fa3afcc4b0ebe1e8c6564951879a17c468249218c0a254233ec9770cfa1c12463c96712a61892408c829124222e43798810910711541d3843090570eac214477f94fa1ffa3b0c2bf0ec11c7e2aa8bb28e2325a422a8a848def220c3bf460f85421cf418e45cd81860dec1a5437986f20092264c977153a2c721dbcad70e3d04de463868312cd04d628e86ef0b4502a61da83b312c22f7c1da888d026a0ecc4b0891508ea2da457580a9192904d61da83b312c20e6c1d3897508ea11c43d68a55026e0edc3718aeb00822cb40d6837b026a314a09bc3b50b9a))) (q (q (ReplayFast.packedGroup 6 0x5fe00f896900e225bc4b580950962030c2c18585066e2f7c287831919360b34278889e803f01c44b7896b012a12c400f80c317be0dec08582cd057e0c3c1a587cd12b6270c4178c930ac605fc3408301090227f43f0891707d61a544fd86ad10b22ea20bfc96b01862f7c18789c31926158c038896f12e21a044d389fd154e05fa1cbc8bd124901c60618a7c803f030c00f896f05922f7a02fc04908f9007e4b589351936121c1cb805f003e24d44b5809513fa23b4478848701862f7c18789a70e8232d455389690c1201c4369439792e20cde06185cd17be0bcc17882d3061e321c240407184be01c4561405f92d624d464d837b0b0623b447880c3119e017c29b855115be097c12b896915f6255c19b405f818624d41bd896b012a121c3818c9b13fa161447788e112e2269c4148aa707862f7c1878c930ac6017c1c8800309e50cde47781dc862b176c2ae4305924e306217ec1570ad22892172cce715290b2e4398976858f10fc0b3843080f3158c03c8b4c84db09b417242ab922e20fc52583a1142a298213ac51d04e90a466ba8d771162103c5ca8b97003a131c54389670cda28fc4b442419342090213dc4f7016509be22a88a6839f25bc0e7804908fa0a5c40142698c1a10c20ebc08b00b203e20dec9690396059c0e04017802e003c00989770dc62c720cfcb65055505061d38480813b0b340a0819f12d202741668a52813b054c0aa809d06fa125204ec09d0f6e07d44428bfb12da20bc0de826913fe1ba447688f511ca1a5434c859d0b32083c2b2851d12ce1e8c17541bd83ea26aa0d1c7a312e9067e23a898d12da0b344928141077231c429c89bf12ce11744f7809d0b061bbc2b8825f0f6e07d42aa89ab012e2fec4d2882f0a3a166204ec3b908e611d41bb834f105e068c442896d06ee0d3c4178a53092a07d40de819f037a22144b68377069e20bc529849502aa0ee40a9847308ea07d404e89ff0aaa1ba44d588f511ca30042ce82b1041e025c28e826f07420c544b3829f0e5a25d4346852a833f25c42ab819e834725a463883370346309450d8728837b22141bb849503ea23dc5ae409d813a09ea0cfc6e912321dfa0a0c88512da11cc23a81f5059a067c4b48c71124a117445e842913de29a44b38c6d12e2068c50d8bfb06fa26f44eb804917fe20bc24a87870cc61bbc28e88ed11ea15c42dc84090b32166c13a825f04960e8418280050b760a4404b8a6b01e604241c881d7037a05340a0881c85231e1c3fc8789058d068e19b8c7106ee29f41a7805714320274612419f94360b340cf80c31155067e1668bfb06fa20bc1a280bf182623d44b5891b033e0ebc3d183dd0e561ca44b388bd072e068a0cfc9bd12da11d4166837d068a02fc60988ed11ea25ac37481f5123600044ab84d117f620bc4ba82fd12ea26f4166837d068a02fc60988f512d622fc4b6893f127a2fec4178457052226f4166837d068a02fc60988ed11ea25ac4ba896d1236000449f893d00ae2fec41785e3071e067c2cf81f708e625d44b686b305be0a84599837d0596314c281809506421c641778bfa85230a445aa42fd94d231544b384650a2e14ec1c7819f04ea102417e83a0982707d45ae498b8162262a0b7c82902dd08be2b18055045e05fa5f8c56302fd2cae49a8820928b22ec4e8489f871e15a44a24629913e18a233ec9170cf91d56391875510360cac4b8494d92de142c28f88d10a4e2532319c9151921005600a801318790086024857e8037059c010801f00361154319499d8fe22672533c2d11655167e533859e929f173c4a748c792ce054409788bb0a2a231a5f4c487126a11da5eec37b01ed2c8e0c686a88e2f1bd438b4061964602240304873874e21ca197c3b313ad07b60f6832e8377112c0dd404d92d612bc0264335875a20fc19a446386f60d1216ec96f06fa118a163c96f052e0b1c16e4b7f92d22e043f98838834301f40d08acd16fd2b960b38ae497b7246c20d424d849a31725eac44908a226025a1c929122e11e21dbc3b70c0d26ce2438b2491bf25ac046805b0411230e35982de8cdf25d42e2866e917f1f0c48d4889911226ca33fc83f0cfd1a0e45f88c313b232922e4cb430b922bb40578bde8b93259c58080ef11be2dbc2e4868316262c4457e84470b5e25ac55d8a3697a7012422e82dc8a73117429c47c38706025414b87c289c32b5c27040fb81ba03ea5a1c2d105a62d0a4d2c04906fa26925d4c50b17aa2942560c96902962b02574c4ed118a329426b8ae891371c8c44d886e946f25ac5e781f317762fe451b49019202300a504c16f0f3e14645044b558d6621b25a2c88d0c4d2d0e48d896a90732e2c5cf446b980e11ac5fc45c99072300c4b581f317f104ce099815302ae1a242e4478f92de1cf4466878e96730dec5a1410184a2040258ec977123613e22b6c56d12d9126e5ed8bf088ff25dc256847e892f25bc64b86fd188d019624d849680b7016c032831a95a304bc3748b650aaa175434a46558bfa1952469c5d511a5131e33c84c6955f320c2768aae827304e40e245a38ac2168a0a3c14712d11f8634087e08de71bcc49e84b491d30b244744aaf9aa225bc64b86fd194a23145684aa392d612c44cc43e7875a115c1f3883487d70eb40a683eb103926c65798aa28bcb17944bb46dd913a17842db41c3890e) (ReplayFast.packedGroup 6 0x7744b7800102aa055c541873b193612c41bd8c4110060ba41a5830f00820bc4240447188e23104401447192e221541668bde87e71acc19e42db8a6e0c320eec2db12de25a44b68681003e077447b8b5c85d3000462942db8e3a0b6c4b584af03e60ba417e82cd18350ba659983f315450b6e4b7896911a21ce44b582e903e60b6c38a847114e91c564b78739109a1c541668c1a85b70b6c4b781dc85d325a4445896d003e25bc39c884d11a21a043748b5d11ca23b447b82df13f6227c38a82e906922ef41d0489f82aa055c541488b92de0dec4d38b6b12e122161878c5290e725b4340896490ab00e454d4471829a2a8a020c3a712ea0ed44b7800108e211d4649880306f62234020834b0636269c1798970909f181c61a8afd16a519f6494867c84bb12dc12e473b8e3a222a0c1c1730306259c39d8968904f20a436b48219aea22bc6bb480192de0b2440045e78e421f242f3481d897a2dfc5b747df853e12e41c18b588f132e043c4478798121e1c3e4c9d91941009e04a802680fb148403e44cd859203041bb8344882b085420a84cc8ddb25dc25889e28c5707cc3624613987629dc344455f92ce22ec3094531911a1882261c487166512f62988b9f097a2714270422d92da030412d822c88672eec219446d986a31d2219c729179e30d21b5c6ed18990cce49489170e09043644e892b09fe157c086432d803e2d6a170c62b12f60e844958c2085bb1c8c50042d58a86073a11cc3cd04723412167cb9f14fe03ba14cc405098507ee61a8a7f0c0d07962aa85830b31074e1308ab8831722ec507418992de0b3c4004181920a0cb419981ca821b25c449387c8819b25a40e981c0809b07dc026408792ce22ec0f24011875a20fc0fd846d12d625dc4b782c908661e8c58288850022005c4b54011810e00446294087830225bc16489d703120a64043818b17f626f460282e105aa0dac08682fb019a0d920c0c96f06fa0b2416e81808f4b1f7c52447198d2628ba236c1fb075a11b44b6871914d227bc2198967117a207441f83ad03f61c64534896708da25b43d281f50dce2fb240ec9710ca62fec41786ef0a3a184c42a85768303060405d83448e3320fc4bb83ad05a20b4c4b5891b083511b641f846c8acf1bd4360446d8182159c4bb442189c230d20f2c51503c90fb6024846c83f720fc1d687a507de0fb40fd896d12d6108441f8977061e07dc0fc83ad012a20ec1bd8321168a2fec1788718884325ac1f783ed166507f64b5825117d507ee41f897703fa07ec21047f9812e25ac12b81f304050a0e22a882680bb0c2c141805d072100b6016838e8d0f1a1c4b847cd90c6219c2bb40ef81de2e7c25e89c5181d1e260d68b8b097a2dfc5b78c0e8edf25c439389270ede1c3a0dcc5930d2622a451781b88e7f24d439f4177835a05da3c3ccbd16691e0665e8b488bcf32f42f3477f99762d22341cb07194d13b627686828e6f13b4653468f97de1a3a394cbef1805127624e8bc68dbb12745e4400b893a002a209c413178d1a4e2098bc88b27104c0054137826e164a303c1370c0d1a2609b8bc48a632b5c298467995ae228a077c0ef0a6119b645e8457086508be483896880a7014c11743d187a22baa299c0c10a65198e5ed897687fb12c40854191825e064203dc96b12ea01ec1fe408587a2021220ec41d12d9131e42784c682ff10f40bf462d8d121a4a182c30512e118a65728968804300844b4460d82aa2b4227cc4f912ed18264798976870b1b744ba425d84ba0e122ddc92315c5166e0aa8736891b12344ba456b904225da1a4c15906910bf60a882fc8037006c4b44133909204ca16cc45705b107763ab81dc884b1d64212452b82b62c8a284c5fd149218ba09ac561026910762c28a0483cb259c37389d283c30dec63141df875a143c4b041b9980e2d420d6c0ef114503d65d6801d0cf22aea079c62912cd039e636891c817307940ef81e1066102b60e184b9193900e60568969143625bc2b5852b0f661ec401c80e712da02e406085091119039e0a78a5a807302b44b4856b0f5a0dec29588ef11f623f447b87b30f621e9c24a846912da02ec05f89570dc6304c01c8a6912d6115c2588b33012a2b0c15089b1130d02b605684b112d502b6056852b143625bc07380ad03ee25aa073c1ad01ce11d4289882902ce29ec215843105a20d0c0dc40e7953a14ac2b580f3029d02b62b5852b01e6286c4b780ad083a0f0c54e88290a2629ec1da816706f610c43d480af04e6037407a80e6883b06b42b587ad083a0dec1a1888d03ae024465a84e4883b314c1d9852b0ad603cc0b38a1b12de10ac20e814f153903ce4b680b913d207ec210405981160164079456b8ad6097c47e88f715f615ac4b687b10f66255c4b4826112d515ae12b896a8a831584564441d888a22f4393841c815b264c54e896b0a5623f447b87b30f6203fc4a98a2b01fe02b43d445338186199a295c9670eb502ce3d689150e4e02ca28bc62d12cd140e22b84550a8113de0ca8532872f178c2b5839712d113ce15684dc898f178c246447d861e2932232c5e309cd103e5e9896e8813115c46882c712d10f7657e84470f0206fa1d7c82f06950cde28583cf175105fe45e843f168215da038c37b152d009622d8024803f05fc4b8807112de007c4b489a7154e13c218cc35b16d1)) (q (ReplayFast.packedGroup 6 0x2fc05788030fe232ac1638925089a0d0c4b580eb92e210fc1bd81d3028a27040c98909148a29940758bb281f7004c35e86e90abd033e28e88291322168c0578c3680b3004c09c80fb12ce00c40e489710096097c067864506f630a40b3899312ea1afc4b58c4100b2074c4468c53039e063c0db89f1123a0ecc3c9874b14a2229c4bc42c386f625bc5bb82c90c960a5c4eb427d86f6012c1fb41c9802603ec4b38829124e0722067c0cf16d107262b081670d7e012c12f837b0c8a1ba44b5887b03a61fdc3ff836f000a23ea09cc0fb12ce0c5419c8c411005043e0e4813881f700c432280130d7a1afc025825f0dd214744cb855f12e201661bd8b6b02ce30a44b58c4103a61fdc4468c5303d60ecc13e836f0b3d004e0188c830c8a2e0c0058b01035a2e2c16786dd11520dec6c28d1104be012c07d896716de28fc0b38c0f18762f0445b801312ee36b402c80130096191407d810f12ce059c12f86e9087e09bc4ba830b01821b540d583ff12d625c44b3837b185202fc3f882c7089a059c21f8cab015e1ba40e987f7085e22341a1812b005d01666a88917058603040578bf915da301c276828b12ea358c358883f0c12232c291848700b225ac48287f711b623cc1e881cc8587012c1bd83f68517059c161896a80bb06ac4bb89170dd21584414896109320e24308816905161a52017c02f0a6e017453284910926044c5d9442f92ce0dec61480bf0fe210fc49243ff92ee1ba449b8a9d05161502185c37b04be012c51c896a8027012c12f837b1852004c620888c802719145c1800b160206b45c582cf0dba22a40188c8301f6259c51f8b6f181e30ec5e088b707fe03045fc8c0709da012c12f837b1852059c087899312ea0c2c37486d5017e1b8c0ab8cd309ae06ac05786b11aa2358c6c28d1103d61e4c4c5877712de325c24c86fd16ea0e24604861102d20a3c0098975122e2a3c27740139b5e17fc6258ca10026322a0abc1ab10522584393892709320e24308816902a6055c1e18c7b111a1e4a1ffc04b04be0dec51c896a87ef097c51c896a8617259c0b3804b04be0dec61486450dd2263444683c3062a030405783430daa06ac0b486110712126400181ff0a3220f42d089710ac62994185890902710c56025837b1245043e12f837b018628e44b540fb8062320c3228b83160206b45c582cf0dba012c12f837b185236146888315059222344b78c9714ba05ec37e89751ac603ec6a88b2d11761ac44b88cd30be2043c1bd83150096097c6148c411119043e4bb8dad0c1220fc4358415090e19d446580c100b2339c5fc8bbb07fd03ee0258315021e03ec025831504be0dec6148c41111903ee20a8031190619145c1800b160206b45c582cf0dba22a40608bf90aea10741a1837b0096097c614888d14ba25d4217897116d617c46d68977059225bc37e83c31b0a34444b58bcf0e32074c0a28c0713822eec01b8bc317ae0fdc0ff821b01f615a436343f7818210744b885f11b5a25dc4ba896f0dfa147437485a10e3e158c299850f06160fdc5c780fa882b0dec12f804b147225aa088c30f0589043e12f837b018628e44b540eb92e20444087811301d6129c20a849100b910be4c880cf015e32a218ac03100960dec3748495183607ac33340318096097c15f89a112ce261c0188bff12e219144bb86e9001900c6025825f06f630a415f89a112ce00c42178975130e25dc22281670c8a1ba448b89a5107e18242918487119601644b58905007a074c3fb81c508c2042c1c8814d0b6e000c0178c5b062910be58f842e934b0dec0618a3912d5268615f89a10dd215843a449a197fe25c24cec7b3126d02c65dd8c34807b02c401e45ff92e2334c2ff455f8abe259a333c37b0a3a076c333855512d6318c2cc4903857e0d5c481455f8bae157a4c9ca5d0a6126361cd8a5692c307fc4b0498786f600c461486e3174925860db85a29247097c51c896a923b16a419e490b8bae0aca172cdaf12d628bc2ef8c07155d03ee6738cd3190613b426b88c91ac625d464b8b75181233cc6848b0b098a0a641e682e5189632846458b5701822fe2015c5210055033e06780fa8eef07fc3bb49078baa2c6a47ec1b70b4118264bb883f0c11234e4ba855b0aaa24ac4a388d3163523ee0ff8baa8c03210c30048f382ce15fa478c15b02be23be0c682aa91c3030c1bd89cc91bf36bc00f8dac8fa32c040778bbb17862f5c25f8c750113111c10d40638112326c0318bdc8e271d5c39d45578e26155c3f187d0919f041c1a748af89e202d2309cb8112d21e24274861291571c1c01c890a914f18344a348a3874e30ba196c32d12d908e611c8d56913f2f5c219487b86f6308a20bc5eb12d5004e5fc896912ce28fc20b8c3b10f610ca007c013001e05b44ce45ed8bda25c208ac11512ed07b65ca8b9703ce07b4040488b95fa020238fc6e90e3d215622e8a68909b25bc164803c8c970b2463845a38dd2168a245c48b180911fe494891708fd141e325850712d51d062d4855b0b2d141e02089750a0e0e9c23e81f70002314a38ac04112ea0e9c000896b0c96141c23e87148d572234355471583f2289a183c9670dce0c1a325c15102aa055c494848b0c961a1a328c8bd122111c64b581f30e82095c1bd88de85d3003c48d812483bb09d4328404183ba25bc000847112d6) (ReplayFast.packedGroup 6 0x1a044b889391b0a0b0c37e8dad1ac625d4025828f18c6074c13080c10b0e2bb448e8bf9035618fc6888b8317160b3c34988a9021e28fc3fb802f1aa20ffc3588917107e142c0758b6f181e30ec5e08c0709c62314095815d000614643bb8115037e14dc41781eb0d3a0c3416682bf05a2073439581ff0ef5043e025837b18c6074c48e811312ee25d4374896702d20b0c374811312ee1a04025837b051e259c631851d03a6247405f80bb12e21e843f880fb122e22ec2eb8717021e0dba0b4c917107e22ec2eb810f12f104ae0d5849912560e2458d86110b9e05a2075c91703561ba430186150c322bdc0ec8a6c805f09843fb837b051e02fc05d81d318c610fc19c87f1124a10c465588030686113409580eb005d0dbe2da894485130dec3748013022625dc3408971127225d402582c908ba23a41b7828916fa1ddc525896b123a074a1bac37705ab0b241a242c3822625dc34080130dd225ac4b7805f0b0e18fc16a41138096044c061842f12d5044e089896a83b3155408a41138dd2076425882c312e225d4009804b085e098418c837b017602fc0e980250dc624744b1874b0b0e06ac3298375107e251c453801710761c7c20a888d090a1224111811286eb25c437489750586076420d804b085e02ec05f86e312c61d2c1fb801317ce0ff4230830f0f260dd45fd4461809610bc05d80bf0dc612c423b88ed131111163278432857b155454541d989620b0c4b8897500261ba4025839b0d8a18ac0fa81f703f2134436c89390be60af429c88e50082011c18789670f26254c2aa89af12ce1ba421780fb03b110be1bd828e8837060c0b3855e8587012c161441592ea1ba44b3851d1176175c08783a1128a226c1d680fa865f0a04325832e87ff056c47743f788ae234415187fb11190f9e5c582ce87470e94446898c8717216442f86f686eb20bc1ad8777113607542ad8978856f25d4163840912ea143c279850285530aa415b436f976224e43df43698d0225da147c2611471063e5e7818e832712f45e7896b03260a3a18ac7190372301c574430b8e92172217ecc3b016101ae4bb83a70835004e009868112ee25ac0fa825f009613e41d9806a851f2f5c07a428d829e32243be428b8ab60cf413f819a85030b2442a42678592099a0ffc1ff0dd202bc40187770e3e0f0c3b682fd071d09f6374893d122612d2136c8250f361de2100c82f06b607720ecc51d135a02bc56c81dc81f7259c28e86e9059a24945fd88bd105e0d6c31280fa839325c43d685ec838b1c9c57c41b7906a0ab440a40b1979e2f5c058868e836b303c5e7896b17761f4425f888b186903d65ab80f5086501666458058832730ec3388688831f30ec44f41399876193a08ac1ff11f9043e10081b70c45033e1bd809512fe238436a407387460a02035c37b12d631044018a3880bb2a7409e40598d061e1a023c39b0222263201eca7303b201cc0f7888c806325dc54e893680273444322825f0dd2012c1bd8c290062004c1668059147e059c087811508d202fc057803d0d7a07ac0c98777008e004c0da86450dd20b3402c810f0096045423480af06f600f40f587770932133c38083891286097c61480bf03260da40b382c30dc61e2c3c28a1300ba25d447a88ed127a292c1f9883480bb25041c586fe808f25dc6d6818f16de00344b88cd3008e03045fc80af06f60c2c0e4404792de2ddc426862910aa0a5c0358046807b004c16681b500b2043c0258645022a11a405780c102ce0dec12f86e90daa00f402586450026016408781150dd20b3423480c10daa02fc0b3825f06f630a4067805d13261b8c0ab8974807b25c401e81b5059a012c12f837b1852191437482c3132607ac3c587850eae25d43bb85bb09320e24308813902d20a3c14688150b7a0dd45aa403d92ee0a2c48b8975133e18243f78487119612ec4b5803d120a074c3fb878b038a0dbc1c8814d1766000c46941398a3a28c45034115859a030c5ef410f80b2004c166837b087e0ce4492839f10060d1202cc013036a012c02c40fb94622a0a02cc9670a3a0b341bd825f0dd207ac2af86bd0d76180c067897116d630042aa826d15060b0c08a40138062012c12f837b1852344432286e900261afc35e86c317f201644bb8dad01f628fc0b3827d01f6059c02c89770c8a004c35f804b04be0dec61486e9087e0ce409c800d12e22dac18a80bf10061fc4655812b021e0b1c492844d068600bc0e9896a862b0dec025825f147225aa13ec18f16de00344b88cd316d609f405f8193062a25d43588d63190619145c1800b160206b45c582cf0dba22a42ba8c0f18762f0460384ed15da35441bd8d850dd207241e1830b02b605740ff85250eee06fc38f8ad90d3a0e3c164873b03990c564b78b77059218a442a829700d6275a185cc830c8a2e0c0058b01035a2e2c16786dd115215d46078c3b1782301c2f8896b12ea20fc6c2864504be012c0e981450a8624743238aaf1256137467341c992ea012c12f837b18521ba4446880303d61ddc4b5837b03a6247452582ab12562df43c987990e6610641f3809f0fca130a0c9ca5d163e223430f418f922e0dec322825f0dd2012c06785d7117625c4159820103a22dac30d897514962f3419e402f805e25c209cc01301f6059c025825f0c8a0dec6148339087e1afc37480cf082a))))) (q (q (q (ReplayFast.packedGroup 6 0xdec28e8c83000634445768bf9083a033c10486fd007625c40238dad0362030c2c183af06e62e340d9850f059a1d045c1856f0dca14ec56286fb0c861be45538739069213d419785bc807714744148ad5003e00ea197c6690f3612a44fd41b392d62b7c4b885f119a625d41048c97147e2c045e78d630cf2339c5c5828f0e3206e460388c516ea135c60488c919e6342458584c505320f3454a8c4b1942322c0c784e90432086c5ab8bd717762f0a0d8c05b12ea008c4b58681083a00ec4b885f119a636b41048c970dd210fc06786fd1b0a28fc5808bcf1906358c6888aed0cf22fe4673880517062e2c14787190372301c4628b7509ae30244648cf31a122c2c2628299079a2a546258ca11916063c27484470432086c5ab8bd717762f0a01dc5610c5a00c2011cbf915da19e45b784bd0372320c38c8c0709da1a4c4b38167147e2f3c4b5805b1a22339c58081cf0dfa099c64b8b750e42008c6c281b1127a24fc4b381cf04c20dec21f8167000625d434086e90ac2246441487a9134e0034562803b0352148460586770b2e030c35f86cb154e143c5c685e30b8616a42d885b30b5e19841d041b192e2334c2f88047181223246d68cf30192342422f8bbb1616111c10c8bc3098a19ac10d8bd7079a2d5c0d8402392d6259c0e786fd17f22bb433c8b6f097a06e46418719180e13b402d8267192e2dd43908b0102ce28fc3408d110dd2339c011897119a617c460488c919e6342458584c51b0a011c6d6866b079a2a546258ca11916063c270845f17062c4c5ad85890b1a162c3e68b3083631a1454a403b86f610fc0b381b3036217e42188c2905a61fc2011c05b12ea25ac4b38267012a0dec21f81670d02158448c87a9049e0cbc061801f0b0610bc28787070386232c61c81d7054e241401d802303510cbe02d896b12ce073c4ba82670f521ba42b084911b0a20a448c86fd17f219e45b784bd0372320c38c8c0709da325c5ba8721087e059c51f86811a22339c40287ff041e302c5c18c3303521384464818f1916328462583bb161613141978919012a0dec0b386811212011c18d899d0a1e070a197ccd119b633bc68283cd0cd636b401c8bfc84cf059c3df41cf887e25bc0e7839f04cd082621f826106f6059c22e804900be30a405f87f10861033e4b781cf08ba01241cf854304d2033a0e5c80f13a103ee22e82c91652275c0bd85f881cb0d145b18924819325c42f88cd31a2230ec5e08c0716ea30246798d091616131433583cd152a312c6508c8b17761112039c9710be2334c6888c3b1782301c27684d7119223744738b75181233cc6848b0b15ce35b46be874f0bee134c2e387431af235a46ab83cd152a312c6508c8b17761112032c2c9065d018e1bd851d07361ba40f580730b3225bc38a855501f624841c7405b92ee0dec02d85e512d631041ae888480b70dec4bb805b03ea258c54c89c312d60ecc1cd89b509c6025425880431006082461c87050696039415382f1020e019202dc37b12ee1ba402d844f18be194c15f80bf017625c45fd86e30ac220bc107859d12d6010c18f8bab10362dcc392405b86f625dc4b5809504c212c4031897712d63104271896f0dfa325c02d8c831ac625d46d78d110cf21ba45fc8ce7132225c466985f1183e35443588d85062a0a3c5c58b830bfa18f431c890a80e701cc32589d680b7320c6b1897506f625dc6d78d110cf2164c3748bf916de12f434988a90aea25ac6208719012a12c406484e3180e1c0c6a884ed0d6236140e685c9196a016c27c8391076600fc401842e80c7030c24a806309ca0c3c65a40c986f625dc5ce80c9061e1252064c97709620dec1308025012a259c0b3839b094210fc60f8b9d107625c41878929119e15846058bfb189a03240e544e385921f0c4eb44cf8e4a1c3223bc47712dd132e5ab84e90987111c1c1c21904350a4e13f895c80df00e44ed403788ba01241c1826100de15fc0e9803705250f2e62089e68777339c261408d87960eec41d405b811a016c4ad44c3910e12d467944bf99ce23644648cf30be2334402c44b58efe1f243c04219962616bc588412b905204ac107421581ca085410c884a89332f3c64b896f19ce063c61a8c8b0ebe32843c08cf3110d124e04a837b16f112461bd809504c22b7c53580c3176512062308071105e14740ee44778a16268c1d0446186f62c82226cb8309c10c3664b896f191e0c3220ac4eb00bd0a7e25c829f15650ab64b784f5106a20541568768870f147c27a838718b10fde2d7859e878f0dec265438997ca14ac5f1436f92ee20fc595434392ea24441c983c715b90c3637e8c08859f11541c982c68587354467385f118ed0a3e59e84bc851310a45be85f9075a226a0ffc693145e11aa0f0cb0b1b5e271a0ecc6e71176175c0b441ab92a618ba0b7c4a3090105a658d89490ab9055e0a78aa6825705bc38d8aa68007012c00180c3085e25aa073c0e70f7d004e4958114800725ac0ab800312ee1a0400986e9009610bc0f08be70b0e26440954157800625d400986e9009610bc0f080bb017e2644371896712c6059c1d185870c7e055a095c63f00190456421894e8007012c00180c3085e25aa087c977107e043a089c72310e9043e2b48b2a8007000c4b540eb857e2ffa001c289192e2c040d6859306f61ba4009811312ee) (q (ReplayFast.packedGroup 6 0x45c23b40ad8dda008a045c08b021203da04dc26306f101fe3998799083101ce00588a917761272038c3b505d1008e011896b015e02541308bdd01ba09ca037cc8312de325c37e87fc80c7322c24b405b92ee0c3c5ce4047815e01c2017c3ad14c1008e02d86810dd200bc0118bed12e1008e017805b122e0dec01184550d0225ac25c814b04c202541ae8717064a2a4c10b803f05822f2c0e9403b8bae245c37488bb118e18945364037905e0d5c3ab81da805f016c01d8023100211544b387610dfa320c6c28b6f097a059c0178d5106f6344433c8bf919ce17c4194803701862ec41b985cd192e0d4c4b589850972052c1328261012a040c56f830f0aa62d3c1028b3f1b5a334c1088215062a110c6b283e9086100de1bd8023065217c4400845500b6259c3b086fd190636145b784bd005e245c6a886811a2219e43748bf919ce25ac25c814b053e098404a8103064a24ec64b865f05062a4c1508dad009600fc10b83c7167e046434c869b0792334c2aa85cf177e0c54541803709e900ee4b8870f0f52053c54e403791a23592018c9710e1e1ea40a78a9c805f008c017804712d612e41a1402f804600bc01886cb0726115416386e90abd00c602d8023006200bc061858507260dec4b584b9029609941308095171a2b7c0308a930076101c04d8971169e1734428821500fe0d4c17782f1086e0f62017c05b006200bc01186e90a3a011c32880370bfa2e6c4394037932225c4137843b006e25aa023c6e9083500de1bd84550296099404a80cd10a100c601182cf12cd00be167802380460afc0178bff12e100be02d802f12ea1a043748bed12d6018a017c023057e00bc5ff8970805f0dec011897500b61a043748561123220a43d4896b012a00ec018896702ce15843748491012a1ea448c837b057e1a0421e8b7b133a077c45581c311960c6c01780c30b9a075c16b8905035100c641f80ad102222ac18d893100de2674018859b038a04543b986b30b2d00be41485610dd22b54605820f0ee22e146278b708047016c011891712ea20fc00186811a222bb433c86e917f2339c580802f165a14742eb88bb05ba201c4b88cd3151e09f444c85f1037e05dc14787190372301c01b893f1b0a1acc02382c911d22bfc2cf404792de2abc46f859f03b2151c4128672806f2fe457686791602016c011891712ea20fc01782dd11762a3c0df8177051e06e46418693165a25c4255871d12d6098404a837b0dd2106c3588d511ac61a0467380ad115e12ec3818b83006e213404084e9192e1bf46c28072805f2c043748023083625d4358805b107e35444b58c831ac63444576867917f2339c4b38b6f147e12f434987190372301c017893f127a3614031897119a617c40238679097a06e438c8c0709da135c6c28b01122e25ac4ba845d07960b245be82891b5a2a3c0df82c308be063c02c404792de325c55786fd1b5a23b41fe807309c2117c5c188c3162500be5fc867916de12f438c8c0703721a4c4b38a3f12d602541bd86e90046106c4ba86b100b6245c6a88c831ac61a046888ce7015a011c4b589170d0202b4576867916de12f40dc8c830e32301c2768967147e02541bd8b0112ea1ac441f8d511ac61ea4393881111560c6c3198931125a01bc6408dad0992117c1e1818f082a00ba023c97119a617c425d8703120a011c4b78c970dfa36145578dad065a11340394063812a0dec48b883f0d021ba43d4800d09e22a744ed8c9b101a121c18d404784c2016c374805f0bba0082017cd850399008e0118c8312ea016c3748bf9160200bc031804701ce06c44b7404792e203ec4b78c970dfa011c365855e808f25c42f88ce719a62bb433c8b6d097a1c646038b75181233cc68481b909da135c4648d11161613146c2896b0dd2011c6d6866b079a2a546258ca11916064c2708b830d81018e5fc8aed0cf200bc5b684bd0372320c38c8c0709da25ac5808023179e358c4ba805b0d023444673841d007625c466985f109ae232407d896f192e1bf45ba8d85181233cc6848b0b098a018c06188df15be0a641e68bbb152a2f0c6258bd71942322c0c98b570706117a031c05b12ea008c4b58681083a00ec4b885f119ce03ec4b786fd19a6320c5fc8aed0cf200bc5b684bd0e32301c64b8b75181233cc68481b909da135c4648d11161613146c28b0100061ba433d8805170613840c98c8b1942312c54a83cd0cd636b41cd811100c5011e28e800312ea1ba41cd88f50222018c1cb8b26805f0dec011851d12d6320c001897500b61ba45768bf9147e059c21f8d85019e073c133824f0dfa325c0d88971008e03946d682cd005e030c1d786bf171a1d040648b830a762b145538739069213d443b8799036503264b885f119ce334c33c85931776104c4548575118a135c4648b0117160a3c06484e9162616242d6402f80b6008c1bd80cf02ce10fc374824f17f2039449e893f005e21cc2fe8639121500be4ba837b12d6073c0b386e90d0206c44b885f119ce334c37e8267192e320c57686790b262eec20988a90aea231426b88c9059a011c6d68d85147e2c0428e8b83005e2e2c14780c909d22c4c5888219123a03b41a5882f0ade245c38b88bb13a21a9c34541b38bc219520d8c51d0dd215843d489a70cee18b41c740cf8dd2016c340897512d6008c21f8d8502ce) (ReplayFast.packedGroup 6 0x2ed40cc41b994fe20e20d2c1310349049609284d2836f232460488dd13d6239c5858708836b23244f588dd03c106ce0988d7d034b069426941b185a20c3c15d41af91fe064a0c8c161032106760988b0b033a134a0d4c2e7024906963a78124833b1d1c092419991ba2c2c4738b99032705846be819189a61d3c09b4189880a23e20c0c4051add05e657388f882ef33d4685416999e623620b1c5931151002e00588a882c336b43b341379b5a224a098cdaf0ecd04be6d788a0824b36bc449411d86ae080208ac42305b20d12088c11d080504363c8838681fb2c040da40f9875a228a076c10d12e1039e373850881cb07d4185406180c225aa06cc3a708f9026e25b809a81af059c11f40d58dea242a069c82712e1021e0978086819f30744b640c982aa0642062c58501c90136026896a815702ac09b40bd898e25d2055c4bd0d1102961bd80f880c7320c031409381a603da048c01306321dba045c79f0a5a024c2ad819a80fb0534438403d807a070203bc2cd17f500f64b3851b136d00ee2638a5a8063122c4bb40238a320fda009c03b00260e4c01885d70dce0eac01183a9017a096c06783a712ee1a0448b83ad06f600f4018803b00260e9c4bb875a807b25c4075834508c20b3441788bb141205a2018c02312ce00ec00983ab075202f412d845506f6039c01880ab01fa2c7c048885117ba0dec4b3817d0c4e118420f835f01aa06040f4403186f6008c4b380d70076004c1d583a9017a096c067817d006225c4481834508c20b3420f888d105e06bc2c78091123a214429b82f307922bc419b822100f900c6374837b0046035c01d8013074e25dc1d483ab0ac200c46058b0f08c2024417a88508027008c0098975007a25c403b8b2d12ce02dc07d80ab17b225aa03bc03b073e0e740118013016e05f44b5849301b22ce2009c0a5007a25c42b085ad12ea01dc01e8023014a259c06b89710ac21ba43d488291766209c182820f153a0a140094077814a00f44b8897500ee31b40d8896e80ef0dec011825b00762784060803d12e2158437480a512321a040be896701ae20a46058bb3041e0dac0458905000a2eaa01ec0a512ea00ec1d68023007a01dc02f896f0bae245c37386810f9e1184060837b105e0d1445d8b1b0a3a0b345478897040209b45d486d1003e2ebc351872e80ef011c01e80230182119c28e896b099a25bc001803b073e0e7437380a50d0225d41d68adf1672124c230809506f628b441783450e7e324c3a082cd0ac60bcc2b785990b2e0c6c30786d10b6216bc2d981c3095223340db887680bf03041ba403d80ee008c4b3896b007a095406b80a512ea00ec1d6805f0f9e1184076809501820dec4b7835306b220bc5548bdd0fea03ec1a2891d145a0b3421183ff0e7e282428583a1152224ac399814d05be1d540de84a7063501de011896712d61ba406b803b018201da050c919191101de1cf839d13c2259c01e817d15be124c23080ed012a0dec51687f106a60d644178345002a093403b84230ac60bcc2cc831d063614842538acf130206940508130815b08643e8405f8182017a052c97712d612c423880228143029405040939256241c285408d977e147a01dc0ad018a1a0401d8b0d12e100ee01d80230182119a01dc08d008e00ea046c0ad018a1d6c4b8403b815a22ec06289170d02175c373808d004605f428e80c90076032422a80ad004605f430f8431033a024c4e5822902f1024e06480230c3e0b44049896a807700ec5018b05131e160c2aa871f049625bc16682af0d3e09fc4e840c9815a22ec06289170d02175c373808d12ea20fc434871d0222008c06080ad12ea0a044b7802301ae023459689711176031448b8a8f0dce0322088c62500762a9c2aa871f05261a7a064c37b09020b341a240c580462ad44b540ad82221ba4056896b07aa25bc171802304aa05f44ba845502120324340847f12ce023411480c5078604942ed8abd0aaa29b4212822f08610446056896b05c6008c4ba89670127052c25c825508aa05f44c7843105a628b4101823701260664497888c821322f421840c9815a25d40118967091e187a056c9670046091401180c101f60dec064896701ae25ac59c805f085e30ac0258bd9021225bc011808d02fa24741ff8461105e02b2084c2cd068903ee16884628193008c55a896a815b28240648ba8811b02b408a808d0eb625c2056c023015a25d40be823f12cd023601180ad12ea25dc2568455091e023421a40ad822a25c449381110046030407d86cf0d921adc4b580ad107e04244b385d7117608ec17040fb804625ac266896f022a25c449380ad0d0220fc45580fb004625ac08880c1021103ee4b386e70bae062c463887f09ce03ea08ac04702231ba4011811101ae1b342af4111804625ac37681150222008c266896f0dd203042ca816114b2008a0b0c9671176147449985990aee155438e8a8a822b25c438787a9029e2a72088c96b00461bb448b8681099a25bc37480c10222259c28e837b069620bc01b82bd0b31044615f82d105a628b416686ed02c2223435c856305622cc45df886310ce1bda084c1631376296206cc37b068a09cc16880d911d503ee48c89a716760e3a076c45b04b900fe01f8282819f25bc067818881cf12cc3f340e58c0a0c9a067c09107d9033655389908193))) (q (q (ReplayFast.packedGroup 6 0xab426e88330a1609f41f9408d834e25d4157896f01fe00244b480130d02245c55f87b7107e007c001808d143e01dc541882f0b9e16ec58d886d0d6620cc3c7408d855e03fc4b480130012069c4ba8003003e25bc3408917157e1ba43f5808c837b2edc1c08ae0834f0024069896b074e2934244816f12d2059c0a5845504c209940de88830c421e5c0a381a6845b03041268797088503fe11682e701fe25aa18cc96f11a2253423b838114110c0e4b78aed19b6337466985f504c62e445b78606839325c441481c885f3121424f814085e700e45dc8035021108b64f48968836f35fc4ca40d392e21584069402f92523222004c009173a25aa004c02f045a1ba4157896f0ede06dc21282e705f20024278896b05e60c0c3ab807715062d94553882f06a6155405a875d176616642dd80c102e209343b286b3057621bc1bf83ad08860bb2181c2af12de00bc0db82f906060c744b58735036e0abc4b782f911a200bc39e834910122bb433c8bbb053208b41818bcf12d634445808d850ede1bf464b8c83075a0ed41d98803063225bc468873d069225ac2788009000616fc3c88477114a0e042ad888d0b760ee4047852d14b6029438585a90fa61fa42c04319970208541088bc3116e2f5c462831902d609ec0df8aef19a60edc44784d718ea01bc03182d515590c76468873d17ea17841d68be90dd50c6e4b788d10e7a0d242788425129a0e8418c807f1082251c3ed87d316ca2a9c4d5431992de234439e8349129a24ac1d082df0fb201fa181c2cb12d50be62f28974836f25ac39a81b707660ed41668c52836f25ac39a82af0cf225a45c181b90e322f3c116802f1b0a04ac0db896b03f622742ea83ad163624a423d41fb92de000c0fd8a090f3e20bc28f8b1507020b4400b880283f7000c17c880915da19e40dc8bbb17862f5c64b896f0dfa320c3498163116e23143b7816b037e2bbc58084e9111e07ec5ba8c750e42322c03184b505aa09ec6698cdb1a221aba13dc7a9124e1c9c0a7827a85f325bc1d0853f0fba01fa0dbc2cb12d504ae2f28974805f00bc5ce896a805f08b4157896f0026085433c8693005e28bc66985e512ea36143588d631aa2058c67386fd192e320c0db802f025625c20dbcbf90aea231426b8c0716ea34440db412b88c20c641788c9b12d500be116801312d20abc4b785e512ea13c4212802f059a1d5c5b28c1b016900be116801317020abc4b7826316de13842b089690bca25d46c284f11ac60b9c33c82150d26058c37486fd192e320c095802f0dd225bc2b0801312d217944ba84f1025603041bd82f906320c0c1a542f990521584182896b0502313c64d402f97f215d44628b0106162f04603802f12d6326c17c847a805f249c39386b11aa2339c66884d71a2201bc0da896b0d4200bc27c431988f625aa116c31912ce0b9c1718173045a25a218cc0ff12d5031e2f880c6862b339c2f8844086172bb410a861318760bd65898b1115fa16a45a942e991ba336c0ec82d716150abe4b582af05ea0df415782c906161a04174430b92d60df41648345017e02ec37184f885eb2e2417342f3890a128c382416f890a05ba157c96908ba25ac164854313d21ba420d84290766275a024c96904c2012460682ae84a71464129897d079d0ba65fb849516b90b9e2b3896685c72a144b34023923a008c1d042e18472354216ec83712a10b5e2f88bb485ab17c446b42c393da2ea2069c9710072034a0f4c6570ba617f415941779ac625bc37e8c090bea20dc0bb85f103d1026e39b8786807f116c04d4019803200fa160c20f09fd0af66698cdb1a22070a15dc2cd06890abe1f583e08477018c47141b792e2334c2f881b681df03bc5e18aed17ae2d5c394838904750a7e1be82d48533104c0b1429381820df41a241a986fa200c1a241a5888e12920c9c7ad16bd06065c0896912ce2dbc27081928263355c0c08179034a04c46b284d30d6206a20ecc9751ac607620f0c06f1906325c5ba8ce712de1bf40318c8b033a0eec66d8d751aee29045858cef150204ec0f04193986a29dc0c9428f92ce29a401a400990660022142c71314b5074e64b8c8f12de0c340e98cd101d6018a141c96b097203044b5837b012a26640a680f10c9108fe6ab823f11021ac46bc428184ae03042a8426f89fe0db2136cd57030205e40b084d3151a04da133c44702c9098e39388bb17c1064e5768c35142e181c427816b037d06266ac8181047e1ac40c4819283232aac0c8425d955606446308d51047206ba0c8cd57030205e40e6819084b709343cb824f88862f54218424b98ea01bc0318cdb044109162238219111107366be86b1039908fe11f897482f305e447f86b11ac908fe6b281de847706fc303423988162c0a11bc96f0e7a234429383490b7e0b3445242218be2070a10ac6791039084636e8a2e8413325c6418b7500c60802102c44500c5080e4b681ef168d080664584bf077606620f4cb0b03c32e640d2c8d7155623746ab88ff1ad235fc0d241df91fe21f20edc0ab16ad06e60dc84bc825f2a1c4448636824b04bc09241d997321ac40d941d792ea052c257850d07ea2f420cecc8f191612fc65088dd1896239c1dd819c83a71bf43bf41cf8dfa1c820d9c8e7036507366b289751afa35fc6ba8d77148235a42088238838b158c15841c391ae) (ReplayFast.packedGroup 6 0x1094173876f02de1c4c37484af149a099424480050e7a13c4468838f0772155413c8bb3148e1f8404b86b30bb622540a6864d0ff207f412f84d1030618ec1278aa50b7e0d4c4468b14800b0abc004802311ca28444b580a3014a25bc083876f11ee23d40388a4d091200f4173816f039e0abc374800900462394508896b014602944b7810702d600f41738713059a0b440a380a5192e25bc37e8c8315da19e4051876f12d62eec14c8009055e008c472893f142223dc47a893d020e01c401e82e7011a08545c08211116e23145e78bc317ae35943748bbf149a1224132816f1a2236146a8800702ba0014391873115120ab42558579116a045c0848b6f05e62c0441886a5089203f46698181111e0a1c031830d09ae336c16a82d711ba2c2c4738b991afa26546bc8d691aae0b742fa824d17f21b0c3678282800f029464b896f0dfa320c576867901461dbc4b58bbb05320024157802311ca24fc50888f711ea24f40838071007a0b9c04682151702084445b88c5179e2f0c5eb8d650dd22efc526848904ca05bc6888d851aa206fc33283a10a32149c12989f90f22084c41488250d4a115c0738cd3111e10c45b784d700de10e411684e105aa001c5fc818f186a23740318b9119b617d416b82dd16162e640bc81b7108a2c0425241cf97f629a41a982fb17aa094404a8bdf0a222bcc401417792ea00ec39e855503b60b7a0b5c15902d62ef20a3c16d0e5a200c1dc8bb717e2296a046c4af04c2052c22a820b14be0fd400c81d6807b0024157896b0146008c472893f142223dc47a893d014a25bc08380710dd225a420d803d12d20984374841b0ede05bc526888308aa188404682650e22122416880bd196e1dac0a38803069500f64ba80030426226c01e86e902b2156c0ea403d807a2fec151882f16aa1372038c96f0e260e9c1da83b312ea200c038897512de1c4c374841b000605045ef407192d213c452d823703c601c20a0c96f059a22345df83b9176e147c2b18053070230442cc41078e262844472876f0dd2030c2c186cb003e2a9c05e8975078621e42e78797074e12bc52682f9029a1a6c59884890ac6081c5db8140814b0abc0048023127a23b447a893f01461dbc4b582c915fe0ae41b88975014a0b24374841b08ba31c421483b313ad02964b482e7053e0df45fd80bb017e2b641ac86e316aa05bc2a68a690f1a1164225898104a212c404a84d4804725ac39a80a3020e25ac0048505004625d415782a51aa20eb41da83b3100608dc0fd876f12ea08dc4b78bcf16021bf464b86e919062bb433c82cd111a0c6c6c28bbb011e05ac2ad833d123a09fc13d8413053206fc57780a50336334c688849b0c260edc5b388b717ae1a3c63a8b91118a2dd403181cf19b605da0fdc8a50b7e012c038891d06f617aa038c96f084a25d4278831b07421d5c54182eb00fe2d942aa87d50fc6137a011c96b00461cd201ec2d1059a25a4130896f0a162ea43c8851f13e2115c54f838113a2200c0388145045e176c01e402392d60abc0518505020e0a944b483b50766200c0fd854b000625d44b7873d114a151422b86e908360a240118ba083f70abc051896b0a0a041c33c8969170606e43498975059a36145178bcf03f50a964b580a30e6a1dbc1b983b5018622345db847b06021732083c96b0e6a0b241da83b313ad032e5aa82de814725ac15786e90012004c4b482e912de0bb44ba84f1014624fc47a88ed127a007c0208a5b0aaa2ecc35983fd05bd028e17682e912d612c427c80170e0a0ecc5998c9b06f6200c05182a5054e0d9c06582f105ee324c44840cb8696041c065836485db0abc174896f001225ac28288f70a0a034c1d38a4d07f2004c4b482e709621ba45998c9b06f60a8417882f7069e01dc6498a1d078605b41d88a5b0aaa2af2174c2af002625a4173896b0962002416488e915fe1e8c4ba82e9127e23d4476893d16aa176459942e992d60b2427c80170766275a15cc7a30c6a060c17142b78baa2c6c15c89fb13ee1a5a157c96b055e0b8c0c1856c855f2e244b5423f818229f20dbcd57110208fc0db42ad92960e84391831284b70b54174424d972214bc3a841db8d662eca07fca4901a9005622287f30a5e2dbc0ed4009802a0b9c00482af01fe25a40098015049a002407f8969011a0054157896f002602f2126c97500821a0448b8a8b0f6e2afa109c96f0ed2045c5098790834f254c1c78a8312b102f63898a8a811b004c34085830f6e26ac04b8aa0802b03fc157896f011a10940048015017a0054046800901fe0abc4b781a6817b25d405e89350ad219fa0dec60d156d069e21286e901a61c4c1d382f912d629342448265034e0e9c4b58a4d091212bc17c89170d021ba4061858301062a9c3cb89570b560f0c2e786d3029a1a6c12f8ab109fa05020d3cb5b018205c412d4141842622345ea8a68802b023400480ff034e03fc004808d01a625ac256814109120be41d386e904ca326c59982f106460bdc14e85cd002a1cb45ad824f018209320d3c6e912ea0cb44b584b108e1023607f86e900120abc4b789690026059c4b581a712ea000c00f873d011a23c419c83a3074a0e6c1dc8409056e151428988030379023600482af034e25d407f8969002624d44b7873d003e000c0b386e9107e02341cd843f058e102417684db0f22)) (q (ReplayFast.packedGroup 6 0x2fe45e7890117ae2c04185410f8042013c0098969000a25dc48b896b028225ac04a807d16de00840278013170213844b48c830cf212f434981630e3222dc5e7896700be1f7c5fc89751ac6301c2768bbb17862f5c4808c8b0d06179c0108ce70be223246418c8b0d06013c009896909e200144bb883f0d620ddc16489170d021ba403e89671a22008c1b98bfb017602fc0b5811b1b0a3544478820103321b7c62589eb1942016464c8cd3084a043a0a0c9710e1e15843d487b303261a1c2788974821f2a742a984870ad5014e3e68aab0a321a82010c04f000a0084029896f084a0634002897700a625bc389804f004210942b9837b0dd2043c553821f0929043e002804f0042014c4b7842501de35944bb87130ae605740298985009e1ba4002897712de1c4c01084250ae6245c03e896712d61dbc0b586fd192e320c576867916de12f434981630e3222dc4628bcf16022eec08e8b750e4206045c084e106162f5c2f88d8506f63444669806f05aa032c16982d1028e05046a888dd021e2fe45ae8901127e24f40318cdb057a0b5c41088ad05222b4c5858c81175a10040c8418d81de25d20aec9170dd220a43d68561162e3224160410f92d612e404a825713322d2c0a6838d077216aa065c76f12d609946c28d11068a061c5fd80c108920d641a98bf90a92240408740538042013c002897711d2014c4ba883f126a2ec41b786090fda24fc49e80ca8237003c48f405386f601f44b384530592061a010c07d16de25ac4b38d11009e00144bb8969170626140b38a3f12ea358c35880ad12e2334c2f8802112de1c4c39e8d850dd21a0448b800306de1f5c03f87eb1602151422b815d02360b1c1cf85f9154e324c029888c82bb2bb425e86790e32138417e806f19061a4c0b188b709da135c4bb8d5111e2070c0df8cdb07a2018a087cb9100c617d466d803f906e0632010c969007e09840b3809506f60b242a1802117f606a4484876b052e129c19040ef89e2043a044cbcf15da2dbc25e8bc317ae25ac4b38b57120203bc22f815d011105061688399111a200c1dc8bb700a60a1208ecaed097a2f0c5eb888f0d1e130c303411b8672059c16385f9073e22344018bb7038a0502056c977126a20fc48a87ad0bd102165808bcf15da13845dd8c3512d602b404240e795b22d5203ec0e712de013c377807d03d200144bb81b701ce25bc131897102360dec027807d0bfa1bbc0f488bb0a3a00144bb811d018202ec05f857104be25ac04a885712ea11940d18975107e1be437d896f0bfa20b441285c501aa197431885c10c2d068e0ee85990aaa2a0a089c79d0ded039e03e800512ee013c02f811b0bfa22ec377851d11d22ec413a85710df625ac5af8975107e245c2eb827d16aa044c073411b86f6013c377807d03d222ec28e800512ee046c0d1896f036e047406081ae823725c4414811a836f0dec45d80c3075e0aec4078ba8834723a40028977009e01f437788bb0a3a2ec413a82b5034e25d441f893505d6039a08dc04f000a25dc4b881a30cee245439387ad0eea046c4be87e50b0a211c2f441af92de10944bb87130ae617f43778571122e175c06a86310b56155434a41a786fa0b242298186823b14741a582bb0239068e4b887ad122a09ba03ec04f12d201f4009418f8f0621146c28188830f0d1453480bb017e2c7a03ec18712de25a400289770e26013c377898512ea1cf40c781670d02175c001836f0f6e1fac0d389530a8a1804159845700f9063e0028977009e05bc4b7418792d2013c45d800512d626140c3817712e9063616b82d51616131412e418792d209840b382c908ba00840cb842c82ef25dc0bb87b506dd05ee1648455035205ec415418399a625c45768aab05ba33ec67e8a3d048a17d419f808102c905de3128087021d05be2d68555017904ae514854e8167320c57688370802334c05986de823725c448a87c4820f0bac1d040cf9616238c06740fd9616033e26280a598c206ba051c37706890266580801d04cd0056576801480a32bb42658444802b005417a8444809f0294051896d12d60a04067825713be03041bd818704662e9c1a58b390236013c04c8050814b2e244b540a392da0b243d3405180a20924123408d92e22a74387406792e2019c387407199a62cb45b7403d91c62c2c136402f9aa225d46b186b10411008e1bb82c9068900261bd8344800b008c00282af001200f44b1802f11ca25ac3628c8912e100be5d1802f12e100f61cd8022805f00bc23c402380460014157800900e225ac01e874b011a277416588f5056d02364ba88f10e6901c6002896900e200142ea8009075a0e9c4ba889d16362c94258896a80e301c4478873512d501c615786e908360014004897513ba19f4138812b11ea298a01ec3a712ea0c744b783b507660b240d44023855e00140048023007a25bc157801312d200142ea8009075a0e9c4ba889d0bc22c6c4d9861680472d0c4b1802311ea0ada01ec005055e004c4b48307031a057c0ad803d05920ed41d98c52807b008c15581a2804713e44b5400792e207242b08829041d0016002839b000e034c162896a800f2e744b54005855e1ba4004896b0146008c49f88f511da24f4052896f0e26041c01e817700120abc0518023142223d4052896b11ca24fc47b88ed127a25bc0838071007a) (ReplayFast.packedGroup 6 0x14625c8049002625a4007896f11a21ba400281f5021631945df816b06920cac20c83a0801325dc024809d001e25bc002805101560b344ba800506e625ac02e843f14ce27943968057001101766a8837b01450146007896f009225dc00280ab06f60124009809d12d608545fc8b81179e08446038051013a01240098969001e25bc4bb891712ea25ac25c86e9000a07d4061805701463544533872d0f5e05ac5df810318ca0a841a4809e80a30d2c5dd8bc317ae012400982151786339c2f8800f12de1bf464b86790d26058c6418bf90aea23145ba8721119236144ba84b91aca34445c08b010652025419285530102334c028806f00c6005402e40ab802625a421286e903ea019a02ec8e300b9028e007896f0dfa325c33c804900260854349816319062fe42ba88c5170208446038b750e422f3c4bb8d85122e25d425c8d651a221ba400281f506520c940408bbb02d62f0c5698bd704122c04028409f87421c8c3aa885b0ded02764b5800503de07c4446804904520dec1a2409985ae2c2c16a84d9106e0b74098407d98c208e40d9406592d22e0c087405f87ba02aa02ecb0b098a09b417080fc80b322340688b0e809325b4002837b12d607bc0f8888d009d00ee580818117022dbc4b38aed0092086412640238e4600ea007c023001e259c4c882c90186028a011c023001e01643d486e90ac220a400281f51762083c01ac9270519008e002805d12d6008c3468175117d008e641800500ba003c02c82c915fe26442e48c8b00462fe433c8013042a1a4c4b58a2f180e1a0c0b1857509da179c0fb856110521ba4107896903ea20144f98d6312ea29f402b8377069e36146888ce71aa2249c3588c8902d6075435086df006a00e447688f5170e04f201ac1b5033a026c64c8cd100fe0bfc3de8035184a05d4144405d92d6003c4bb8059002625a43d4800503ea01744ba84f1011a2a7409e8a4f0656121c4e7402380b20014114802280b325b416487a680771c74073400f80760b2400782e712d2117417189670c9628841d981a88077003c4b8800500761a340ba896b1652246a01dc23f12da25c40078bb10dd200140fa805f100a0b241b887a31a2200ec6c28bf919a6320c57686791aa225ac0fc8bbb053215d4032816702ea2e0410a86e3042229a43a58b01179e301c22c844b02d60df45fd84ed15b20d6426b8549146e322c02c807d12ea001404e88f1107e23b4129810680cb08fc5fc8c8315da19e4002800f12e225b43d1896b17760a642ba81f71aa225d41648371176234446c286e919a607d40dd8bcf00ca0df45fd81a91702085456c83590766084453483d70e96301c22c816b09da152426b8a3719160164580807d000a02741298a4a80fb03c46028753090a2e4414383b680bf003c032896880932dbc5808aed1702060404c874c8077003c0028a7d017e22fc4b5401599ce17c44f5400f80921ba44bb8021007625a41738bbb059225c45d8809f12ea003c4bb809f12ea20fc00281f5122e01245d88021007625a4164836f126a148c49f837d15b22d543f682de801f339c1bb805f03d62d6c49f8b55002a003c03e401592e217c46698c830cf20a642098215145e22dc02f8bf9180e13b426b88c912ee25a46c28975107e1ac46b18bc305ce2e0468889171aa22c6c0cc85d713d62dbc02c84e11602005204fc03b12d2069c173404985920a4c4b6403b81fe004c374841b12ee008422e8917059200140fa8b7d08520eb4291893f0076117407f86e908360b2421483a902f500ee4ba817706de24d43da87b7013e00ec024896a81ff0b24149896c81cf175c37a85fb12f603fa024caff06fa039c024414188aa223406888b3194504963a78124825706540e3410f947e1082078c97119a6096a04fc37d0592215404f806d0351027e42a809f081d03064bb88290f5a245439386b50182160c2ab40c192ee04ac36d40b199a617c401f40a5896a25c42f882bc80fb0b2459481a880bb114c1648a6907520eac4eb404f81820d12010c90f11721bca002c021009e00144bb86e90d02245c0098969021e25bc212814712d602541bd800512ee013c010801312d2043c4b78d85192e320c33c807d16de12f434981630e3222dc37e88c5084a2e0427089170d02339c4b38d1117762f0c058896b012a0dec0278021002625a4087896f084a00144bb8851065602940a7805c814b008467385f1021e25bc37e8c97190619e403e8b6f097a1a4c0b18719116e23140278013170213841bd832912d612e4192808105fa2dd439088c9179e2eec61a809510a20cac0818bc317ae00146888cd300de27ac58584c5014a3594429807f133216445fc8c751722018c2fa88e3031d02962f8802119ce043c03e8b6f097a19e438c804f00262e04270837b065225ac25c832501020bf4669806f13d625bc37e8c9719061a4c0b188b7118a2dd439088c91a222c2c26286e9000a25dc3408917020602946ba8d7715a60f8c45881590ab6081c3548698814b36140528085047502c64ba8d630d6213c40588b75028225d45e78bbb17862f5c4b486e912d6046c04180c101e205ac15d83190712285c23641418e42322c03184bf0281051e4b8808d0ac2173c34a40b1979e2f5c447852f016105061dd8b0b098a029447188290ac22a7458b8a4f0656121c632411b92d2)))) (q (q (q (ReplayFast.packedGroup 6 0x138461d8bc1116e231426b893f059e00846a88d111b0a35940408bf9180e2dd40378bbb088a322c0318cdb0be2029401f8821115a17d46408b0102c902364b4816708aa052c0cb81c0810325d44b5804900ba001203ec977005201243748005001e25bc004896b12ea01c40068cd30dfa325c6418aed0cf225a45c181b90d26058c51f8b6f09c230ec5e088b7118a135c49f82cf004235446888d851aca187c16982d1145a2fe45dd8c07088a2dd40378c8b00c6336c2f880a5007e208445685f519022c040b2407192d2245c389816708aa052c374851d1176070406481d1035501764b4822503e2050202bc96902ce11540a58431032e0702014c97712d2003c4b78009009225d448b871302ce11544b5814b0dd200140fa852304c20eb442480290d2204245538bbf02d61bdc5d4872b041a20bc16d405387ba059201ec96f058622f43c9866d12aa08ac00ac8a513a9004e3c982a3055203ca004c049002625a4173800503ea012400a805112e200140fa800f0092004c4b48009002a25ac0178c83192e19e410a81ff16ea1ba40f485c91916018c1dd896f0dfa1a4c0b18a2f116e13b439084bf0baa272401e889d0be6354426c8d11161600446c281d880a3249c644401180220e9c3a58b1a807b2dd464583bb097e29044e481f512ea35941ca8d5109b2239c5208d85074e04943a58d7d19122e646698cdb062900be2ea896f084a1ba448b81bd053618342838b2e802b01444b8800f12de1bf464b86790092004c10a869302c6320c002800912d607cc5fc8575118a28bc2358b750e42272401e802f124e0c3c00a8d63074e29a41f78b3280a317c4007896f0dfa325c33c804900260854349816319060014004896b03e62fe42ba88c5145e11ac5ba8721007a00bc67386b10bbe3544028800512d60024017830f13920e9c53483ef166501466b18d851a22067417280810b9100f6004800f005e012400989690082007c00284730dd225ac5f988ed11ca23dc01b8009000a0124374801312d200bc00f8bf311ca07cc069803d00ba014201bc00503ea003c4b780490dd22efc0b588d109e22c6452d83a10aaa09e4293820f012e04344178076805f0014004896b03ee25d4256830f16660a74629401592e215840fa86e90d2a03946738cd100c6336c6778c83192e2dd464583bb00de05a44b8882912de34446c281e116163544262805300f9002602486e9000a07d44bb800900ae0124009896912ee002400a896b001e25bc01b8049002625a40178b01001e25bc37e8c9715da19e410a869302c6320c5fc8575118a34442f8800912d6285c1e48b8119ce12e41e38bbb088e28bc5e184e9180e11145ba8c8b00c6074c39083bb02d22c2c2628bbb0092004c4b48a17071225dc5c08ce70dd2003c4b786fd192e00140fa8c8315da07a448b8b6f1b0a32245e78cd311c60f6c0c4405792e2158448c82b0806f1784468815f02b60e1457a8487021500be4b5800503de07c4446837b009d0056004897700921ba400281f5006e35944ba8049002625a40048a170792057c0ad8aed0cf2085434981631702339c007896f0dfa325c00281f5190600542f7802f17f215d468888c5160225ac25c83c71776111c5178bc309d2301c2228b751916018c0e98721077605a44bb8ce7122e361464480ce806f25c42b08919056100be4ba800907920124002822916c225aa00ac049002625a40048977001e25bc21286e9000a07d448b85d503790026024801312d2003c4b7842512ee002400a84f1011900560048049002625a44bb809d0dd200140fa896b005e10fc01e8015059a0dcc402893f127a0dec15d8ad900ae02fc3f8842b0e5a24341508049002625a4007896f143e2344374800503ea245c41f84f116aa2a0c41a8555090e2ecc1078c650eaa2eaa00ac9770092004c4b4809d0012003c4b7896b005e00f46b185f10dfa325c33c82150d26058c6418bf90aea23146888b8119ce1ac42788d850422301c5ba8721119201c42e68aa7160200dc4d38cd3177601bc044801480e3339c2f8800f12de1bf464b8aed0cf2012400982150d26058c641809d17f215d44628b81000a25a44bb800911a208446038b750e4223246c284f1107e1ac46b18d11084a1ba40fa8805127e2c0403884870ad62c6454e81bf19a613a4037811b002901c641f8917009200840098969001e25bc46886e9000a07d40858c6506920cac03f83a1067a09fc2d385a50e5e19bc43188670225005600a8063019d00f61c984b9007a0b340388a68807b0124007896f06f612e41c9843f0dd200140fa891700a2030c2e683af1412040c63283e506560bc4177807f007a0f62038c3ef166500f665f83a0805f25dc0248013013a17c4007896f00121bf464b8679042a1a4c0b18c8317f215d44628d111702339c6a886b11b0a0174017896b097201240098969001e25bc4bb8d85001213c448b8d51013a17c437e8c970cf20854349816319062fe42ba88c51a222e046738211180e2dd439088c911ba01442e68aa706b200dc4d38265064a31940f68b6f17761384042849900c600f2017cd630422301c5ba8721119200bc0cc811b002a1384038806e81032cb4669405d8092004c4b484f1107e0084374800f12de00140fa82cd0eae2a0c1b980b50aaa24fc3ae8bb30d6621bc3b287630b31) (ReplayFast.packedGroup 6 0x25ac4b4816703ee07e42984029800620d42a2883316a9008e4b3816e800f25c400387a9134e160c00f850f0f81006e02486e903c900660048049001e25bc00a893512d21cf44b586e9000a07d4056836f122e20fc20d86090f6e24fc05e80190006008c00d82cd05a609840148457081204fc3a283bd077e1fc402a8537061100a64b78b19106a1e44430879f0ab9006e007896f0012012419c80030dd2106c39e8005003617e403688030229008e02489690032000c007896f001200541b789350c1224fc010883f122e1cf4374800503ea022c01182cd0fd61e52011c009009200540568cd3001e25bc37e8c97190619e44b48b8303721a4c0b18a2f116e231426b8d510032358c1b787b7017a28fc49a8609127e36143588d1100462dbc27082fd00de088466d808500c5008e0248bfb105e008441f88bb100e2d541bd849480370124010883f001224d4007896f0e7a29a415182d9106a2b6424a8b54803325a4007896f0092002400a836f0f6e02f451f80ad19a636146888aed0cf22e0c0dc869302c625ac37e8c97000a320c1678d5117762f0c51788b7118a135c00c83a900460b4c0388a2d16de2fe42708c07088a01bc03182d519b6237416b8b0b04da0b742fa8b010036014a011c005003201b40048049002a02b4669800f12de1bf464b8c8315da19e44b48b8303721a4c0b186e908360dbc3db80bd177628bc45b88c509ae2f0c1678d5108aa28fc6c28d1112d60a244f281bf00ba02345fc8b6f180e1384037844505aa018c46e8cdb05ae2c2c13682dd0bea2c040b240198012012400a80ad19a6003c4b786fd192e320c576867912d22e0c0dc869302c620fc374841b06de1edc05e8bbb145e22dc46284d717860b3c6a88455147e3614688896b000a187c02b810905a60b445b7889b145a13840df8bf9088a301c031806f19b60b5416b88dd161609b416e85f51602059200ac0090ede0064002896b061e005200cc00512d600544ba89c900320e9c41d81f717f60bec280401d8dd207d428e85fd0bae0354011897b0cb620bc03b8944803300644b482e7002a25d44b5800508de03641d381f914d200744c68a670e590076007896f0012012400a897512d6001423780d9003225a45fd8359089211441a985491a221bf464b81f317f2320c33c8bbb053215d44628215082628bc2358b750e4210945c083a71b0a35940fa8d51009e2dbc2e48bcf1916018c01d8b01096a17d416a8cdd11ba0b5c5858b9902f2007410c8a35016600a43d6828e80530024007896f0dfa325c6418aed19a6060c252802903bd0076024800f12de00644b48425170200144b58015177607cc5fc80091b0a35944ba86fd192e07d46418aed101200d4669883705ba07340ef8995108a007409740298be2211200ec01d03490066024801512ea25ac00281f703f21ba420d8530802b00243b7802905ce003c4b786fd192e320c33c8009009225dc4ba8019059e0854349816312d600a45dd8a2f116e23145e18265072634446c28d65000a07d43898917179e2f5c00a82cd14b229a45fc8449180e01dc5ba882f06b20d4c390854916ae322c03184b5004600ec2fa8cdd0162055c0ae4015801e25bc004804912ee25d400c82cf042a25ac0148bbb17862f3c5eb89170dfa325c64186790d26058c51788b7118a2e041c984251a2236146b2800503ea020400a8b6f17f21384603803b12022dd42fa8c8b00c61c8466e84b50105008e28e88bb0192008c2bb401980520024024800f12de25dc6b289750dfa325c00281f519062f3c00c82cd00b22e0410a8073042222dc462806116de138403d804900320b34002822906f60d1203dcbf9180e2c045ba830b0e422f5c4808c8b00c612d42f8837b06e62eec0ae818119a6032a030c00f12de25dc0148049084a00140fa804f922e013c064884680b30064166897508aa0dec0c3404f922e12ac0648022803325dc014800f12de01246c28d6512d60014027802912ee003c4b78049179e35446c28d6512ea25ac37486fd192e00140fa8c830cf2052c22a807d16de12f4349871902c622dc462801900da0ea4130880317762c0408e8b750e4201645fc80891916018c25a85f1097202541bd8a9315be029c0308217167e046415e4019801e25bc37e8c97190619e4002804912d625d44bb802900fa2dbc25e869302c61c6445b88c508aa052c5e789171aa234446c28d650dd2187c16982d1145a2fe45dd8c0716022dd413080890e42322c03184b50be212e404a8a9307ea01ec00c8c1507ba0e4410b8303078a1a6c0e1850b071635da027c081013a07bc0f8888d06f6013a04ecb8116de1384007896f0dfa325c6418009009201cc10a8211116e23145e784251a2225ac00281f517f2301c5808b7506161c845eb89011916018c25a8bbb007617d466e8083816220a45048034802b25ac00480490dd2003c4b7800503ea08a411381ef03e2020c446816b0af60052040c51d0bfa035432d880f12890166130816708aa052c0f88a2d111a0164022812b085901f64b7851d0bfa22ec06a865b039500a6004876f0052003c4b78009009225dc01fc16f12cd00a64b4897508aa00a4166837b030d00a64ba807d000a01b44bb802900921ba4007896f001225ac038800d19a61bf464b8c8315da19e44b48b8303721a4c0b18a3f16de)) (q (ReplayFast.packedGroup 6 0x1b5a012c013012225b2000c0090ede194c000400392ce145c2be88190005008e0578310804321740478092803f211c016401d9182260a00dc04b1465001e521896f0dfa323403789eb000d00164b384f1000a006a009c01302e208f44b580b7030a202c0f8888d08d1004e00982e712d100662eb80188037067c1c7401991761c9c637836306c215dc28d8515108e062c18b855c802725ac048817d016e080c11a81f1111a095411880e9068d00363e78000800f2c2c6188cef155613140034009801225c407580008013004c4bb8001001225b407586e90d021ea4033400998a20002003cc6111fe001c2698137001200341708a3a80171274005401380020afc00c8c5f0dd203ac5ef8bfb017e02ec4b8882f0dc615843ff820f12c625ac18f8c9b1756206c009401980021f3c4b64015827210ca009c971124e133a008c6810141003e3c481ad07cd00366bf8b36801335f459b40079b0a0582002c151010d000e32c865d0f490006007896f0012003439e896b000a000c000815f02b601240fa8007002623442f080f9002200c44b8831f19110046468873d02be056c2f080f9084a175444e80110e962fd43068946802700140078049001225ac0008003001a001c4b7896900260e6c018830f12e2249441488bd087e05fc4b386250e360332009cd85001e25bc37e8c97000a25ac00181f317f2320c33c8bbb053215d4462800112d22e0c0dc81ff16ea1c840248009001a07d40288cd300de175444e801103ea01446a88007071228dc0318d1101e1001e4b78019126a0c3c47884750e7a1ba44b48007124a22f421f89670a3a17442dc817300250036002800f009225ac000800312ea005400c89c903ea0e9c006839512e20c7c644400d9b0a000c002800f009200244b58001002a006450b8d6512de1bf464b81f317f2320c33c8bbb053215d446283890dd207d46a8876f03d229040288b6f0b92334c25e8c8b00c6135c66d81ff001a2f3c04d8b8105aa0b5c27084d9186a239c5c881250bea35f441b80c7173100660fa802e802b00144b58003009225a4006c97503ee07e4374841b0a61001e4b481f703f207d4187803f0d560cd448b82b680070024024800f12de000c003842501dd001e0248007000a07d4007896f001200040018977126a1ba40af815b122e0a6c5484007801e25bc02480090002000c4b4897711e20b3c01f400380920004001800f12de00244bb8917026618341424003809225dc000800503ea000c007896f009225dc00086e9000a07d4003800f12de0024024897712ea25a406b803e800f001c2ea89170eb206f2003c97700120124374800f12de00140fa800719a61ea4131800d0181001e02486e912d2106c002800f12de00244b5897512ee00fc48b80010baa29046a88d850cf22e0c0dc869302c611546b28d1107121bf464b81f519062b040258bbb037a2f0c5178bcf018a22dc5eb8b6f118a223c03284d70495000e4b8891919110006004876f00060b9c007896f0dfa325c002896b000e07cc5fc8c830cf22eec14c8575118a104c02480091392005400184250dd207d400c85f31aa213c4000875700ee2a0c6888d85154e20bc2aa801b041e147401a801d16de172466984bd00c6135c517846b00de03c2000c049002a000c007896f0012001c002896b09e207e4468873d0dd207d41a4801d0636156c0cd827f067a030c5538001061e246c39680210a96012c015861c803b003c4b786fd192e00144b5800703e62fe46418aed0cf22eec14c8575118a07d40248009139200642f98003084a00d466984d7101235442098b01074e20ec3a58489090a361400e8d1116de17241878265097a018c5348bfb0c3e28bc66d844906a62e042358981050e01bc0f381650bea026200cc00f00920024003800512d627240f9801500061ba449a8041003e0cb447288f7006e0064007896f001201240038015000600144b5830f17f60d4c1ac882f03ea07cc374801f08ea29a419688f711ea23944e4826508920fc427882850aaa09e400d819b16622ecc107875d012e1d942b281fd172601fc4c08535043a044200cc00f001200544b7800311a200140fa896b000e0124374801f03e60cb44728bbf0f220c3c5fd882f02d624fc49e88f508ea24d439e8b55007a190444a40078092000c00a8009001e25bc21280ee800700243b78b8315da000c5b684e112ce003c4b78049000e25dc37e8c970cf225a40dc869302c6320c002896b03e62fe42ba88c5177628bc2358b750e422f0c0fb81f91392005437485f31aa22cb420d8cd31b0a3444037853101e2018c07a844516020a5402f400392d625a4007896f0092001c4bb8009000a27242f98019000609845808d51147e1bf464b8aed0cf22e0c0dc869302c6320c0f98bf90aea23145dd8a2f08d62dd43908bc303ee07e400a873d061e008c2a2837b114a2c540128d11017e0d646c282230dc620ec60b848519a60a1c03784e9040a03c2011c96902ce115c151895f07661b8c587804509ed0086007896f00120124374800503ea1e441bd850b092a0a2a00cc96902ce25ac0038977000a07dc0fc8530800f005400480490dd2003c4b78935000e003c4b780090092008c0028019002a11d4007896f12d60024024830f12d2059c1518335003e24d439e802117f620bc01480050032) (ReplayFast.packedGroup 5 0x7e4b7802512d22344023897118d6004c4b6872709e229c400f852908ed011e00080af07bd006e04a837b0e05002600d80088063048408f80308047008c0044045905204d2020c0170362000201fc0130dca25da01ec9650027004c000400b977600945c0800a80772eec0128b81093900460088976800b001402d4039800a01aa01bc68712ed005e0028016806b0014331402f800a1c12016c005163900ae3ad897680531bc44bb4021934e25da00fca9d12ed00763d9897680331ec44bb400d927e25da002c96b004a000400f801d003225d4006896d12d229540208004803f00740008727007200a40168029059225bc18782cd003a00043938021003e245401c801912ea20fc0b681270056326c5b4882907fa21943d5833b190a2b3454f812d15b616da016c88d10ba20a403c402b82da0b244b7830f059a00743938021003e245401c801912ea20fc39e802b1026176c096802501da0f044b48a9f069100ae0a68145091a25a2014c001015e2f7a010c01d0152000200fc00106b62da200ec97100020d6c1394019803200041648a5280330074017800112ce25b4340803712e224643738039006a030c53c896f16d2006200ec03712e200e4017896d006a030c0128969000200844b784af06f602545ef882905760c3c00e8457133600f42ac801f12ae2b2c50e401d804a0004017896d006a030c1bd82bb16d200dc4b88829123200e453c8969074e0074061860b04d222f421f802d0052211a00ec03d005e25b401a80c3004a00045ef830f05a625bc1bd82bb006e25c441480fb16d2246401c8a7912d2008434084af048600fc46a89f50076266c4328563003a1ae4370802b11ea00b201fc035018600940008bdf061e0dec15d803712e220a404a8039004212bc00f403d80020dec5b4835f04ca025401a803101862f7c06c830f006e25c441480fb00720d541d3899b10ca158c3ee86b919361cb406d824e807725bc0128969006a030c0008bdf061e00dc4b880fb16d2246401c8ac50e5a2edc2b187c6803f0dec4b8800112d225bc4cd87ab0ac6156412c8c93009614a41e18069003e13ea01bc001006a0d6c2e640358002011c4b88039015e2f7c1878b6906be02541bd8265006200d4649856312e500761e98b3319360a8440f8817003900d60128001015e2f7c06c830f16d20d7c241826512d200bc4b68681004225944b384af074e05240b6824f01c6081a010c25f015e2da41bd8095004201345a240318252048c080402784be009a006c013001900be0098000804b0094000402d905e0d6c4b887270481001e64b8c83118a001a015cb1f0e5a045a014c26b07be))) (q (q (ReplayFast.packedGroup 4 0x20a45b480050962005c1878041008600b44468039005e0ccc03a856301c2037c1d68427083e1c9c182897509820682003c96b002225bc01289690012234422b8021008e25c40248b0900020d44139837b0c4e26a415d836306be320c635801312da0da46888bf904ca12e404a8c6500362eec01d800b03da15d40078a2f180e2c04018800719fa02e4350813b06621ee43dd879f1446050c206803314160dac21383fa800f011c4b88b0912de1bf4668800f1aca339c0098bf9004a2e040038015181e2dbc0154011808e25c4009801112d90026000804712e201245848273135200740128969002625b400c89570042007c1e4896b0972025401180090699007e4b58021008e25c40248b0900320074000835104e60dec4d482bb06c6320c0128969002625b44ab8d1117f212e404a810318ca0a845dd803b00160d242ba800f145e301c00f8bcf13722d5c5f18be5171e086c3568009004e29ba00fc04719a225bc37e89710d422c2467380071aca007a024c0470e1d003e0128b811602003a010c021008e1c3a010c013008e25c4012896f12da25d400e802112d201242f18a5a8093004c0238971000200944b7896d12ea00744b48ac70042255c057846919520d0446880490c92097c06e80f680930004057846919520d0402580dd082d) (ReplayFast.packedGroup 3 0x11c4b8800712ce00040a98155015e003412f896b06f6025407b810500150036002801312da001c4b3802512d20da42c1803c8017004c4b68aa700890026009896d004a25a400686fb007d00160238009000a25aa004c013004a001c00080af17be0b4c07d804712e220a44b4896d060e002c4ba83a7006a25aa003c007000202bc5ef82d3059a03ec0238971105200944b4896f0012003c468873d0692002c0af896b0bc203e4016400f8002001c0578bdf05a603ec4ba83a7006a25aa005c02512d20b344b788d10e7a0d24023897109fe25ac020856306090026003804712d6001600080af17be0b4c07d837b12e2)) (q (ReplayFast.packedGroup 2 0x11c4b8800504e626a44b7837b05760d8c003896706a231ac009896d06d21b9c01289690bfa0c1c29e897b1419000e02389710ac2001c4b380050012011c4b8801312da00a46358369004a25a44b7800b0006172c212803680071f2c009896d12ce1b9c01289690bfa0c1c4b8853d0d3e000c41182768017) (ReplayFast.packedGroup 1 0x452a804712e2004c4b6802512d225bc0038967000a000c00c801d0012172c52d40098002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x42004002000006000006000000004000800088400000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x42004002000006000006000000004000800088400000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x42004002000006000006000000004000800088400000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 82, 87, 91, 107, 122, 157, 158, 181, 182, 205, 218, 229, 234] 0x42004002000006000006000000004000800088400000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
