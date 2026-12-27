import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10e615266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc2d853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1da3345686d)) (.fork (leaf 0x2ec1f83c0770e41982b036) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdb5af24a)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e639c718c3)) (.fork (leaf 0x108a0f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbd5732e4)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023fc778df)) (.fork (leaf 0x13e23c4580f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12d8aa)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c668cb)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2022043c861) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x121812)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1035ff260)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 27] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b235464859)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61dc39853) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc4d82302)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7506a)) (.fork (leaf 0x16a2644a893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12f82e)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21b42682d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xb4561234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xeedd63aa)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x123896)) (leaf 0x10d1b3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 10 1 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23646b899)) (.fork (leaf 0xf21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844f891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021e42c839) (leaf 0x144681286))) (.fork (.fork (leaf 0x101153) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61dc3a873) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc157b2f4)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7)) (.fork (leaf 0x12e25449883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfadee25c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1b435865) (leaf 0x138840))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee3cc738e3)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x18624c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xeb5cf252)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d439835) (leaf 0x140850))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x122894)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1422644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219422825) (leaf 0x105e04406)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xf61b43582b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d877) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe45c124e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e61ec39853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc8589310)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11620c05803)) (.fork (leaf 0x10f195) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1005f93f0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3382f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb8569236)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x19a2444688b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12c828)) (leaf 0x1ae31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d239464869)) (.fork (leaf 0xf21dc33837) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214427811) (leaf 0x124898)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1338b6)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xd219c32849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1822844f899) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x114a27)) (.fork (leaf 0x1021e43b859) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021c436851) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbf57723a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c470881)) (.fork (leaf 0x16224447889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf8dea25a)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be36c6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x12622c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21d439865) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xce595242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xba1540e815)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x131832)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1be3746d8cb)) (.fork (leaf 0xde1b43582b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1622bc568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43d875) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c718c7)) (.fork (leaf 0xee1cc29833) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc6d8623e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21bc35867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb6565234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x19623c45883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf0dda256)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd5da4246)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10a60d418)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10813f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16629451883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdfdb824c)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x5b036)) (.fork (leaf 0x1a625c49883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf03de)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x10e1dd)) (.fork (leaf 0xfa1b43584d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19224444809) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xed5d3254)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1d239c728c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd1d9c336)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x620bc1682b)) (.fork (leaf 0x1722644a889) (leaf 0x151872))) (.fork (.fork (leaf 0xda19422825) (leaf 0x10760740c)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf61ac3182b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba354668c5)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c718c7)) (.fork (leaf 0x1e61cc29833) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xca58d240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x12222408809)) (.fork (leaf 0x1ae2644b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1025fd260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1bc3584f) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x10ea1b)) (.fork (leaf 0x13e2444788b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf4de2258)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x142854))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd95ab248)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbe16c2784b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10d613266)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1021e43b875) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1021c437831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12223c46889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ba36c6a8d3)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x20220438841) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x108159) (leaf 0x129822)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13766727e))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xcd593242)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd219431845) (leaf 0x103e00260)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646a859)) (.fork (leaf 0x104169) (leaf 0x114621440))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x104a07) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc31853) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11f88e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44a893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfa1b42682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104147) (leaf 0xb5563234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623445883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12b8a6)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x1ea1d432855) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd4da2246)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1cc1a833)) (.fork (leaf 0x1b627c4d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21a433849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1da3345688d)) (.fork (leaf 0x1c22844f821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb215429845) (leaf 0xdf5b724c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3a472865)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e88c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x4f01e)) (.fork (leaf 0x1a625449883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xfb5ef3dc)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xda1ac3282d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x109145) (leaf 0xb155b2b4)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3545a875)) (.fork (leaf 0x13224444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12a8a4)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1cc32835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd159b244)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x106e06262)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61bc3584b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2ec5b8b3)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3b85f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1288a0)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3a473867)) (.fork (leaf 0x1e61cc31853) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x120890)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14620c11803)) (.fork (leaf 0x115195) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1308b0)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb956b236)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x19a2344580d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf3de0258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e23b4728ad)) (.fork (leaf 0xfe1dc39837) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd85a9248)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10ce12266)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d21a433865) (leaf 0x110619430))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023c440871)) (.fork (leaf 0x14227c4c821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021e434859) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021c434831) (leaf 0x13c848))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc05792f0)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x5)) (.fork (leaf 0x16224446889) (leaf 0x14b866))) (.fork (.fork (leaf 0x10815f) (leaf 0x12e82c)) (leaf 0x1131cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1d239c728e3)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x18622c41803) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d439835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xcf597242)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba16c0e81b)) (.fork (leaf 0x110197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x105603262)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac3182b) (leaf 0x115623444))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43a83d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1e61ec39863) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc758730c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf825e)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3582f) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11b806)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf1ddc256)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a472869)) (.fork (leaf 0xf21dc39867) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd65a5348)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4d81b) (leaf 0x153876))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3cc59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b9370)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61d439863) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x72064)) (.fork (leaf 0x1a62cc49883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfcdf225c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb355f2bc)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19226444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee5d5254)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d42a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd2d9e33a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722844c889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x118629450))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2022043f841) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe6dc638a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcb58f240)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x102dfe260)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbc5712e0)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e27c4888f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf5de4258)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da394668ad)) (.fork (leaf 0x1ee1dc33837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12581a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15587a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10de14266)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10e615428))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1e23bc738af)) (.fork (leaf 0x108177) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb024a)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021c437851) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e27c4780f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf75e725a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x20220438861) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x104159) (leaf 0xe7dc838e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121892)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba1340e80d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1035ff3fc)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23646a899)) (.fork (leaf 0x102169) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1da394568a5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x102a03) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11f80e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x79072)) (.fork (leaf 0x1aa2644a893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb4d62234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x12b826)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a4738c9)) (.fork (leaf 0xea1942a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd45a1246)) (leaf 0x1161b3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x720dc1a833)) (.fork (leaf 0x17627c4d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 3 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21e434867) (leaf 0x11161b268))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c48821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144e82286))) (.fork (.fork (leaf 0x103153) (leaf 0xdedb624c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3a4728c5)) (.fork (leaf 0xee1d439853) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11e80c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x87)) (.fork (leaf 0x16625449883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x107145) (leaf 0xb0d5a2b2)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x18628c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12a824)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xea1cc32855) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1941a825)) (.fork (leaf 0x1722644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x106605262)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac3182b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x128820)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1e61ec39833) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12620c09803)) (.fork (leaf 0x114195) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x130830)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c728e3)) (.fork (leaf 0xde1ac3384f) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8d6a236)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c8a8)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239454869)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd7da8248)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10c611266)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219c32829) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021e43a869) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021c434851) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbfd782ee)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x20238460881)) (.fork (leaf 0x14224446889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0xf95eb25a)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14622c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe9dcc252)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d439855) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xced96242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xea1541a815)) (.fork (leaf 0x10d197) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1318b2)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1be3746d89b)) (.fork (leaf 0xf61b435863) (leaf 0x11562326a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d86d) (leaf 0x148689510))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc758723e)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2644a815) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe21bc3584f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb6d66234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1962ac45883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf15db256)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x108175) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd5da4346)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ae0e264)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21e434865) (leaf 0x13583a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c62cc51883) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3cc69873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xe05b924c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc31853) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x6a054)) (.fork (leaf 0x16626c49883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfc5f13e0)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb2d5e2ba)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15226444809) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xeddd4254)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ea1d439835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd259d338)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22644a889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1328b4)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf61ac2582b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da394668c5)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x2022043f861) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe65c5388)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c71867)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xcad8e240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1025fd3f8)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6394718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x110a1f)) (.fork (leaf 0x15e2444788b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf55e3258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1dc33837) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd9dac248)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021e43b869) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1131e3)) (.fork (leaf 0x1021c436869) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0x11d88a)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc70881)) (.fork (leaf 0x14224447889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf85e925a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x20220430841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1298a2)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c63867)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xcdd94242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea19431845) (leaf 0x103e003fe)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(bitC h 48 1 3 (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0xf61bc3686b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de39c578a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0x10817b) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1e61dc39863) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xc658523e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa25449815) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfedf63ea)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1da1b42682d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x107147) (leaf 0xb5d64234)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13623c45883) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf05d9256)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1ea1d432835) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd55a3246)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x17627c4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23646b899)) (.fork (leaf 0x1d21a433829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10413f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x15629451883) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215429815) (leaf 0xdf5b736c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d2394628a5)) (.fork (leaf 0xf61d439853) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x5602c)) (.fork (leaf 0x16625c49883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1da1b435865) (leaf 0x11e635270))) (.fork (.fork (leaf 0x10c145) (leaf 0xb1d5c2b6)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15224444809) (leaf 0x14785e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ea1d439865) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x107607262)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6585b)) (.fork (leaf 0xf61bc3582b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc2f83f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x1e61cc31833) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc9d8c240)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x18620c21803)) (.fork (leaf 0x13e2644b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x101dfc260)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce394718a3)) (.fork (leaf 0x1de1bc35867) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb9d6c236)) (leaf 0x1da2f45688d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x19a2b44888d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf45e1258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23b4668ad)) (.fork (leaf 0xee1cc33837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd8daa248)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda1ac2684b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10ce12422)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434867) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x1822844f891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021e434839) (leaf 0x143856))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xdd5b3364)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc0d7a2f2)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x85)) (.fork (leaf 0x16228448889) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14624c41803) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeadce252)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1d439855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x122814)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7a0d416825)) (.fork (leaf 0x13225c4a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x105e04262)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x13683c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe3dc037e)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3a473867)) (.fork (leaf 0xf61cc29833) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc7d8830e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10e195) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xffdf83ee)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xe21bc3384f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb7d68236)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1ee39c6b877)) (.fork (leaf 0x15a2444688b) (leaf 0x149862))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf25dd256)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23a472869)) (.fork (leaf 0xf21dc39837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc214427811) (leaf 0x124818)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x133836)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23646a859)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe0dba24c)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61d439853) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x73066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c868))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf23e2)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1da1b43584d) (leaf 0x139842))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11a804)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1922a444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1d432835) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123816)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22844c889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee39c6b8c7)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x2022043e861) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe75c738c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee39c71867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xcbd9031e)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x19222424809)) (.fork (leaf 0x16e27c4b893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x102dfe3fa)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e639471863)) (.fork (leaf 0xde19c2782f) (leaf 0x13b846))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15e27c4788b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d82a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1da3945686d)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12589a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10de14426)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b1a804cfd915893f6e7ed8ab89f9f3f6c55b4fe395523f8c7e78a9aa00f3f8c54b500593261912801c9930b9140064c785ac9fff26441314ffd931a09327fdc98d01f93fe64c880869fef26440254ff584961da44ce4ff38506111a7f8c04101713fbe239847d133e3fb631a869c9fd71a8431386829fd3183c30889ae9fcf26743b188d911453c7e3b188d90f093f2e7d585a50f5e167a7e2cc7f0ee632027e3cc5f1f5e31827eac07700e13f4615c8e5305813f365a28fad168d3f265b18b651faf190432189990232267a7eecb5313a22d5278ecb711f6a2dca7f2cfe516422cc27f2cfe51e3a3f4c57d8fe115da3f7456e8fd9159a3f5c7e48fcd1fa23f547e38fc51c4a388c52e4fc59f8a29aa7e3cfc714f13f567ea8a829fa33f445484fcd9f9a2a827e4cfc915613f5e7eb8abe9e3b3f4c7f08fdf1fb23f6c5868b0f15fe2be45748aeb15c22b645638ab91e3a3f3c7e58a9915362a545448f1f150d3c765548f1d15493f965888b1e9fc73f8c5428fa9150d3f8e7e58a889e3b17e44ca4fd395de3ecc5784fe19fbe3f7456d4fdf9fbe3f847e98fcf1f962aac5568aa515322a6c54a8a891e3a2a1a7f0cfdb15753f7e7ec8ac89fbb3f747ed8fd715793f767ec8aca9fb72acc7d88ab49fb32b047d58ac29faf3f247e98aae9f933f347e48a9e9f9b3f447e68a8e9fa33f547e88a809fab3f547eb8e231c42296a7ebcfc514d13f567e38a769fa73f247e78a9c9f933f347e48a8c9f9b3f447e68a7e9fa33f447e98e211c3e29627e9cfc514cd3f467e38a749f9f3f247e58a8a9f933f347e48a7c9f9b3f347e78e1f1c3a295a7e7cfc514c93f367e38a729f973f2453d8fcb1f9a386c70c8a529f9b3f145304fcb9f8e29ba7e4cfc91f96387470d8a549f973f145314fc994e23f1e4c88a6c9f8b263452f4fc38012284c0054fc1801228440054fbf8012283c0054fbd801228340054fbb8012280c0054fb9801227ac0054fb7800a26fc0034fb5800a26f40034fb3800a26ec0034fb1800a26e40034faf800226dc0014fad800226d40014fab800226cc0014fa9800226c40014fa79326263c4d54fa5932226344d44fa3931e264c4d34fa1931a26444d24f9f8016262c0044f9d801626240044f9b8016261c0044f999306002a7cbc98100153e564bf800a9f2725dc0054f9192ea002a7c7c97300153e36487800a9f1724340054f899216002a7c3c86f00153e163c180069f071e040034f818efe001a7bfc77d000d3df63bd80069ef71de40034f798eee001a7bbc775000d3dd63aa80029ee71d4c0014f718ea2000a7b7c74f00053db632c80069ed7195c0034f698caa001a7b3c653000d3d9632880069ec7193c0034f618c9a001a7afc64b000d3d7632480069eb7186c0014f598c32000a7abc61700053d562f080069ea7177c0034f518bba001a7a7c5db000d3d362ec80069e97175c0034f498baa001a7a3c5d3000d3d162e880069e87173c0034f418b3a000a79fc59b00053cf62cc80029e77165c0014f398b2a000a79bc59300053cd62c880029e67163c0034f318b1a001a797c58b000d3cb62c480069e57161c0034f298b0a001a793c56b00053c962b480029e47159c0014f218aca000a78fc56300053c762b080029e37001c2af80049e33001c2ae80049e2f001c2ad80049e2b001c2ac80049e27001c2ab80049e23001c2aa80049e1f000c2a980009e1b000c2a880009e17000c2a780009e13000c2a680009e0f000c2a580009e0b000c2a480009e0700242a3800a9e0300242a2800a9dff00242a1800a9dfb00242a0800a9df7002429f800a9df3002429e800a9def002429d800a9deb14dc0044ef38a6a0022778c53300113bbe29880089ddb14b40044eeb8a560022774c52900113b9e28880089dcb143c0044ee38a1a0022770c50b00113b7e28480089dbb141c0044edb8a0a002276cc48d00113b5e24580089dab12240044ed3890e0022768c48500113b3e24180089d9b0e7c0044ecb873a0022764c39b00113b1e1cc80089d8b0e5c0044ec3872a0022760c39300113afe1c880089d7b09ec0024ebb84f2001275cc27700093ade13a80049d6b09cc0024eb384e20012758c26f00093abe13680049d5b09ac0024eab84d20012754c23300013a9e11880009d4b08bc0004ea3845a0002750c22b00013a7e11480009d3b089c0004e9b8446002274cc22100113a5e10f80089d2b08740044e9382560012748c12900093a3e09380049d1b04940024e8b82460012744c12100093a1e08f80049d0b04740024e8382360012740c0df000139fe06e80009cfb036c0004e7b81b2000273cc0d7000139de06a80009ceb026c0024e7381320012738c097000939be04a80049cdb024c0024e6b81220012734c08f0009399e04680049ccb022c0024e6380de0002730c06d0001397e03580009cbb01a40004e5b80ce000272cc0630009395e03080049cab017c0024e5380ba0012728c05b0009393e02c80049c9b015c0024e4b80aa0012724c0530009391e01680009c8b00ac0004e4380520002720c027000138fe0028025000d38f60028023000d38ee0028021000d38e6002801f000d38de002801d000d38d6002801b000d38ce0008017000538c60008015000538be0008013000538b60008011000538ae000800f000538a6000800d0005) (ReplayFast.packedGroup 6 0x402e7038fc11c1147867078fc31c21404e8088b0b202647547f08ae8a02340448f091df201547868ea8ae6a3bf2b3c0418ad0a3bb2dfc8ee8b7f0cce2e028eec997170204dc4d04fc5990231fc7e28261133d476e0ee807b036547660e68998a3af266431f873f0e19475656f90f915c1423e4cc863f0e7e423a8e9c07900e147464d187ad2335473e3b287e6a39b18d434d51cb933a3df47bb889ca39303147d251c79b3e10646d051c5933646fc52387e4a38726744518a3d114947064ca8f491ea617f28dfc7dd133546f60c489ac9ebb1a547ae8698a377119c7e851b99332043c8b451b7934608f411d899d133625043da892ca36b268c4958a47126546ce0eb89989fe726842398ff2a363135c8d7d1a3133946b626089a2a35726542f591a98e8617ea8d3c67f132d46964ce8fb711e210828d1c94509b6268a8d0c1d903b6077c7d282f5230e26b28cfc18f03223e828cec2c11fa226741f583e31d7646628cdc94110e624d28ccce8d1f49465e39c8203132d46564a0899ca327113422c89aca323268422e8133087d463e4e581b4a31b076c07881b6a31700fc4cb518989ba077c0d95187889a0bdc1605185832201c28c1c1db031e03940db5181933a11541d583e2a2ff10242058fa4a2fb0f0c1e08fa0a2f7113c22d89aca2f30b6c4358994a2ef266c3b3884f0f5a25048b65175853226828b9c99b0fc628f43f24f45932a17fc7a285faa2e3267c7428e9307f945be81b82baa2db1f7c4cd516b913e2672880c80322021fe28b4c1db03a9459e0e681d31d0a45960ee8fa4a2c71ce41bf9161810202e28afc2070e4545766cf88dd1b41456e410881f104e3e9c35889aea2b306c44e381b4a2af115c4d05155934211144fd843ea2a7267420580f307d145467da840b01e6060c0965041a08210fa8a7c999097212ac0e6514d980a079c603514b99f21f3c67d51498d7e1af44d7508d8f8e42328a3c6630db61c8a8a2c7871f4545063e29140a28718ec7d151418f0e210285fcde51bce42fc4a4899aa27f1d043698726a27b267c89dc473088544e640d88151f4d44de7ad8fa2a223219c888513597722f3a899cc0503c2301a898c9610f7e44be3b7912d9006286c3fe512b8cbe1caa894c9a1076a449e239910aa24b1f9c4cd4f398b823ce483551239e6e3d647d151218752424a88ed11d1341447e3b988cca23b0ed488dc475221544664018a1d1001445e20d89aca22b198c889c6230c3944463a68984a21f268421e8a0508813fbe23d8feea21b0e8c4ce510b887a2682884cf431e961802883cdcf1f7a3742882c6351f4d440e7a18f4b0c0d44067a49098a1ff367c6d088e711d23e9a87ecfa70ec21f9a87dc86320d543e62e38994a1ef33d468550f59ac63eec6b250e79be2439a879c767133943c64ff84c2a1df1c3c4cc50ed875212f2875c48104cd43a623d82d49f7f3efc6fd50e79f7e37e2862d0c51335439646b88d5135d41de32e863b20ed438e4ae8957135d43861d290c8a1bf13144f284baa1bb233c4cf50db8c02285c30150d992ba1d244c24f63932e19fc7b1867ca1af267c4658a51119d435623982d6a1a718a47d350d188f60b5a867c4d903261302866c6c70c39432e26c84c0a193268c27b9092a16b25b485a50c792c241ac83d8f4f1f4d431619489f1065542767a7909ca1871a8c35389aea183367c2068da0a17f37942728de6a17b205c4d74fbf9bea3efc6fb50bb88e6267a85cc6dd0db63e8a85bd065125542d631f8704a1571f0485550b393321ee483c896520f61c2c7af8fa6a1633d547d350af80320222856c6391f4542ae3df8fa2a1531a5451486969fff3ffc853c773133d42967a98fa6a147265c33e8a290cf542864ac895f135d427e1f389f107d1424e4d18193212542767bf8fa6a137200452587faa1333e147d35097980a0794603507f91fa240483f899ca12b1d9c4a0889ea0ab41544cd509389aa130a848c7430e49423e4cc86d312c61c12846c7c51f45422e16c89f305a9422636989a2a10f3efc289508581f618bc4ce5083897e268a840cfbf0676144a83fc3a3088541f64ce83e307d63a342048fa4a09f0a34827507b8ff23dec3ff50799332259438250779f5a1b34310861ca0eb045c1fb507393461b344a3892ca0e3266408581d6a0df1adc35e9052a0db1dbc3fc506b900228fc3ff506992c21e943fc5067928e252c19250659102220c7d1506392c2268a830c3b520bf13dc25d505d90b621844d7505b89f225c44cc50539012414a82cc851109626ba82bc30706123e8282ad03f0fc6414e4068fa6a0a31a64825899f076a11dc223504f850e3e82826c63b11061872825c69f144e1a62824c999134612ec72f81cca08f25544a384c2a08b1e8c3d38fa2a08726640eb89d703a541061d7887f133940fe4cd87df1efe1f8a81ec30105fa3e8281dc30506063e8281cc47d088d40de16f82e51f4940d670b8e269f8f3f1c63550339f8e31a2818cfc718cd40be7e38c64a05b3f1c6314f1d9e3a2df2815cf1d16f540a678e8b78a04f3c745bb50259e3a2dd27e4cfc916dd408e7e48b6ca0433f245b5501f9f922da280ecfc916cd3f367e68b50a0373f345a750199f9a2d3280bcfcd169540567e68b48a0273f4c57c50119fa62bda807cfd315e940367e98af2a0173f7c56b4fd99fb2)) (q (ReplayFast.packedGroup 6 0x477c8f18d5aa3bf43d46b35017a02e477c7e28c8aa3bf47a464c5017a3ce329a80fd01f202e3f146445017a3d2325a80fd1e719494086810901f1f8a321a80fd1e9192940868f38ca2a05340a48108fc5190940868f48c92a053479c6504fc79f8e40a490e8c4ea05347ac62e5033a06640a490e8c4ca05347ac62d5031a06240a490e8c4aa05347ac62c502fa05e40a490e8c48a05347ac62b5027a04e40a480c8b5b2041409e8ee8b86a3ab4754813901f202e2d628ead1dd1709403680691d523be40247e7900723d94c9e1dd899f075e21e44ce53259b8a11f46e3532390fa1894366928aa64335346a593211a960e046a6532190a6266a98fc86b132946860ee91a0a2b720948ad5167a2ce266298ecfad02720444070531b9f56168c2cf53199f56169c2cf51cd8d42473298bcfab00ea01c298ac7432421463e0ed80f1231e46328cac23b13363fd411e91950fc1444e7d69112a30b3eac8c2519ba336268a8b4c999021645a2989cfaf047a0e9c11a51119f864442988c961133e25944b39075133143667e190d8a61f3f0c4c24feb9fd6265a986c74704253c7e7db8f1ea617268c4a1887b125941367d6904ca0c341844d153098d5e060c59a8b330c1a032490f5203a40626827e5c5ef0d923f2a983c4791f860e2428e8538a60b210451088469f830dd47e084590a3214ba981cfb5081604340b980f302594c064cb8153139e055297fc9a30986280425f5109a212265284fd09f133941de4419076a5fb3ecc04e52fb8986268a97cc4bb13454bde26289a2a5eb0fdc4cf52f38e1a2662978c70913314bbe3858998a5db1c1c4cc52eb8d0a265a974c32513354b9e7d78756a5cb3ef448852e391422672970c8cb133d4b7e469899ea5bb23344cf52db9f6e1e1296cc8c9133d4b5e468899ea5ab3f0429752d38fca266a968c7e11335400e87c90029ff343e47fc52cf9f5e08d2966c7e313354b2e7dd8870a5930f8c4ce52c79f5a0382962c32313354b0e193899aa5830ca44cd52bf865a266a95ecfbb07414aee195899aa5733ed432d52b79f5601c295acfa9005d4ace7db827ca5630fac4ce52af87ce2672956c3e513394aae1f4899ca5530fe44cf52a78802267a952c3ff133d4a8e1fe899ea5433ed4096529f9f7a123a94ec159132d4a6e0a98996a5333ec40325297829e265a94ac155132d4a4e0ab8996a52310fc4d0528f88862682946c441134140167eb9004a5173eb430e528983a22662943c1d313314a160e789989f733ee4112528383aa2662940c447134149fe451899ca4fb22944ce527b8d02265a93cc67b132d49de3418996a4eb19f44cb5273914e2672938cfc112f949be49789a2a4db3f0c4c2526b9256268a934c89d1339499e49a89a2a4cb24c44d15263925a268a930c4bd1345497e3008994a4bb3eac2cf525b8c0a265292cc5fb1329495e3018994a4ab17f44ca52538bfe26528f8c9970d4e23dc3404fd9933a23f48d1916aa03340647ec8b3d162226545908b27162a47c457e85ed15fd3f665908fd8a4a330c48cb8c2ea49f348c89c8d24a49b1c8c5168726a49705444cb524985220a5c7d052479346258c36991b4a48b097c12e9069133d3d8e4cb91a71ec61b048295243907e2904422524197661aa45da523f88a6268284ad095133948f61d68fa09fdb1a847f64f5da0963d743528fa6a477207441189aea473395c7d25237934211144fe8442a3db47b45534fd99fb22caa85fd0bf1bd548d685f8de8a3bf477c56951d5a3aa2b8a919c03d1cb20aea918c1dd03b63e9412191a1058148be0d989d3036d48b607a8e93036948ae66882e719a5474e7d5830123a548a66028717180d489e691880f1a4948964318994a4470ae475982baa4431d0c2be869ea43f1ad40c38fa71f6e3e9290ecc450e8e310a90dcc13182a30146038bf913d22fc290cc7051331485e429884f05060ae290ac96712c2267c12e8400a4271d0c39052118bd61c82907c7310e4548368ba883ea417045c1ff52098582481e4e182bca40b045439f8998a40711144fb843ca403416442251ff933a091c27183e2a3fb202c40389aea0bf417c4d151fb8182270c05e51f9933a091c26983e2a3ef26640ec81d4a3eb11ec0988448a3e717142fd50dfa1be268a7f1c63f0d293f4e84291589fc3265c84281ff02a13f7e19b880f13353f962c182d6a02326741d4845307c5404e1fd899e9f9b3ea42b6508581f242144cb4fc98f5e1eac7d14f1d99a20bcc6694fdd9086291441f51efa3de3f7478e8fc920362d847e6901320223f947ef8fe11fa62d045a18b111fc62bf459980a7159d3f8e56b8aeb1fc62bfc59a8ae10be626527f1caf915ce2bdc5858b1b16422cb2808d011160e2c4458c50139622404c58d8b2f1fca2d0a7eed1dd171547be5cf8b9d23de2e347ee8b8ea3df406c5ae902320563f6e8ee8b88a037406c7ed8fd9165e47bc8098b1c9fb72cfc7ec8b2116553f668f78b11163147c68078b02a3df403c8088b08a01f403c8f791f11fb23f6c8f68fe2a3e3477c56a51efa3aa2b928f6c995154a160c55151eb98a23ee462951e9991a3edc64751e7993645d464e51e39ab221946ab51e5a3ca478c4ce8dbb11fe36f28f2c9971b76119c6de51e39b76455c6de50bfa17e379c8d18de4a17f267485f8de72362379285fd0bf1345) (q (ReplayFast.packedGroup 6 0x518ea31899ea8d32f8c5fc53fda7fa2682a33cf85100142964ca85c50ffe41ec852925ea8cb15cc7d15463880a11c49524f67a2d63d9c93954618ae23f32a2fcf6d1ec24bcaa2ed25b1436494a87ec99b20aa414c2d490fca8b7268422a9154a8b31364930545788aa47d2a2ac5c124b9514e2be869928a33ccc929544f933218fc2e2896d243146be27391aea89b1cc4895544b813e02847d054499fea09244cd544788ba00fc15c5445a512275494354439f4650b47e654418e62197c396543f8072033c05d543d88fa4a328d1c4d3234550ee4cb922327ca4a6aa1cd0f924b1446e098911aa86f4c9ca15543581a603444d654338cda1c828d8c941134646c40c991aca8631c845158726a85f265c22e80f7285e04d4925542f932e117407b823d2852492aa16c66b0cd23e8aa15c66d252150a60998fa0a84f26744d790e511ea49faa12c6650cc63e8aa11c5731f9950860199160a83f1d1c87c9258a7df027c9f7541d857627bc15f51bb9fa246eca0dc8ff132d50667a38f5124bd444e3319112a82f266c3b393caa82b49f47c0916aa82721d443b8fa2a8231d74973540f8262265c39886670e55503622993fca8173e848cf931ca813236446d8fa6a63716dc98d5407a64e0e8c1da899d280b250c9315403932e05d401e9300a80313648d1d1a324c54ffe14480a127b54ff694889dd250148f61d5923ca2c307fc8b053fb841a083c4d653f98e7a1cbc39253f78066028409792b4a7eb268c26c81992359433e86789a2a7e71d044cc53f1833a066c7d053ef83fe01d405c53ed8e8e1c829f5c20b0e4d4fa61df83bd1f414f9e4cb846301ee4a5c4ec924aa7cb05cc0ba8fa4a7c7020497453e1848e118c15c53df80ea46128d1d1a309ca26729eec99703fe03a492553db806a04ec95a53d98bc649729ebc29b053a3e829eac08113354f4e43d887d1f454f46429838113354f3e429884f08ba00fc15d53cd9ee63dd496c53cb9336213c8b653c98cbe1cc439453c78cd617c439053c583ea06b29e1c45313420e8c7f953c188a60a0c94753bf819201f405e53bd9afe36529ddcd7f1b21477e6b98d4f23bd4ee66948d3aa76f4cdc68c53b599fe34629d9ccff1a254ec666b8ceca75f479c660532b995a33028f4ccad198d47ae8f591e8a667302c60f502d98163092814cbdf17e940be5ef8bfaa02b40545e751dda3ba2eaa99ccb9317554cee8ee8ba4a67b2e4c5d25343a6824d0c69e5341a67e4d04695533fa66e4cfc68a5337a66e4cf46805337a66e4cec6775337a66e4ce466c5337a3ce4cdc66151e7a3ce40bc814902d18e9479e8f38caea05f4cc48179333186d4cc6997933118414cbe996932f18194cb6994932d17ed4ca6994932b17c14ca680a932917a1405680e9015177540768ee901d174d3f567d58e2f20763f528eed02523ba2e529d6c131027a483c4cb507fa0fe26829d5d31f0715487e3578183243d4ea633587430bce1c82866c66910ee3eb431d8625219944567d6887d0db644529d3c86d0b694e964848886a74724243c653a192f6191a9cfc97b0b994e764bc85aea73725e442c5399843604129cbc21b01494e561c78254a7270e3c02853918902094a9c7c48102854e362408102a717120402753898a4a10929c3c52506854e162928264a707149410b50bf8a46108a805c523049d4796291818ca3ab148c07f501ba0362c9c8ea91e51675409680d902520162ca2883d107217d4d169a290bea693441c9a45381a68a4d229bfcd9d1b594df66cd8daca6f736746d553799b3636aa9bbcd791b154dd66bc8d88a6e7351c7e753719a4234da9b7cd1f1a6d4db66908d34a6d7347c69a536999ea34329b3ccf71a194d9667b8d0aa6c733346715361999e338a9afcccf19c94d7680b8cb89f8b3f1465c535b9f8a32ea7e3cc2b1f8d4d666168fc6a66b30b499a53579806305a9aacc01182d4d4e6018c18a6a32f5c5f5534f97b22fb28f7d1ef178d403e8f78bc4a037406c8078b04a0372c0458b50359bfe40d280ccdfd2069408e6ff8e02a05737f4701534da69a2eba7edd34d175947be9a691ef1761409e8138b96a69b4d347ed902b2046406480d8b5ea69b409c5cd534ba04e2e6281ace0120693efe6f98fbea17f378c85f53499bc242fa91acddf24694d1e6ee9234a20f36e488353459b6e441a8f6cdb523d9478e6d991eca00f36c48034fcf9aaa3f3a804cd53201143d66a890f523c6357287ad0f51ad14d0e69393419a224cfe67e933d99d64cee66a9339997e4cde8f38caaa02f31ec80b4fc598fa405a80fcc79203d408663b9020a3d331cc81451e7a05a479c8f48c711f8a320a8f4d1e91921479e8f38c9e9f8f30fc7e3533598823f1a819cc3d2065487661d9032a06330e481851eb986a40ba816d333205a47ac619921d188d47ae8f58c54a6673074998cc09265f2fcc996cbdd26572f34994cbb7202b2e8c80ed1dd1721409659c91d4a3bb47948ee9025203a2d5c59b9014a3bb47745c151e5964a402e5808b12a01b2a5480651e19526403281ad03523c2402c70651e1a3c2385281ad03523ca402c70551e5a3c2384a883d1071b9a47946e15107a20e375a8f6d1ed1b9647946e051eda20e3752803d0071b9247946df5007a20e374a7e7cfcf23c635827e7d0f51ad9402680491e31abd402687a8d6aa3bf) (ReplayFast.packedGroup 6 0x4ce2833c94320ce091c4ce55b9848e114c15c55b7a4963a2494d541b88ba506aadac99524a6286492b55b3835e3a2c0d955b184820b02a20c743288156be47f8283251943b64d184d321d947fe4ce845323fd42de4d18963216d4fd626a9010ab5b268cad683c327ea45f2ad6c9a309b24bec97b819720754fd681d93f4ab572c8480d55a98e8e1cfc94155a7933a1d747ec55a5856e27dc15f51df89b24ba2a6dcda723c64d1a848c5eb21214c969e99410a8df51bc99294daa8df26749928d9926fe559ca37552ba3c254aaa49d32529254dce992946ea68b4c949a25321a6424dcaa97d52f2642477a803d325200d43d699090f4a69747849a551eba8fe47aa8f3d1e128fe40348f38cc6a04351fc810532fa3c240349978c24a03f51fc80f535da8fe4d727edd1e11fb5409e8f09026a3bb40348f091dca69b47849a65337a01a51fc8f093371a254ebe80691e128fe4eba996d1e1201a4cb299fd00d28fe478499f533ba01a478499d5331a3c2403499855a3a01a47849978c1ea02b47848069014a03b4784806901ca04b47848069024a0374784806901aa6534784806932917f54d468079350a69f403c9a753b7a3c251fc80693b6a7034c949c05107a64a441a9a4d325269147b699291eca3c74c948f15377aa5e4dda9bad52f26e9402699090089f9f4c846a48fceab4354bc6ba559faa5e35daacec99d135a51b422592aaab3704549634e51a4963944949559986ee393aacbc99f2b2b045c941559393363e8cac5875b22d956468998c12ab1f556495e89acab1b4b4451c92ccab171ecc3da8fa2ab133ad47d25587932e4bac51191a6a7cf265c01f81ff27cd56164d0847b0276442aac1c377006a02e2ac0cc0503ea301aabfc261100555f6172803b057d3f16a3f93212a5e4c944cc8bf1226640a4607902d185240cc99a901f1f8a32d49b18cc921ee337c9b58cf326e6341c9ba8d1b26f234c49c08d431f7e4024a968d7721ce36149a38d971b4e478aabdc28505163e82abcc99b0102138c962557793461b4c4b2926aaaeb1b4c4cc55738b7a1ff2ab8d0850c5a06daab7c0c7018a464a89fc6d3227e1d045158720aadb1d0c34f556b90e6502493e55699f4e1dac8805533a7a654cc7d155679b4e36a48ae8d8f1b2555963b28fa6aac7367ca8a8da0aac340348f0901d248244d2aafd291140e4a32aaed5590575556e0ff80b8aab30b8417189acaaaf40dcaaac25b05b5554e040808322d955463c4954f909e2102aa6c0bb138e02faaa5c5790ade3f32aa4c9a108ba04c494755479b4222246cf8da1111a5454799927aaa8b01ec0ee81b6a397265c93d86a523963e9aaa1d49109fd550607b9540a2c300fc1bf9160a9ab138ca6a5541807e118c0ad553f8e4a1ca42f390b8aa7b48ac66f553ba456336aa9cd3251b3253649bf934923c654de7df93472a6b439ca9651efa5da28bc90c515b91ba105c4cf4f8d9f1a456aa99c99d12821d7c8b5500fa3c2403ca998ba12a6254ac8f755339fb647baa98d4c3171954be4d08d6f264e35c28f0cb53210a2d52992d32513414036806804123c154b67029034aa57409c9a655298bca16fc92e55279cce399405e552588e61122a91c5e90afe508aa90d241171d547e23992f4aa3b265c01984552a3703dc9255519808a00c495a5517997a3312a8ac8f311e23e9aa89c5e90afe3f32a7ad4f525ad54461b9836aaa1f1d748b5550d8bca17a47d151cbaa16472c8809268aa173dfc7bb8802aa1325944b892f6aa0f00cc95a5505a4be3cac92c54679efa519aa81c03100864ad2a80c475089153fe4cb88fd0c5a428a8abd157133953f611f94fb84ba4b3aa7cc037256953de75e833d1f4953d67be92d8a9e7182c30489aea9e3115494854ef8d4218cc34f54ed9d223e92a75c961297d53a62e28710a9cf0bb47d254e589ee131a7f5c9970d42189c7f58a1525d552060429480a9c7112c4d654e18d423e9aa6fd0f923b153764b285c50ff1536e6cc937f28de53666d38da9218236346c954d789be4b52a6ac081294d49567a58f4324a9534e6c98da2a9a3301438c8c06a99f49045de501b9622406aa66c17d01963ee2a65ccdb299332c466254c797661aec5da54c59b3e23cc6d04e4f817a393c05c54c3976605dc5da4f559eaa2662a5fd053225a41ac3b694bea983414c89654bf8b763e9aa5ec63525ae3dac34e54bb933e404c4f992a4a97320342dd87fea96f36046c954b58e363e9aa59d0f9262d52c603d81eb245d52be81590189e5b3f8c31f8f2ca95b2ecc35a8bb4a9572f6c5f150ef933218cc34e8f6921dd52a64cc863325e63da434e54a781ee06baa52c4d5098d528e602871b180d52867a48f432599527e0658fa4a93b03dc9554f5fa5de3d7c90c549ba24a3d3c8b65499a8f61fe2a4bc295051e3e82a4acbb30d5e2ed2a49c99f1b1e43049bc8d971b4e51baa48c96109fa267a7aac5bd0ffe3d54977546d880e51b2a47c8031e921fe2796cf2d0d39523659a8b33291703240678fa4a9134a2c7d1548783024a7aa42c667132d520e68d8d30a90301cc95b547f98da5124637547d88e64a029fbc04927ed51ee12f92cea8f33cbc7949254a8ef414c3ff4f31a4ea3cc493b54759b0a51ce6cb8da6a8e33f7c7d2546fa702478c7df93472056439c80c546d880a26b2a35c7151f4d)))) (q (q (ReplayFast.packedGroup 6 0x3d12af3c6cb128e24daaf2c499095a128c259899f2bca267cb0690670a3e57f44cd8499095a128c25995e71fea1d9cb0c92c7086210dc97a92a51d5e105c7d2903720f1579e4cd89410f5a579cb0980e51336203c4cd884f27a225047198e2b1c5e404c8428ebd1dc60f547d2916b0076506c8dd82bb1ffa3b249c38250a0274a9480984271d5e3e9401d8fd105760f847fe8e5704ae55349cb80a2abcf266c4a0899f0f5a3eb496384370cce4bd495295f31d5e105c47688ef1f4a3ec4a8a8827224a4b442d595f70e4a579c3a287250e523cfc2f88fa2abcf1cec82c55e5933a10349528437084e03bcb01507980760af2b0cc99f20ce147cafe899b0f5a12b425180e508e64bd47578fa52c324f44abe5619a44a2112b09c99b101e44929c3d387067d5836833851f2bfa266c3d68499095a128c2598f0d1e1258349e9875f1282584c8ba87872c3239f40998e790862265c83c851f20ce12cc25684992bfa5834251899b2c26586409989972be610c48ba878712821d7c7848f0d27a61eb4b0a961d2bc941e64cf94bb1d7a41e4407961b224a105c9e895e6ac3b266424c84b32559586e9718a2324e558663c38f7322ea266c4a0875f1e123c349e987ad2276267cb0c878722ea266c4a0875f1e123c343d68fad210a03bca99941b01ca5792b0cd2c71fae58544cc81072c2e435c483928f2782506c9395617933625043d688d511ae203caf2912525a211744cb80832be6197cafb87250e761d1482c56158da6258c49b5611abe6265aaf2c99b101e44949e895f12bcd44ee23993c1251e1174a0d899722d64214aba561392821d7c7848f0d27a61eb47d6883f25ce4c7cb098e7d086e57aab09d6131cee42143b7913b07aa52ea89dc99f1e123c34a99941b050644eab09cf091e1a4f4c9639613085e109c229845d2836265c8b595e51fa63a14aba899f0ee65842b09d2c70ede267cacd920513321b4ca18899727d6583ab08d03705b555d6963959b240a55d2b07c03f24955836833851f2bfa266c3d68499095a2674b06960f11023dd44cf884127a2213c22980ef255645fc205803b22dd583e4ce95fd13361eb424c84ad2c1e45d43c38f7308a603bc80892ab1d6a41e47438fd71cfa3e949e08fb108fa0fbc86e899f25b2239c47489151f4e209caeb9124ac1f2674833851f2bfa266c3d68499095a128c259884125ce4f4442784532c1e26742298e7720224aac75a8e871f4a00ec8b7560f850657c48ce960f07a24b1c21b95eaac1f4aac07395e6ac1b26740779606abaf4f449e4c03b22dd41e683395fd13361eb424c84ad09664b1c09989972be6197c22995f122b23a4c7d2803b22de4f444ca92132bda2474aa99604abcf579c8b7c28322dd581e7fa9010a55b03940ed9158a0cf17ac4ca52d3933a4b4ca2480ef2591580e96383ef25553a564cd875f12824492af8ceb51d724822afed5fd0bd62652afed5fd086a10dcaf880811f5a147c28a851b093212b425184b309623a54afe84352be2147c01d837f0f722654431924305ca0aea74ace9506fe1ee4b0187b91f5a419c956960720f24b1c0718e8b2792265a956cfa5255a3ad47578eb91d7a4ba495890132b625544aeb5603ac063e9475a8eb91d7a4ba495895b12aa2250423995d7133d582e4ce8247233958263b792e6ac0f267407391f89d2b1b2c369960313323e9419a833108d626b474a81d91cee06c2afed5f10102147c28a851b093212b425184b32bf9581639880ef2bed57f614195fca82321eca0855eb8ede57aa9e4d5a92791580e07292c71d0a06c2b00c0e92bff07fc0d755fdabfa265c099928e9d8b0dfca2355fdabfa17ac4ca4ed581de4b22a08c787282157ae3b892f4abd300ec907c37f2b7157f6afd95fd0d96483aafed5fd0e7206bc73c928eabfb4a3c92686d31332197c392874712461ee473e8e952b52476477381db21f257f4af495eb1da957a6af489ad1d923afc76282bb1c920b52afecfa51d5e3ae419b91790ffd57ee333928eabe71b2c398924cabef081c0d74ed585f60dfcafcc03b057557c6040851f0a2a146c24c84ad094612cc21884272be21174afc85eb132957e696380e5132e57e43dc92c7132e265489f8863248621141c090851daa0cec7718ee7254a57dc9444ed59daa464c4cb8ecb06623e94afa95f2abf33a54a1887470e7e47da74ac6cb0da626648fb81d91d2a06caafbd0f921f557d639c803b016d3b567648ed5135955d6aba9430abe7265c229899d11fe493432f90a3124e2474392804122d656a4a248ee72b4a3b148c955f188ba265c73b95f120f2114c4ce55f1835e465caf68994abdf24a484686650e4557b632f9090abd71ee49218863132957a63dc924310c62652af3c03b1f49543e4ce8fa327a6543aaf2c6cb0e624932af1c78725cd4ab673b8fa51d6a3af483c92acabc3041caea8998a0f339dc7eb89430d961ee4ae9893710e6267c902811520f226642e193c727a5577e3b687fcabbb1cfc9e355d392ca2584ae955db90e657664b08936abaf21ccae355d58e7e4f22ae9c99f2b362662ae8d0852529573e0848133258d573611d8fa0ab9717c484655c98bda2652ae3c961215624daae2c5e528a9570e4d194910f724992ae0c96324d556fe05c8e6d017556f65d98bb50306061c7d255bba6964d345e18bc12a42) (q (ReplayFast.packedGroup 6 0x246c48e95fd0a3e145428d8499095a128c25984b1128e250449f893b133a03bc80882432aa2267407791ff19f2114c9558ca91a4637b467391591dca3a4c7d2803b1fea3a4c7d2803b1dca114c077813303fe550496393dd1db23a647eb9079286226b44cf92d71f321cec4818f8c9feb265ca1887471fea39f46d795dd13322fc48fb8d0f206e45bc764837d2b3957964cd837f01024b027fad2c72aea3f5c4cf92dd25ae1dcc23e8283206e45bc9e890129f1b3eec4d7552b895a12cca9586cb1dc63e344cb552b9e123c1457f8da12bfa348c28f8d391836145428d84a31bda12cc5e484b119ce12642568bdb24a254acafe851f0a2a146c24c84ad094612cc25889231252348c6738ff501025804af289969feb1b4c4cc92ad17e237b44cd8cf92aa232a41419037283645646878daf1d920454acd8473026610c44cb960d108a4f4415d82c12c3a00ec7fa9617206e3e9412d92a305b63adc1ac82c110a62112a95cf8d132e2e34a1894252a561c8cad5961f0f5a554449b8ca92c460204af2562399f2588c77394310e8e39dc0d2873f25053b9e7738139174236bcaee8961267a26645f88d8f2266343c65e922b2a69588eb0f87ad2aa2465c3a381af036639dc39f899923ee077caac82832835584e42091752c2558864cd837f257d3b8e7848f051dc5587e4cd80812bc93e3609980e90f723b9a88fc741243141e690293c69dcf574c49b4e49a7a22102af2c37f065e4b047fa82472c37586c4ce560d90c62652764d31d17423f6c141922b197a44cc9288bdb15fe368469c8c1b1792267c6c690670ee63b2442293cf171a56ac99e93972a6b409c99c935126aa3f1c9ae936321ee4dac990924117822f545f38bfd1826309c90e901f196a332466f8cf31a0e346c6988d432012567c9bb9379299e44d45e9902917ca4ccc5fc91eb181e4cac61193b120624ecc81093b9196254bc8f48cdb19e2340c9da8d2d1a7e43d4ad08d871b06365c6c98da71b46478c8039107246a3efca9a4ec985063b2421b9178a0cf267c96f8a2725b957f628f851b093212b425995fd20ce5834af28e49124e1b2c3698923123a42e44cc92ad13361eb4aa88283206e506c8ac8ee703b241e4218842723264b1cacd8ebf1fae267c88f82daa0f3266c14192ad206e1eb4af88fa500760af48b78ff527a2203c892541b81de42144ce92e324fa3fd4a0d92089d934b1cacd8fd7020e267c96b92dd206e241c3b991789c93419c72494310e8626527a5c7431329585e4ce894110e6586ab0cd2ad133139264cb8133007e11749ee561381c600fc81b82bc9e7f218c4ca55e5ac1a419cafe899b0f5a126425684b32bca24644938f3f01de2674b0995fd20ce5834af28927096612b424c89191e7e3924af29067124e50c43a189949c93265c22e8e491d6a266c42793d101ca3e9401d916e9c9357f44cd884f1c92579443984b3095a1264afe90672c1a24644938f3f1cee0a0cb0c4e49abfa266c42793d1093212b4141919cac27222cb094f3f93361eb479f8e49086210ec33387232be61ce40d78083101e4b34968958d27a2222c7fa919c9c933cfc4cd87ad258e55d44cf8a4d133a114c4cd92c925563ad47fa8e8711d2239c7d28fb11f4e209c96885a90106168c0d7942522bd3cfe4cb81332c1e080c92655e5a72e0a0c83395fd1336145428d8499095a12ccaf28e771cfa55d44cf8f3f27a2213c428884b1c92267c73b90672bfa145428d849909661b2c369915913323b9c74281d9206e585c01d8fa51d6a3abc8c395f1135a109c7a5561793365074ad2899d1fea585a724d4312bc257cc8ac8e491dce3ae47648fa505f626b40ec873f1331392639f87450e7626648728e4913393cfe25984ad0a3e419caf28e771cfa55d44cf8fd72c1a57f44cd87ad0932210479f86dd0d961b4c48e90b9284a2664792811120f21c9482586950e721cdc3508905035e3e3404192cc9e7f419c32f92131329583e4cb845d2c1d4e5e4cb8133007e11749ee5387aa2a496e7d88fa49c93114cb0ed41d007648c2af0ce771d0a57848ac4f4b9d7e0b6a83cc743132946ee4cf82d505b211f43b992d8abcb419cafe899b0f5a145428d8499095a128c25995e523764b1c218896120f2419c25684b323764b1caf995e512c210c4afe899b0f5a145428d849927a2213c428884b22b257c47738f4b0da62664b0e81d91f4a00ec15d8ec905f626b283cd0790a3e57f44cd87ad20ce211498f8841095a12cc96381392be6199c21b84312c1a1b4c48e90b92c3a5544792903720260b547578fa51c920af44ca8ff50e8657b4433912520961cdc3508f8ca0f324dca188941127e1d1c39f95a9133a4aac7a591f71dce10647dd89ac9e9724dca18894112761d1439d92ab11c226ba8ddd5e52c1a419c28f95fd12c2266c3d680ef01d203944ce880f128224dc36e90b9284a55448dd84271e961eb4aa888d711aa57c47d28fb120f250227a5d1251fea40dc15e89c3058146ee4cd87ad2aa2267446b88d5101e42148dd899b0f5a26744a088d711aa42147d8940920f2210489294a122e63c8479288931e9649d438e925aa3773e9475a8eaf1d72404c9e882c1057e506c020927524f61c748bc883f1e4a41e49298f3328113b8e39894250e45404e8bc8844a0f31eb44ca93f920b2219c3a4883f1e4a) (ReplayFast.packedGroup 6 0x126428d85150a3e57f4aa095ef2b9617ac4ca55cbab96267422991f90d961b4cb0c9625133203bc80892ab22b2090c20c841b03b23e944d6803b06fa0be406692bd05764c7c90651f9ab96267422991f901de26728fcd011255647e4121840d083e266c7d2899f1f62239c47088e911ca3e9c926961f2bee020c4e3920728621cdc39787452476416496955cb9f5a24a4ae595e0abdf1ee425884ad0932147cafe95412bde4c3c4cf8e792c4e249c9cb899708ba11cc86b5627896212cc25184ad0932147cafe95412c4e57bc98795e5227617ac4ca5233a44648ca89dc99f1cee39e414194bb1d1a571c7d2913b289255f49e88f3f108944ee141913aa61f4c3c3d6899b06fe0204960530f91ae23549878994a46748cc7d24ec9a7a22112987c96110c603a44cb85eb0e86197c9fc930f1d913d2eacf8d84abdf57bc2f58994abdf2bfcad596272a8257f428a851b0a3e12c424c84ad094612ccaf78927124624a47a586cb22b21b4c4cc81d903be5864af295751cfa10c421d84371fea36bcafc86d313324c745d0957502662e3499e8e7d0cbe1b2c899925117e22f6cb0c934b269a32a4af28d231a72306c6f68bc919ce235446b88dd22ba32f491595350e6e57b44ca5535aa6a40dca248ee522f21c9475595f71f4a575caa95535908a4f448b7803b1f4a09047558cf9080636346879534abf3267c952840f2b8e26b47d2837d05f257e27a5c99703fe481aaf7d24d232e481ca188743132955d632f9575133e235446b95ef1e961c92764c84524023b22af7c6cb0e3a57dc39787370102266c82e9201261f2414987561f8e621cd4903c9970266583ab13d5fd093212c4b1392072bca03bc0749085133a265c47e916b212a587a903d2070f5a266c1bf808125813b9639d905cabc326747d687ad1336578477295ef01025812b03c73311f249c2903d2072c0e12c424c851f2bfa3eb498c96070a3e589c25884a3095a1264afe962509663b644a1894127aa57dc9264ed99e0a24dc76c9449249a58a4af989970266574ab14d6032bed4c667d1878926322102b13c4b1094612b424c851f2bfa5504b129607240e249449096271f5a1e247d196292c4254aab14ce772c5221cc4cf94bb08e63a34ae392f51f4a09847d895150b721ff47a7925cac5303bc4ce5627ac0e147c49284b1093257f498c8840a40f581c25884990a3e57f498c9140ac0f12c424c95fd2632147c2f78fad0be23e8c3c384b1094612b424c95fd2c0e572cb1295410966211c903887b110226744cf840d2c4e39dca5d5627ac4254aa903d2e7240e1dbc7eb8e771cfa1fcc3fa899f2b36481490c5625924e1b4c494899926323b9c2f8960721721e1c97392070ede04544cf5319909e4f5498c4ee7a2822104b11c7892171587ea2495ceab3b02048bb55e592825792764d3d1133602049604f8d93da4b027ccd5152812267c08a94baa0f311ec9e04e99933e11d497a5611933e11d495255c7882a23744cf541b8be217bc7d155e193360914ae75621924e197c98a8994ac07020404193caa6334f4442792c09dc717c47715613a10a49a2aa0d541124e12b4b098e7901de2674439899f272e265c22e847321ad584eb099541124e4ea44ca50d785064a3a9cbc65f262a2652b09d5412c2619b449393151329584eaa08499095a12ccb0992c71fae249c49289190bde4e5c141899f10e626748088453048e5124947899b08fa435c92693191e6a1fbc9685613a0ca4f4c4cf899d08a6584c21b9602ac274c9c9e993c113394c662f78fcb263257da9cbd2c7240a55d439389970406583aae8c6a920955506aa085eb132958363698965126d481eaf5876f2175581e2f88fad0bde3e8ca2495cf0ebe1d6c4ce960701ce26742298283206e481c8ce5541aa825834ae8552b932e04cc0ff960eaa8355047d6851f2a564234afe85150a36126425684a3096612c49cb84b1093257f4ae795411f5a147ca95908d2c2639dcaa08fad0a3e54ac84695fd0932128c25984b12c425784077899d2c361d7c3b390b91f4650c43a3873f23b243e492e87d7108245d481b941aac27265c07580ed133a4b8c3b3845d2c264f441419446a72f4e5caf991591db257847fa92c72aea3f5c4cf95d32b8e4b743b790b89feb39f4218843b1fea270c81b82bc9db33eb484695cf272e57cc4279141217224dcae984310cce4b2439187672aa657daae7c99b257e27249614ff5a58e10c421b82c11fa246847d289991d5a585497a55e1893212b425184b32c32578449b8ff50e6203943918667258d57467d6952b211a550424c84ad094612cca2495d12c3224dc7fa95cf2c2a26640838ed9258e04ccb0855d18a3e3eb4a95908d2486512442293d1107e45d4aa095d10a3e3eb4a95908d2a82490ca24884527a2586c22982431f4a00ec8b755d1932e04cc01f845d24463e9491992952ba203ac9714ed981c6039cb0d8996ab9f267c07295cf2be6265a7fad2ad01ca26648ac89631d0a3a4c9528437258d586636586d32c315506afe8499095a12cc258891d2a8257944a38941133a03bc8ac8ff50cbe484c4ca4ff5932e04cc22a81ff258e4aac7288e851fe9550624c84b12bfa57944a0899d01de40427faceb71f493b964ce899702661154075909f258e3a1c7d28e5104064932a95d5fd093212c4af2952b122a))) (q (ReplayFast.packedGroup 6 0x5052b36c94724c959ae4b292649d9f3b3c4d65669876e0ee47d056678d96498ab32c9a322fa4982b31c9411345598607b8996acbf0ed44cf565d9342413cb2dc453252159661db94faacaf350c804565589fa499ab29d0451f463dcc401564dac9a2672b28c7a70b8241aa9f4d3e929f5593e3d289a2ac9b502431592e2ac97556416050339e663cac34f564987620ecc7d053978b4a4e5a9b3d32126e9590e50087bd2c8648944225631a2ba267ab1cd01d202a44d4a618ba0ac8712bc24b96432c72265c4e78e6d27a201ecaeb535b88ba5564af7563dac7a489c4cd4ec98f7a3e8475088631d920ae2addc863108939967328e690365494603d91faa04b34b4843d5a11a7e43d2b1cd6431402125c25789952c72273c0a687bd1cda01ec05b93d110c62112b1cc4af092e128432f9639140212bc24b84a10f7a197c2588ddb210e2e344ca9025197a494460d8bdb17922bfc590901b2b762f545f3934b2672533c5e98be317fe486c613921d2b024d449ab8fc7203e4d6c4ca95670f7a33a46f68d392c7e1d043908b1100f65584b1881b3205e348c0ee8c0f17de308c8149031266640848f58cb719663324662935f2a7a33cc9b3964910c620fa812cbf124a2306c5ed8bc915fe2c8480d95bb17aa2f9c9a59339299e2f4c5f18bff2436309c90e958126a24d5c7e3901f26b637b46918863108a409467c8d0f1b5e40cab1cce712c6159266bd87bd19d259246bd87bd19d21e24b1c5649ac661e1cb1ccdaf195248ac9958cdb276233c46828d091a3a4db469893211a864dd4804959f1b0a54b4ad090f52c7234fa8cbd6330e4140ce65e8d7b15fe559cac0925117b633a469c9243195248ac65a8b1126c63324ab090f7205e4dac607932118464dd48189021196240cab02c8ed1b41421e50087bd210e48944225445a88a2662b23ce711cea06ca736ce6d1ce606caa70c6a529c1421e4d0865f0a2a146c500807b2c861ef425784a1092e58c484396472c0a465c8488994ac0b28043de924308a658d48ba8497095e128403d96050a2a146c9e8964301de06cc0f981eb23f600d47318fa1047a55641605087a44a58d4921917500f658144d0845327a2421ab23c863132958ce36886cf1f45421ea0e82b9016e0f440d081fb210e5562812cdaf24a22c4481256319cea39acb1856059ce6399cb18c1b3232e58c299ac7d90fb645aa7b5cf6b1f4d40ce6bd8cbd2a7a48ac6628cf319b6341c6788d1b1a0634c468b8d431a5a402469f959f21ea3614ad0952ca04b28043de924319522f6c2578bc915fe559c81295bb17aa2f9c5fe90272672533c5e98be32436309cac08bf9181e308c819901f196a4d449aa933526ba40c48108cb119964d7cb1e960519f60c646878303060a58d48ba93d12c8633a42508ded1a7212c46ed8b212ac240a499991eb23d23384679936726d64c84b194ee5a1f217147725633995232f4915932b19b64ec46788d051a12347468b8d311a5a350c69f900921ea567cad093771b0e54b4a9c80ef1b023e846be803507ba0ae2b1ecd23067a3492ab3ce3d1c765232b02cd0f14021ef49218ca9204e2bfcac08bdb19d212bc5e48d39204a56ec99c94cf17aa2f4c5f38be317fa486c5fc8c27181e4874611901f206232d48108cb11996581465e8a011a721ef492184af06060c14b1a91752c8612842588ddb245632a4ac08bdb1792409c57f90252672533c5e98be317f2303c6119031204232c46628d0f19d256ec5ea8be717fa486c613921d203e32d49a893551f8e4d74665935f21ee4dac990937727a237b466d8cf11a06345c6968d3f21ea56846c3952d01de091ca9c8fa11b0235f41ee8035057154b64ce8d7b1b0236649bf93811f7e54b487393472ace478ab21c4af092e590cb1e9633132e2664b14865f2c7d59163a08994ac87125c2578e3d1c6a45948ac5641929e49c2b1fd1970e4a28d4391563d8bd62652b1dd0c121fe267ab1ccd2d1a1e345a9dcd3b92a5d58de32f873f0e5158d63de883eac6701ec257849703fe06bab17c9a108ba58bab18c7250e461d1c51a9286a28b1e248a2562f8cda4a3ab16cd7d1b014bbe9778a2525e158ae4cf840b021e52eaa95d5c915fe56aab10ceb91f4958a60d78e6f03694f564cc8bef24523b665fc8c0ea6334d746139363243a43dc80f936b196a4c84664937519be4de467993811a0e3efc68d952d1a62439c6a193472012478ca3ad59f28e9536e6cb94daac0b567c8048d431a62346c683953d19e5425e01c817502b545368a69097135945960ed9164abaf00fc0ff80b69dcb4bf40ee8998aa6b0bfc26c84c69d634bd475892a4a8430dcc0509420abf32674314916a9feb1a84319869caaeb268c27b819325fd3cfe6f7905b1bd944ee4cc95051ebe429285ad0b51331435e3db87bb1f454e5e3dd85c324b9589e181930f847609fca7d55e1806a0ae2969cfa3217217bc39056258bd6589291dce7d1c8604faa71c45129c5486e60a921b17de2fe2b0fc84f0f5a55448a08fa2a41b267c439940925ad58963dc88632485436e86d8994a33725848cd554f8f5a553ab0cc23b058547e6a6894a31f4d572e074815aa22f081c84851c79b3e36848e39116a14f098485355ef857a27b415d55d9a0ca5762aa0c45322dd5876229961c9ca7394c72b80b6abfb12c425984a3095a) (q (ReplayFast.packedGroup 6 0x266c4a09614a5bf4a0cb758747132a18ec34e886329724b7ab76d0532d2a16f483556eba5064a243a3899521f2218ca869505297d57664ce901108a63b22b74c9a108ba51f44cf89612dd2250443995e72c2a26640ff80f12bb15ba64ce80f3202157660ed81b49d933a34958568da1f24a22b6bc9a11d4a3a9cb6b903721aa0b5c16c968d133e4c7c4d0849f096238cc71690570f7a0c0c7508ea71d523ebc76484292856267c4d0899b241242e492185ef2bb2250480896e7923a490c842904d28355b964cb899b109e267c4b0894110e623f48bb876701064494406905325be15dc93d91a70c5a4214afb4ec9896238cc3de830313363aa47d78e312cba26744a096b8a317170492c4f23a97e2652b5cd0b92bb55a364cf8961263e5a04b7089a1096238cc71690570f7a0c0c4cd8ea71d5238c4b46931f134238cc71690570f7a0c0c7508ea708525ae2b46d2912cba117c22e899d132e2504330968d1e463c9441f568da39a5a34a5f8994ad1b265c3308f111e2a1a942b78f5d234e1c74aed56b9933648244278789108d5b5eb6b899d09624f0c4cf89a108a612c47548ea725025a04a158faf2d7217c44ca8e331c5a415c3de830313365544b708ea71c625a348c58ec8adc71b4cb5b56b9a1724c544ca568d92c23ecc25584b90f7a218c2bf968d239a5a5478a86a51eba1a6c3a396b8adb715fcb4656b99fae4a0c734914ea5bf1a94a7094090eda4b7aa8fd51f133d472e4cb845f08a6472c350927aa99f11744cb56d78606266c4a089a1095612c43de8ea51d4e3aa47d796d7283617bc2f886db2bb2267ca3e847308ba4bd4a678996adaf38cc71690570606266c4a089a109621ef47538faf1c625b5cb5c90b90d965544b6c899708ba265401f8ec8ad733a9c3de84b10606266c4a096d71332268424f84b92bb6267ca3e96b908ba265cb6d82070e455b6eaf991daa99f3f5c88a56d99332127c25c81dd00f606ccb638994adaf1b4caed899f2d6e44a2b70c9a1095612c4181899b1d4a3a9c7548faf2dc24d344d084b11d523a9c9fe8ea51c6638b482b830313361ef425c849f09565b5cb6c845d171a409c9bb8bc917aa4d3c229899d1282265c6bd845f19522bfc6d78ce91e7e489c6878cf91a7248acb69847b18362584439915d2216579cb0a8bdb17e244cc5f3935517fa3f1c6098cbd26ba309c9b1921d21ee56849b58cc926ce337c6798d071a3634c4b2b8f4b26f6533c4318994a99f2114ad594cf17a62f8c5fc8c0f184640c46588cc519b633c46818d171a5a421c6c08d991b4e478c8838fbf295e439c91a90071b46364c6c68117080623748e192731fa61f240ee81db0ffe40dc87c96db21a15b864cc96e1133212c49fe89a10f7a5b8c25893fd134221cc229899cadc758544a0845313395b864cf8e9922363f5c4cb96e1222a506c89f8994adc312c44d093fd08a62672b6fd03721a15b764cf81171d315b6e0b491d8adb358944ca56d78bd62652b6ac1df03b226b2945c63d25155b4e4cf847f20e94d366188207185d4dde9bb934d2da22ea29a6d34d17815b465d98bb513c22e82b67d2692d9b29348b553f5933a03dc9fa56cba35e250496056c98c1a184c7d356c78cbe445ab62d68122153a5e0d78e970361566e0c783b92b355b0e04081ff035e5b064f181aca53b265c02081ff25395afe1b98e48ad7b1714a8256bb86d60de41b789acad7319b489456b78e7e19b439056b59d563abc95d56b39d7a3adc95d5075933e13dc83a56b18be21c92a30c78928c15abe4d1903b28b151f61da947cad5b26749718a3b24f9448689089a2ad57178c2f38fa2ad531fe452187faad4f3e948b2807f1ccb39b4b238e6525f95a965c79339132e2ef45df94c317424cf2b51cfc925cd5a869138d2cad3f4524ac350bd902242f2b4ec9970d4218a493b569b836a58a47479036a21b267c4a0910cad33160c4ca5697810206bab4ad0531f4e1db440156938b020b42b48c58105a95a3e1ba89acad1b1d2c7f15565933a2504a04956b2c2e18a4ab2568b836a272c0db56898f72218c41f5687980a07c4603535393364aec4e592bea6af4d5c9a98c05180e2ff45f889e917dd5a1642787ad10913e468b58f9124fd40868d789412ae9567e4d19263146e499aaaed1932ab94c86990959e9f9f3f3cacf53759f9e4dd2818d03120413f6e7ed8bc0a6ef4d345e1559fab3e4dda80bd59f1b0d4d0e87a8d291a8154bea97947f201a47849a1501fa03e51fc80b8cbaad07407c65b55a1a03e32d287ad0f52b4140266a29008ad0311f44d0567f92e213f44cc51bba11646eab26cf132c994fa671893e8a64b3c34992556baad62672aa1d5430a0154cea99899ca97b52f44cf54fd851e0bf4a7e55e78f5a579a83cd07913414f8e4cd84e327c557968d795e4a477059491d55c389ee570aacbc96513322584a489596aa471984a91567d8ae615d4aad8996a237446c4d0567b8d9216949ec567993462504439892ca7834f044d053db851a4f6aa06c9a105125032905c99f09ee482a7eace291fa959de8d784e8acb30a44b2c5627877a589aae2c7bb2b8950463e29410ab1b56344cd5675933e3ab475d83f8a7874f0c4d05001810640027fed4491ff9533ea679339a6964ce29cbc6c5272d47be8f78998ace713dc4cc567192c2499ab37c99d1282) (ReplayFast.packedGroup 6 0x3d40d85681933e266431f94f5120a240c78a8f1911c65024473899d13421b4c4d183a92d02265c22a84d529395a064d0899d1efa3e047c296812e2a26844ce84530cc2268c1d48f811f0a5ac44d0899d08a6268c4d0899d0752135495882470f42266ab58ca352d621cdc39784d5135e4ac4123899b10964492b8ac453134626844ce83a909aa4aac95880ef2e2a1b3c86b57159342268cb8a86cf22ea49249739712ae2b26841d4928f0cce28d4b1992e7048e266c892882f2e2a4162b8bc99b109e4492b8ac72f0e495c4e7d58fa2aa471e24a91571188ba4a32b87d43524a55c36041808125a15c2e82987e90fe2541286ed0dd147e4b5ab84d08501ee45aab83c1390276415a9a0c1350266415a806c6292385513e4cc874b289d51fe4d183b52ae95a3e1b6968ea3c340c46078c22a57f421c6c04e739ce63e92b82d70524d539c69748e71257d43d69a690f523c251fc80693411a8140c69a69030aa5f4d34a9751eba69a47aa90ed34d24394d669a693589f8f4d347e353afa69a4ebab82ca3324cd5c0e8d79266ae030dfc4cd56ff899e4b52b7ec66926295bee4d083b5251d4c669a68be926ae2ff47e394ab26315be64d083a32def11549474e619cba39848ec5475822e100a9b2ccb119965bd49af8cf326ca341c9b58d1b26ce34c49bc965728ea4dcab7acccb2a795bce4d187b924d55bc64ce80f508164aaaa55cc13243648a4a5556eb9dba3b6c95550fd89c606ba745d1af128606baae3d5c722b63e92993d327134152a622f8453238547c6b728a4d23e143be4cc90ef143a52a2823cbb30d822ed283bd133181d52be6bd8d809e7f268432f94cf2855392622f845324d14e1e8ad93869ed73cc47b59276add320347a18800adb3134496a56e58fa61f4493451f18fa61f448b552d9933e4b6452692e0adcf1b0caea504d8e9618fc38850119b4636948ae8d7d27753c766688cd31e3a539a9fac9412bb5440e4d0947d13b644a2773cee70db6506aab2c69f0d3a5a6423e82d0ad8f4bacb70ca1524ed4d3e3978737135d3c8e9e8884f288d4c8e7909586adaf1a8c353905caddf3edc7d34ea793423a9c25896ef133e51f422e89972252199c9e1899d1d5212ac752951f1fae3ebcb6b93231e455b5e65e922b2dae5a64b778d8f0962267c9e18ea91d4a12ac4d0951f1fae3a9ca3e845f08ba11cc9539129132e199c9a7899d2dc2127c25c8e331c5a415c3de83031f5e4454a0d8995133626744a088630e8655b4b6388450d461a9435395650106440c3eb93f5035d510636594409e47506caf953f5aa2a584a9c3d5c7270d55964cd905310c6250482a92d110a2212c3b290a129723e9a928ce6d24a14d3eb70899724820c0c4cd899d12822e346bd94c50c525a7447986a124d2470c34f876710fa32a49a78731132d4d3e5ed873f269d5bbeb6b96992dc22684258830313363a847538ea912c25bbc7898f172aca18d478b8f1313424a04a3e942b2d0248348e693f5132d5bbeb6b89a1096238cc71690570f7a0c0c4cd8ea11d4e3aa47d796ef08ba4fd49408941059a5ae47919208addf5b5c4d0849f096238cc71690570f7a0c0c4cd8ea11d4e3aa47d789970cbe5bbc4a0893b127e24744ce901108a64214940904d059a4824b73886110b6506caa787950f2e49ec8f886a3135d5bbe1818e331c5a415c3de89970cbe3a9c75096ef2dae12c47549281059a48244cd884f1342127c25c947d2d025b9480890852db23ebcb74941b2a9d559622f845308ba55944cb4f238be25542b6cc99713361e543c88797224a49ec3529052add33c1c85c904caddf26843de8faf08a62674b778f072d715bbe4d08453133a45744398d7b08be5bbc5ed89970cbe49045c696e912c248ac65e849f09721ef4181899b1d4a3a9cb6c86a52aca3ecc81b8f232d0211cc6c696e5195258549a74f23a2f23c8ab6cc8732dde265c32f96e912c25b5cb4c96e11c6638b482b87bd0606266c7508ea71f5e412cb0a941b2d7224dcb6c95510e3a40dcac380411e42392415f534fa69a5b845d08fdb09722f245ea934f204e2ea45de8bd317d24d5c5f18bff24364d646d784b11c6638b482b87bd19d23cfc181899b244e343c67c8d391f5e26645f8913317f2303c614921d203e4d8c87b936b26ce4de4ad08cc919be33cc6838d1b1a62595c7a58d971b4e478c8838fbf295e439c91a90071b46364c6c090871a5a345c6818cf119b633146589031205a40a4a0d913515fe56ac99e56ef932e197cb6b96e10956127c25c84b10f7a0c0c7508ea71d523ebcb77899720ee266c82389612d322684940947d1d165a041669209109e5b9487e90110d4a06a434d8fd72dd55bbe4cd89611342114c4ce88732bcd3a2eb4c928128565a0439f8fe2add32684255849f09721ef4181899b1d423aa47d795d910e625047da89612d72579cb0a8f071332076c8ac8e832dd55b5eb7089a10956127c25c84b10f7a0c0c4cd8ea11d4a3a9c7548faf2dae5ba44cb91cb0cbe3a2c4d095d910e6266c4a096149d1726640ed89a12bb221cc4b08e8b1336579c8ac51cb933e547c2398e87254d4b7e05980b505713a2e4cd89a12bb22504b748fb5210a3a2c741951f12c221cc96f961525064a243a3899521f2218ca5c91cb28f252fa96fc87312c2265c4d0899b250251f4b4092df10e6))))) (q (q (q (ReplayFast.packedGroup 6 0x601e140968f2ab20afab25c2812c95601610096d8b007532cbd35801933a135407b84632c924b22998d33123d55ffe4ce84632f2d5ff69bc8f4b28e751cc9b957fb883a107c7d257f98ece2504a4d57f79b3e507c6d057f58d4218a493d549f818a527abf9c5bb20d55fc601a92b4afdf08141c296d8a8c315eca304ed5933a135476a57edad563f62bf5c1fb1f715fa67d197e78b8259ea7ecc743242628c439250f3a1e63f629d7d3af24564ec2bcbd79713394b561bc92d4afcb13bcbf1c4cd25f55f8699593b0afbf3c4482985bb21f55f761bb82b8a3cf479c4ce56679346251cb3357db815e02b415c50ed93460bfc87657d98e8a49b299fd33f244e4ee2bebc95724cd5f560ef81d92d1e5e6a958d2b113395f4e82197d1a1f25aa27aecfed1f4e15f47ae57cf837a06cabe6c74725055f2e3b6912caae72034ab957bd97425ef2be4d0292665532e65e8ca92456532abe3d3fb2daa46cabe2c2070e555ef699d97bcaf873cdc7d157c1a3da54dabdfd16525114fd63d293f4af7b44d4a90939caa7732f46598cc52a755eee434926caf7307648d95773820e5dcabdbc76722d95d764ce87652eb95ed62be8fa6af671abc35a8fa6ab3703a4acd57b1a92213dc93357af8afe3e8abd6cc052eca301abd5c86310915ea607492c69e573cac7998698a8b3268c17f9458a3cf03dc9b256399e5a3e9ab91d68f135a0b04760836a9d9f17144b696a8a023267c6c68d9320214d1e9a390e69d8f0ae415e8ec71d9d52be23c9558a927268c26484ef25f54d968d7894125915dae1038722aed35da4bb59364a6335da4bb59318a8df5dac80b946f292652ba9ced39d2e4658e287ad769273a5c8c87a552faed25c8c9ce952eaa5b5daca964fc5aed25dac7e25539aed654e2ab0d39d2e4655829b9d76b26e54ec6bb493b0a69b4e74b91934d23cd4cbeb91939d265d4da6bb49368a1ef5da487b51ddae46477299bd7692e464e749a69336a75f5c8c9ce93aea65b5c8c9ce932ca67f5da49ce9723269a4cfa99dd72326754cc6b91939d2661568eb91939d2b454056b91939d20294076b91901ca0375c8c80d5135a73a44d2994d39d2e464ca29a8d39d26a1403e9ce900f17ae2fb29dbd769273a5c8c9a693b69f7f5dac7df50e7aed6439abd3d76919e15e969ce8bd4af474e745e957a1aed233cabcfcfd70d395e768d784d524c55e6e1608fd11d76459297bc9a325ee279c9305799933e18d446d90dcac975a3cb25546b8e2651aabcbc0f709aa4b22bcac107258d5e4e1bb9446aa6f5dac9a49536af2344cc5f7578f9d1e06d2a0fd5c71f6654528dcc999021e26640ed91b9283e4a227e4c99b133a1d9cbc68fa31f923cdca0b578d9eb23d6c8b5578b98222f6c81457899d165e1e4a0808113355e16a709220a05b40b481857839fae1a52bc0ceb725895dfe4d189432ccd5df6231924aaef703bc87e57799d7a3a4c7d25777a06e5072bbace8f036d5c5e3b39716aee7038c96357718afe1a7abb7c463056d5db607b90fcaed75dac4cf8ded12de37babb5cded2cfe37babb4cce70f7a33a2bb3cbff2435468e26989a3235e468c5289264aecb07d40f88fa4a73b2f249578bcaae9b268422e93fcab2326645f88bfd2b215a064d184d305fe4982957c6d5032a2662958d2b113a64abab51d165245d4afe69692be9efb1d0ca9f57638e862652801c2070e495d3e01e82e52bdd5d863a38724aeaf00f48b74f81abee1c927a0d737133e3d04b9b8f81133e3c6478a8f1b2eae5d84ba7899b0f4244944149694a73f20ec4189124ae833d2c6cb574f93425d3c4d1899f2e821db4833575793423e04ba789a32e6e267c36386cf2eae5d043b69066aeaf266c78c97570b624e7c80157619f025d844cd97631efa5a8c78c899f1e2a5d8c7c088df1efa238cb9b9761237e266cb408f1b0f42449442896952e9a20ac82e85cb273a4004372866b0e761c92b51d6a31f455d8e4cf876d20cd5d864d0974f1346267cba0876d20cd5d0678c8f152812239c4ce84532e81400e78c876d0f42400aaf0c37f2bc15d7e373973eaebb267446c9272aeb70dfcba25429826a50a2ba7c99f2e9e267446c876d20cd5d668c79742aeaf46fc79b9000ae9f5d3c22989a09e831db47a05755a6565d4e99991eaaea3476caa0574f933e5d3c3b69066aa833e9401d9540ae9f1ee4933899f1e323c54a0488e72e9e5d2c1d489a0ae9f1ee4b408f192e6e3df47c091bf1e6e1b2c80085b1273e5d363fe870120055d2e4ce824709a64ac2ba4c2832ab226b423582daae8f091c160574580760b0aba1d1651f4a01fc0db4f83933a2364b0d4f799ef23e0c833574189a6091c1d492b0ae7f2f6c8998be31db15cf626a81b4ae7703dcb9a573987521354a4e57379ef63e14833573583fe5512b99c99f0eda419c7c2912cae631ff452487faae5f117c946572d93420ea428f940cae573e8c86b92e6a00744b480187fcae5311ec14182d0ae4f03bc98e5725a2ca46caad5d5ab2e472bf4ae48afeae432f945fc90769f033ddc7c09066ae3f213c7e49304ae3b568466450ed89a60ea487689e725ed578e3db95e2a073117c81c549d933a1154a4e571b8e8a24149364f419e823cec3fe571981ee5b0ab89c6c70d923e8ab40c99f2d021db483356b1a06e07acaac51bf933646fc52292d0ae2b) (q (ReplayFast.packedGroup 6 0x49945289262b22b1c8c50f8728b227303c90e5911833e069c84158d5ab426352c83d5ab320d643e01f837701756436b238fa4b21711f44d0590999be5e82914d753245262e2c83d33930a9583e4cb81ff2c1d4b5e90c92f31e8e4b5ac82d4a32b02613ac28cd7b2f4a346c9b7936730a1517e2e287feb0c732f49159862a9eb1b4c937501f851e407a8f3c94123cd546e0ff951aa5af4b5ca7a945f1f4d640e14d83ab252147e68fc8fb12f5940d61448f3ea5ab137c96a5309932a2c849844fbf9f7e40d2c32cd311a064dd468b937930c964066ed92f709aa61f2c7fc1932a6961be816986f265d462e3a18669285a5aac8c55827807e609ac7ed429252163ee40685a32b1963e66969008b0ef1d0cc3b58f7a63e5a12c7ad683199163ce7a990dab1e334bc80458efa0ae4bdac60c84f31815bfe10496fe9fc71cfc335857f1fc55226a1694889ef73dec7d350cb92c2416c86558e39a2e34c4c7158eda812504c96b561592825852acdc1332b355daebb581aeb1d7067483058e9ab6e3e92c73c2892f2563962f58994b1c74dd469698e2a03346bc4a09260a05740ac80c58e3a01261f2c70d5c92b754f569ea9814b1bf2cd4b648b32b1bb1aac35689aeb1b7516450490cab1b328249304ecd9d9a26b2c6bd01b2679635666498d399be5e92c68cd0f2765633e82b905ea1970bfc865510191b64402c2dccc919be5e849b5985ab19b00fc1bb80b8b197136404081b2b1932cd4a1a8b32b18f415c1b557e389da5f8ac32d3731a5a61946d3585b998a5e94c268d1b30b563166c18d931b52478c8838fbf206a4ec48038da31b4a4304c61cd7b277563069fa8ee70f0e1dbc992561590e65852c2fcbdb17c640bcc2f58bf9a3a34c2a8bd517309962f64b597bab1772ecc0c28bb4b0eb364cc3a58b997b64cb4ba997912b4562de4068800b16b5b5417c9840ad635ac40f49558b09f613c5d958b39b3e4e1c6d058b197665ecc5da58519a066142a6bd0172a5a365c8608da726fe535a9b4c62b2571407e18394faa6b34d6480f4fc79f8e407a9aed35926b9408e7e3935c9f7f3efc811502b9f7e40aabd0d7a126d162bebd08d08af4b5e846834fdb9fb65e929bbd3772f494876614921caf472efcbd15319a01e4c62828c45f20a15ae63dc96b8b15b081c05e57b7af6e266abfad7f5132d5fe6bfc899aafcb5f944d158ab90c626528f8d1f1133951f6a3e89a0a88317aca20564d9e2e59329f4ce2d27d14c967849324aa87550c4d158a9a64e2212c53d1750f155e2e95786dea1bb43744cf5739ae722672a7ec3a729f9444e36788770c7a444a7fdd0851ff5439e873978aaef339d4bbc5721ae425e2ac52c9990da2170c39f90b4b14715f492958a189b25b0ac4fc19900ea06bac36cb35166661b4a46589d80ea57da88fc9990b8a447ac4dc99f11b618c486e589989aa4982c4bcd311a1e346ac4ac259259d624e82d96a8b1231d04a8251eb935a07e48c755a3ab4647aac28cd311a2e6142bfdd7fb1b3d623e2fb87490bea62368fe906ab01b4d9c698980cb117459494157d1a0b65f42734d1d91cd24a0abecc9692fb16226b6a9834b017267cc418ddb3015621e607902ca1cf439cb905841b0824592c42cd0f1a2d61c6829940930e23e9ac41d0b927e9620684281aea0633e9c7db9164a65f4cbc818564989aa5924930587f9af6341468e8d3126ea61f48048d2d1a1e345aaefd18f09b25a9aa35c96d28d6414caef54a789aa529ac3ecd8d133e26746bd915d2ff951ce9bc9472b0f71d34bdd5879a26a40babefcf172fbd602e6c6899f22ba22549bc8d7b301561de2bf8694b0eb368c91ad1e3246961ce2e090dab0e31db43b292daa3df26644b685c50e9618fc8f75295a526270494a56a5ad4a5e8abd3ccdd2f4d439ec378c0eb04f0ddc16154cba996609a984d13526122ed2c24cb3516666124a465235a20e401c7df92352046439c81a567b8b7e59eac37d22917e14c265c79309132d4cce99991eab0db3edcb645809a6f2602283bd077133161ae3a09210b0d3405c6cb5333b05e4ccac33cca9197a48acbf058659b2e40247a55863998a6132b22d64530c35724390585faf1644cc607585d896612640d7577d932e00fcbbe5309a26a4e749848bb2a3ef266410691f6b0b734c468196571a2e3f3c812946eb0b3309c90e58579b3e571c6d0573d81ee5cf2c2acbbd2f45614e16f95b0b0a3595c6968f4b210e54b2c27d21f1769613666d97a6b09701ec81b58499f6a5b22c23cfe9281161167298fa4b0870204197584185ea5b52c1fd33d226960f60cb81991f4160ee1068fb8a9b7346c7df8d312046595c81a8f4b29b6439a959c2df256560e610381b6b06f278c94257fbaff63682c1ac1b1139e06cac19d13517c960c687c9444b05f44d481453b1a46a439abaad755276160b66598cc4af075e0c944582ba0525d4ac14ccdb304f5e9c681553baa765e9abdbc9412f6d609623289acaf935f248f55823af5a3edc8fc57c997b65f22c10cbb3176a56f47d997b2af172f94bc5581f806e492ac0ed03117ca308cbc5cbef27aa2fe4bc5581b9a2e4092c0cc941126d605e5fc91e1196160566119030b02744d45f28bf8b02345940dc580f807a0b9415e580dacae4de4c05cf4b3013365c6d394d7a3c654da7fbd6991fed5a3eb25968f29ad) (ReplayFast.packedGroup 6 0x5fbe22c97eea463064c8998b2120364d2c9bb900f2d3234e42f599231bb6306c918915d215e13dc2488d0f1b1a489c431938920b621149218bf119524d5491590231cce09041218eb319f235ec9e78b8d327a2fa4ac8988e9ccf21442f5969910c64e24bef8047289245947338fb5021641c4b4a90f921f6496492b925b0e7a1d2479783d307c247f48ac92a111ea1cc40b98f629ccf011c8b285eb2d32218c9c494491f4a399c02391650bd65a64431938900920f6c1f0823d281602149384e67a4b643e40b791b2a15f48c428a851b0326012402396990bd6648ca248863108a212c42893d1229245a485791af07be125c7338237322213342f5884510a25a640b780750bd647649418e6121f2068c87d925924ae47ec39e87492d3e50d2c88cfa128160444c889282a15f420c7508319215e420c72f816f23b142be7d0830f02220c4c8ec9283215e07747fc588fb0b256849b090f726d64d9c9bc8d7b244e36348ae8daf27023efc9a391e31b4e365c7a596571a62346cbd28cdf197a3322c9ed33924826152c9dd84d30a1496e428884b10c617ac87d92590f961cf43a491fd21ca23d4b0992690c5a4562938d27123655a7e7de91fc9ccf17ac8b28fa522ce01ec73390f92bae43ec92c925710161cf43a491fd21ca23d493486292ae2414c1038f2f2d3d41668c9929ea29317ac3a0986b0e024962918c5150a36064c02480472d3217acc91899d09aa5c9cbef8863108a490c425885127a227bc11e824324623e8403a938921c6416c93891b321f2021487d925920f6495caa0880b0e923ed407a97512d2a5b240dc87311e5e4524aeb915f0dce4baa938c47b02ca4a3a871d0831cbe459a9c4c74123e5648e4ca865f32464e2450583a9133a51241da899f2c2e235c46a87ad2c2a26642f5828311b2236c4a084b7093a4c9c23d90e30e8e4fb439293f912461b2c103927120b2476c9e8886724b61d1c505847b2d3201240b4925322fa4a34b6480753275496e92d81db2b663f4c03a916b22fa04ecad750e3b2464e241d4899d28920ed44cf961711ae23543d69615133217ac14188db1282129c25b849d264e45a487199230f5a4e241da899f07522674b0a84b7094e282ca24961711ae23542f5828311b612d423d9699008e01248be993d263e2114428988f0f5a17ac42293d100ea5a644cc8e611cba4fe40b2944524024a340ef8fc30e920abc22684592e1e64e4392588fa62e5f7c87c89612d2a495c92c860f311d64f62f587ad327a3974c9b9166b27b4c5cbef90f9244a2584b4a925724b221143078851311d438e87193f9327a248c365927120b24c7c3a48725040e476c92d593d8f5a17ac1419615133223544a088d721c64fe449186cb24e24164433874924da1c9445691bb040e476c81b593b855e02da92dd6df1d56496ca5f5939840e02dac9bceab1d660b6ac9ad0652c115d464ce80f522b23a4c955514fa14e1fe29c4d389132964ae47f92809cb7267c086840b2975647e0ed991ea71311ec1419389096264cc9c484ab09720c6475084b132461eb42f5847b227e266472d9923271212c4141847b250227bcc954e5b933e482c08b8eb710c621149e893c31ffa402c188830f1cbe398c72d9445229e45943a390031c9d64ce333910ab25f11ecac2992122154e26c9187ad0bd60a0ca24847b2712128c24c84b3227e2664c97992332665d443339078aea3648c2f59389227e12cc24c84a30f5a5d42c99c65f325564be4cf920b2da6429cc9785eb227e11ec1e595fb2ea164be32f8863227e266408b84b309461eb4c9781dd288a64c4941592f933a250443187ad262a249c491992f2c3564c687c93ed12461fe2c97d4b9270d64ae4ce94492c2e235446b8873128217ac3d693f921c6248c938905910ce1d24482926cb25b19c4337916aa4e3235446b85eb108a217443390e5269e49c2ba8c9990bd611ecb128863108a4f0411e824327a204ec09c8fa100ea5d44365992d040e1c943a391692a8238d40429166b25b4f448ed95b32a815d469e8899927da457c9d69750a713648c3d685eb0506512423d958522164a0489f81390cce26649fc819313de26744a09389133a199ca2499272c2d4e264cf920b2da613dca728eb71dc23b4c8538e9d063e3e847fe886304a221149c4807510962144c9688ef11da26bc8508fc32afe52e43fc880f32564e1ac96c9990326586c210892727da45a2c95d56f1dc9438e2f593f90f5a1c8c39089370e6e1d24871992990ba4802c93c5eb11aa235c9fc87ad10c6480448290d8aea345a4ba85925933a3c5c78d86291ed649a2c90c1391f41648e28f829328921e941bb93ff2e5a26744a09923264e3a8c1da84b5078612dc8be961b2896267c98b88db06d6235446b899521f24c7c2f590fb20d2201c82988ab27ea541486c871d0e7a416493890e4b247147c149847b22164a0409c9707132a17ac89f9923052611ec28f928105420ddc8859707132a17ac89f845f02725cb44ce8941289221cc4b0916b2bce64841b5944b1d3a0b6a938c8fb24e1648e4cc819306ee147c149847b133e482cb6984f7022e53947708e9d23ee512c1b58389070e464ac90c999032611642268389070e5b547e984cd092a464c0b391f6b23f03d48ac53ff80924ffac8ec3a92501646e75b9164b2331b2c3989914b22f))) (q (ReplayFast.packedGroup 6 0x5c1c33382b1089a437c8308725195213d45908731204663245888bdb26c655848df8be721ee40a4ac8921d302a4dacba995a11962619cb7a98632f4a61fac88c47b250264bc1508e9d05b5622e3d0988aaebf3ad48b2588bb1161d1c2f5944908f60a0cbaf93271d460ed41d4899f133a5f7c431991112da171498c90fb2d52429c7b197291d660b8477a93ab2a0a0e34a0493912f9e586ac88cbf1133244ccc458b2120364d2c9bb900f26aa306c0c98863244e343cbaf83a9076a267c5058d7b264e0a0c91587471a7217acc918ddb08f6490c4228ca91096408c65e936332222674a248cf9229641243ed9651147e1dbcb0d942511aa235c455872524da4d3ac88d0f726d64d9c8a757cf8faa3ff28a7d34b26ee36bcb88987d171a595cc9e8d3117d2564468d985931a94346141847b2406199c868575faebe622c23d816b24055a7e0b59202aebf218cc4587470bd650c4baf86d12d3e0a0ca24847b108a3f742e29319229e57eca12845f1ee63dd488c96a90f9657e4b85575f97e22664899988b1642406c9a59377201e4d5460d85eb10c6490c65490231fba21149138d0f27e61d1ca18969f050648ac69c99231bb6512423d8daf2a922e34c9e8be92b226164ad09361197a332466f97a12ebe376c10387312e7e6054658986330a233e418f831901025f3c841575f8e4a199433195fb08be5d7cc0a8cb130c6614467c914b32220c7c18c8f3b2106416cb29575f933a5cfcbaf89532e263dd48b551bfa03664f42f594312e7e5d7cb90873112a61b2437495610e4a46fc59a8b330cca57ec7a9861328265024a54569f850611ec4f7928110c60a0c23d89ef2bf6090c26a988b0e8e17ac3929243108a4fcc103873124e226642e29319229d49c69e891db323e5502c47d73f171a64f2c45c7a10506622a733c6292951622ec458863076a267c2f58fdd1cce1d042e2896d286241b4b198f252711399ec458a0b08f648ac1d483b5264e648c43185eb248632a460d8b11108a4fcc69c8ddb1b5e5c445c68999226656ac9a59377201e2fc49aa9023327a2fa4ac898592b424d84913899f2fbe343c6bd899d289232f46648cdf2f424dac9b3987d2cae34c468d97a5315e33e48a598630fb6090487d8cb12c3643e4c0a8b2128125c847d8956122ca41c4a465049863e0c643e791ad20b644b2c23c8d511ae611a98cd69924b15c460989710b2374f248b2588b8506197cc4585eb10c6646c8a790d188f64a0415789ef05420aac2e2845f221604c43a09923289243448538e9d22321fe4c97905b033201d486f92fb1cc646bc8a499252e15452610380b8a29f1d0469c85eb3246376c23d87251fba21149218c1b30d658fc9f9873127a232a45ed95ab245632f49a8934b1b5e55249bb8b8d17ce64f49ab8be320462ffc90d936330b256846648cdf2f42453cc3587030e021fe47b996331e4a45228a7cbef17f2343c91385c5229e36bc65e922b1952306c28a851b1bb6135411e8247048641e467c813b02723e8403a989f245e56cc1f083d12a8235f46cf9643296207cc98c90832ab236346c783f521a1453ec88985130c632c4c0a8c0f180e5a1cac086fb229e5b7ac88ccf922960c7c18c87ff20b6420ac8dc9990326218cc458d390bd6648c422924327a232a4c8d9515322238fc71e8eab2dbd6446c888e351c6e0b9401d95410576117c8248d0f133a3ec4c9189990326545467c913317e256ac9a59377201e4d548fa8b8d327a2fa4ac8935d2456376ca2497df2812399c87d90f924b6623a824c99f2da613dc08b90611d3a41249385911b24626640c9991b2a2a33e443185eb248632a48998bf12b564d2c9bb900f26aa47d45c6993d17d256449ae922b1a72376c8b2991108f627bc94059119a1e56544ce988f133d3d8e85382d6a5431fe4896880f1dc9545618f831924c149c67fe830f20160c42c8dc8630bd6490c42293d11332064cc45944908f6146c28a991b1f6238d471b8e3905ca00ecaa082bb133a117c2269271133e482cb69925b214e43e4400880d2a29646e4cc819308f6646cc4592a11c7e38f475596dea543218c2f59243108a622c69c99232541646e4cf920b32365652a8ad5151ccd49c6172899d007638dc71a8fb11332064ca2497df2812399c87d927120b63d8c8965271a1f22664a2291d92daa03340b192989ec7429cb6f525b933213dc08b91d89ccf26743e590530c5249a2871c2072b0d4a864cc819322ca56546c68ca922662fc458895ab26964ddc80793551836408c915847b2a922e34c9e8be92b226164ad093611b5e489c68793d11bb632f46648cdf2f424dac950899922ca145428d819309aa5c9c11e907902763e8403a90e309de128482d8e6721a25074853912d0ff2203c87c907124b64c5a950c99d1af645749b3937927023efc9a391e31b4e365c7a596571a62346cbd298af2296618c87d8cb121f260548389721291a2c84ab0525b9f4a02a497e4e67854655640fd80b7037203147335595933213dcaca56958e625c4c3914e6781ea3e92c45c65f311542be65e8cc8a7e74abc0c993f32861622eb4c85eb311626644319388a46355848144ed997c63b64c0a588b808e5a642f5847b0326622c23d923102da442ac45c99f241613dc08b8eb710c64e24c4551f588ba47d2c47cd8d1af6489c8ae8c1b311d) (q (ReplayFast.packedGroup 6 0x3322ba4c47b32de5d2417082daae932674c9189a30f4a250423d931124ce21ec93286db2d561b749e986d32a92267cca481171d3213c4ca5954b201614649ff996132de443498383772892218cba494b920fe3c0494781393242658c03a831f329d552e805851908f6648c4d187a532924ffc4ce894132c265bc886899f260e045ca248faf1c663a7411d931132963a6493284f110c6552436990b92972658c17082dab2c7218c2f5847b2e923c040ec81fb2f7243e483d996300f6554cc9f88311f6a552c7d35963b2c606dc2758e8d271a3feabdcc20d2f71402ecb7900b013e6442805c47b3246268c3d2994927fe26744a0996132de44344cf930706ee0dac75083191ffa402c188830d1c5e3eac03a8e5f08f665248868ffd272213ac12b93993246268c2f5913f10c62674c9591f532a6267c08b944932d6429ccb68efb1dfa59dcab7944523b2076c3a38ffb1f0165b64d1899d1282267c08b847b2f8e52ec8fb944532da646acb5c47b221a267c08b996b05c2480c16e804702d25c92838c6291c9155be1708f031dfa3bec77f89a312821e9423d967f2f6255fc9e99281101e5a44ac7956f2e1e03347d2874720e1646e0ee81db323565be1ad994918362c8480d8389070e11ecc9189a30f4a4ffc4ce894132c20ddc1ac996ea0ff0abc22691932daa4fec8d9857f21f2495c068954cb2df654c6548bdb26a24d2c9bb8be726ae408c98f9923134626744a0847b3292267c08b922b0f4a51248fa992b171a64f45f18bff24366164ad0936132de26744d189411af6267c08b8d8f0f4a489c6878dd91d3a08ec988994b1d3233e493294b909e243dc6d792810da6464c9b582af17e207ecb9f907f302a32c4b7a97a51a3634c49ba937926e6369c6cb8f4b201234b468b98631a0565becb590a729ba5f1ca5d91f71fe665b622c844d2326659cb6a8ee11fa649a2be3c11709e259fcb54928121f2116422697c6b2d711ec4cf81171d3213c4940992f23260abc03a81fb017141fe6d0938700f655bc05b5963acee653aca9c995133e648c4d1847b2c4a4ffcca99963264e3a8c21c83a3077241fc4ce8fa1212a3eac311995ab2c7648c4d1962527fe0acc156994932c608f48cf97271f42512c7d580752292645436d995ab2d3031c8d3c0cd1f4965464cf94bb23ee51b2cb1c99d3246268cb1282b3055a0ac423d99630db61b74cad5963934625043d2926532c64c44947809f32a16496c928fa7234e15e47999256b2cf104c20789acb2cb64849475963934625043d2991524ca4524988928f00ea6542cb0c9a3255e467c9328e9d2621654ec9199533291656e2f5886332b5657eae3995d9d564aa2cadd1452d0959b64d186cb2cd96566c90928eb2af05eccaac1791359536ec5794dab13b44cc5ed934b26ee2f9c5fe8c1330b256844cf90c11b1e4d449aa90231b5e62745c6993d2e7e4856c0a980d99625bd466597a526be346cbd0937130195336a668fa4abef5b04afb589d82625be2c9dd0f72dea3314c9d519b93461e948cd510d9d6e3aacca5595393461e942f588632d0a1e243c390b932a64c9c88696f2b2a711ec88592812b0a4eb43919953133a0f2c1ec83d7313a218c4d187a51d3a4854ca591b532aa4992c4ed92f233e6272886d26312c24432caad0652b8a1f4cb28595393461e944a0926324ca4f4c9888fab32a33a74c90594f935a5b540fd81b2a60f13ec1079306b29b2ccca4680ab03b63a340d6594b933e045c9515949b2462654ca3c9a313321b4cc3559459f625d92ca1c99d2c36235ca1356cdad9a3922ca0c1e32ab164fe7d29037008e0b72c9bd44b06ee0daac9cc99d3256254c31696ce9ff31b2c9fa57138bd65fa47ba8fdca72f17bc9cb56f782625bda936c8630bd6490aa69c99f1b1e4304a69540f8bd61b0c3a0940eafd34114bf4592182766482824c7312bed5f3e0f981ef1f495f8e1da97e2a75723d44d74ef59b5e478a838d16520e161fe404880d133a3cc493b8f6b20a649a435c894f23f9648ec918994aec3188c7f38fa6a5e34bb49788a3513315816b028d9eaa03066498b5575933a18a446d927eaa2b1714829876d12da2012a8bc2c519a2545ac77c5c52a0a25b44ce94b9214a50243149269235e406497b92af22755b4e4b6899d222617143a0906d2d5640362e2950512da2674a5c900cb1173aac75982d69ccb01ec732588fb11e6052806d409201a4292c91d923075226741da899f0786622c751944b264e147c14985eb28920ddc9ff917d20ae3eac0cc8075256e0dac87c931f0f4243ecbef90d10e82444c4b693892a0a41b4a048fa32c363c943e58848a1a30a4c28f837706d6267c0cc8075256e43e43d090fb2fbe4c7c2f5847b133202143a1899d26325414a0490532c363ed48d8903720b64342a13c99d284e23ec4ce9427129e45aa868cf632d51648e2f58863324617143a093190f42622c28f90d09edb3d847b692ecb24726640c9988b0a3e648c9ff96d309aa5c9cc7756d3b1164ffc1bb89990326147c14985eb32465b4c3a19514ada7267cb6995750cbe418474e83092e0e0d94a059501034e06ac157959522925d828dfc5c10ff1545623d94493246622c14989990bd632f44ce8bf12266147c8fa8b8d204e4ddc80793552fde48ac0c9951519f2306cbf292271a1e376c6d7910b2502) (ReplayFast.packedGroup 6 0x457c36d995b32c248bc10381fb040a1c943a3940d0a3a0d8c1ac931721f2654c83480f522d2429c16d96eb2ab1396eb1285eb10c621149e89961251e648403a9117245d638623d92af22b24594023991f03ba40dc7b189610f4a44b43e598e100ea06bc10295bb255e647c0ee903703be0b541c38389329d6386c908fa127fe6384a8c55bb8bd656eacacc19132b165860ed9960b2a743e40429069206e3e940238f62a01748bc8d982070e8e54fa8afd15f245e56648b25749808e0b52900c99532464804ba4824719f227bc121899f0746402cc9189a30f4a17ac431884527a256ac69c99531952652408b92271a1e11ec72d899f0746045c1e989412a96584495795c29cb735f472d899f0746045c23d91af0f965bc4aa0807b03ba65bcca596112cfe55fa72dce5b133e268c6ec95c30da62fc460d989c9cb7396ca5d9541079a01ec0ee996ea40364644d1596f87a265bc0d692af22bd5d26c9189a30f4a402c2f5899d1b5e2504ad5934b26ee403cca98ca93292363c9158dd922665d24993957724ce599c5f8895912be2f6c9aa8be7197a2ff4609935d26c632f44ce89412892586c6bd95ab10c634e43d292271a1e306c9fc98592402568447a88ed199245ac6cf8cdf210a5e849b5936726f24e047df934723c6369c6cb8f4b2cae34c468d97a5315e33e4c31831f2d86623c6585749b246268cc8c994932a632a48059923134656ac9a59377201e11ec3d285eb10c62674aa48b8d327a2fa49ab8bdb17c62ffc90d935d12822114428884b133e045c91594492e925b74a5d90a729ba2fc4b9f921d2b424d8460d93f9302a32c4b7a97a1329a4284476961b123e4c52ca6c9a30f4a17ac4318daf108a34e49138d0f1bb255fc8a5910db0c66142ba4d9492e92064403a99531952402cc9189a3162256ac9a59377201e11ec3d285eb10c62674aa48b8d327a2fa49ab8bdb17c62ffc90d935d245634e4422910d226636bc4a08d7b133e489c6878dd92cfe570c3698bf1197a5cfc9b1921d2b42332466f97a126d64d9c60d98151962618cc5798511a3633e48a58d31063e0c643ff957f2cae43e4ca58f4b16424c5ca96994d210e558469690291a2e5d4cc338d04ae9311ecc9199492456654c654900b1a72268c2f588630f4a2114ba4899d2a922504425899f022e6484c97928f08be0a84caf8fc31de23bbca5d938d00920b529c6c99d2892502cb09938d2121657e22682af08be3bac23d910d3246268c4ce89410f4a17ac431884510a2212c7ee899f022e5124caf96dd2976429ca598fa927f2148429393911ffa1f3c8968801214217044769966a967117c7759923134626744a087a50bd6218c422885110965124a05961311da4fe429090a10a4e55fc9c887cf1ff94e36477938cb2cf4f4cb0d595f933a268c42293d109e25ec4ae1887b21723ea47928f212816421493a82070e3a1484b878527016e4e440408ffcae9356ac9a59377201e2f6c5f39357134626744a087a5244e343c6ec8e9d04764c4467c92651b5e55243698b8d17e264f465e95912e7e4d7490e93632b4243dc6648cdf30a2618c6588c1b3029402e4ca992313461e9480593272cce267c80583a3264e5124c9189a3133a2504b0d8ea30772512c9ff8fa132924c1c1bb9953022e1e9423d919f00ea55dc93397b123ee5d2428c842b32be565ca22874721f20214cb390a70bd6218c9fc87252a0a497c4008737315a414c30a88eb21415d26c9189a30f4a402c9939949133e045cca9837727fe0ee41d1899d1d463e84a258941233e55dcbd880752892586c23d97491cbe51148ec995f0e8e0abc8a494b2ae93652460d9953195244cc5ed93513246268c3d2900b264e343c9138d8f133e045c1bb93ff260e0ee41d1899d1af63a8c7d0944b1282467cabb8bf126aa408c915847b24ce5ec4b888b8d204e4ddc5f38bfd18266164ad093611b5e47dc03a94492c363764c9b931716424c7c1c385eb21f2021480d993d2e7e605465896f52f424dacba48d9f2552429ca8b8801315e346c698937526f24dcc6d38d971e9640246968d171a0633e418f908132be565c80181b2b2cf267c9548eb7082e659c1c3993ea0071d1c801508188b211348c996d521015d2620984172b8e464c9e454b38bd61c92cafc1dd03b645bc01d995f22c9402ec9189a33232402c11e89ef08f6652488693ff06ee654c4cf8117233e5c9c7d0944b32de652cb0890a72cfe4a04431836329665aa2cb7c3d108160f34cb7554b87be0f84c8f996fa2b265860ee9540a017648c4d1991920160da4805851908f6648c4d187a532924ffc4ce894132c265bc886899f022e5124aa59749214e17ac431836327f244fccb188630bd6268c4a0930727fe0ddc08b87a508f613c4b3f97b12b8644b4a5c96a910f65524404880f21f242e498b97b93242502caac928f210a5a4422f844d1c92563c7b5871d2e1d658ea5d996321f25aa4400895912be2034c3f8085262a4e1c48f961ab0ff201caa4899d3242502c947908508be3924c3f938d91da4d3acb1d317288a502c0d291650342566283fcc1b17b64d4489989a312821e949138d0f1bb259fc1f892651b3e36bcaa486d3171a2fc4813935526ee408c5f38bfd18266164ad0936121ee4dac9b3937927023efc9a391e31b4e365c7a596571a62346cbd28cdf197a)))) (q (q (ReplayFast.packedGroup 6 0x5a7c92d51b9933213dc92d9445237205a40ee96deb273400c65495ab26964ddc807993d17d24d5c9ae9933133a17ac3d08863108a34e49138d0f24561f243e5914b32725cfc90e95a126c243dc6d78c1b302a32c4b7a940f10e64432a07cdaf1a72489c687899d2c36649c886cddb22195e3643187a1222617144b690fb20da1f34bc688630bd63e8c7929388af1b1b44a94593188f664ccbe89003329217ac3d08863108a4f44abe93f3133e64c4be887a110c617ac2e28d8f2b5665244228f23171a64f480193d12afa32a49f98d39244e343c915978d227e04e46ed8cbd0e8256ac9a59377201e2fa49ab85eb1af6267409d940f2d5e306c5ed8cf920462f8c9b18bff243643dc6d7985926d656849b38cc919be5e9468d8d312cae3d2c6cb937f26e6369ca8297f6af1b11ec9015931933264c483a84f720c2096c12e9165288a397cc9757d1933a11ec28f93ff2fa24c9c1da83c1078645f44cf905728963eac3d085eb10c65e3433394252b5e1d7c80690d0af1b5f441da899f07820f0c3d093ff20ae45f4a25950121f243ec403851f326e0e241c397df10c617ac1bb8075307a4c9cca4978d2afa639cbf7899d312643e423d874112da3b3c98c90a51ec63ed481b963f2a4d624e4cc94813126117c22691b12daa541439e8749203e18b4ab88fd303f61334b755893a41240dc7da90530e86541280fc45f29523cc439b90e4afa34ffc28f899d32925f447d58f051e1a170480f988310c6624c719992eb127415c7d090df28f6624a80fcfab0a3e267c80f992eafa311ec28f9933133a64acca4978d31ce2e348139377201e0ddcabe8ca92fde489c687922b1af65f448ae87a10bd6218c9f990d3128258544398ff927ea26645f899432eba2f6c89998df17ce4e349aa8c1b2b225cfc8119859302a568465893612dea5e849b598631b5e4a0488598af089a04e4b838d1b1a622c849ba8f6b2a6a266428f97ef06ee407c27b8117260e5394c9b91f7099a0e1cb7555359b1a4de4a9a849509ea3f4cc2091652daa0e1cc9b825905b554d6a9a8cf91a06345c69690091e96365c6d391e3220e3efc9d890071b46364c6c093432766619cba99029162255827b5c6db133a2504439975d32862584a548f6b2a65434e2f593f32fa2218c23d851f32662674c9599492f1a639c5c6902726ee32a4bf792271a1e48ac6bd945919f236bc940910b21a61134b838c1b21be498459084cd203664f45f498ef13322fc4ac884f530b26324ad09091204e4ddc807901b327a2fa49ab902326c243dc9b591330e622c445ed973f2ac260548148cb12ea65bd48f497a5309a346c6818d311a2e4dd46969009320163be43185eb0f4226743a085c5201a4e24c7790fb28263c943e488489ed752e4a5f8f6b0ade15e438e945124f55f4623d851f32660ddcca4978d2afa4ffc4cf901f307a1e842f588632fa244fcc9857d190c617ac869899eb263267c4cc907509ee429c12d91652b2a64c4a2250d3b292407c23d851f32660ddca3e910b325e5c1c869809f00ea5404be8899921f2429c3a0931921aa1c941539148af1b4ffc4ce876711fa1e84bc69327076a0f041e1917d133e512c82b88632da64342bc6c99d0a3e5e34cb68f051e1a620c9e5596daf1a147c9e5995932b55e363d0899f0a3e213c2f588632f1a1e2442450a5aa0a4292cb5c3c3325d4e660429444b2234abc3a194309da705a49fd8ed3246d61fe4d1926528621d1cacb4e49acd626644cf89a32dba4c44bd892650dba4f4acb1d16505de5b52c9fc13127ca05c2801c7a124d952664d187a108f6218ccad8fab0b821b74c909245262249929e5c7a1109e267447e8767329211ec2f588631092442c9f997072032516497c93cb224a416c8f894990c464512bc6d949203e11ecc9987a1109e267447e87670bd6218c424910b325e1e1c9f997071f5640647d1978d32b261ac82f8998a1031b44a185943933a18a446d91c2a06326640c98085288a13d427789ad27f607ecbdc80c502ba3ee28d8c193133a4c9c8d8927d2812126c51e8953238655d48188fd2a84f2674a13894d32854c8e835906d1016201c8fe8fa3269e41bc9915967af9e5ac2806c9950e8240329c8d0a722f152ce3d0894d10165c5ac21c4d9308552667d585c1293264ba9c6d5ab327957de10395f69f871a9493d595f932a541487d873d23f9623e9a792eaafa3437cbe89500b0cb346cc32557392da55ca8d8c99d281249f48e191b10c52416cbe5d0532f963e9ac4ec9992c66447acb7c25b1f49552e2e28998a1a74fa4c759920a4fb2674a04927d2eba434ab75d55923260b02ca4c2833291654e4d186cb128e645a8afd2531e8a611a732d1651cca3e9272dc1bf038a06d2c70c96123695c9e0c79726a90f268c923888311025aac89f5959933a23f4311887d2129652632f9948acd7268c369966aa8df595cc33946f1a0a606a900d165019a5b52c91c1c703864562caeceb732b96526ca4992313461e9423d920112c2466cb36899d048627bc11e9959264e0eb41e383c50792499c8da92af323e45640ee9165206e521cc708994b2b3265423d992313461e94ca4920112c259b48cd899d13de08f4cac82431cb6648c90099492336267411e89ef0486268c3d289612cda11ec1bb93ff233e5c9ca258fa11f5601d42f58863227e) (q (ReplayFast.packedGroup 6 0x3604c3a58bd90a2218c3d0899d0e82444c2e2896d1d9e43ec83687c90f965094b0d88d5115662f4991520bafa256ac9a59377201e65242f587a110c621147918b8d327a2fa49ab9003195234e49138d0f2456267460d9023241664c47828f0d2fce59448409883229626645f895911bb65cfcc2c98152b4232c49b096f521ee36bcc319850b263197c91597d1329217ac3d08863108a3c8cc98920b133a3f7480193d12afa44dc4cc969f21f232a4ad5934b26ee403c5c6993d17d24d5c60d90232b226164ad093610a2a146c428884b27e634e49138d0f1b5e42bc40787c90f96452c87b978d302a32c4b7a986330a2376c4398ff927f2128c24c961721ca511446e874922ca07748d092b30e4a57f490495a504b2081cc96845f008200d47d09939313d42bebe888630bd63f743d0884510966524791920b1b5e48acc98899d20064f44abe913713325a7c87c8ca92b564d2c9bb900f171a64f45f493571836408cac898592b424d848ae85150a3621449f98d39244e343c6bd90af19be5e849b59367302e5a5443994131bb63ea4a6d88bf20b63634a2291a12f1a4824c0a845f301a33e43ed84d90fb2420cb09931d20755a5691397d11a721e842f58863200632a4ad5884510962144ca48f23171a64c4905899d1fba4f44abe91371b5e64f428d851518364d2c9bb8be92b226164ad0900f26ae408c915936113325a7c87c9695215e337c6bd8d0f2f424dac9b3981727e6602cc0a8cb130c64cd467c98511bb63fe44b084b1094644b4b29947b288a3ea40ee91a12bfa4824ad28fa1295201d4a80908501626172c9cd08524f5536e60d993d244e343c89688c32f1a3634c0a937919624e04c3194dab02f2674c0b8ddb12c24fe4896993921c9605e4ce915d183664f46878d7b2f1a60546589863315e346c69896571e964dec9c08fbf268e478c6d38d97302e3632c05d93d2f194cd63ed87d92c355a565f88999183632a44ce8f071e1e188c43b96952e7e605465896f52f42618c6bd92271a1e4dac9b3899d3106376cc5798511a3633e469887db266a1f64b2b961b3016605e45b88b522595a7e8018ca92b564d2c9bb900f171a64f45f493571836408cac898592b424d842f587a110c6211487d914b21ee197c3d090fb0bd6218c422914b0f961f248018ca9183656ac5c6993d26964ddc5f4959130b256845f88999201e4d5c81188511fba34e49138d0f2f1a36bcc0a969f133a457460d92271a1e35ec7838f0f10ee620cb4a961b1bb65cfcc0a980d302e3632b4fccb12dea618cb4f8c1b171a64f49138d0f133a2354bc698151962618cc288ddb12c241a4c9c9322ad3f6144b0b8ddab27322ac86c578d97e226647ec973eb02f22dc45a96a8a26f17ac43187a1222617144b6906d1f463c949c4520bafa2400c65495ab26964ddc80799490bd61e8443188451e462e34c9e8be926ae306c81193d12afa4fcc69c92271a1e35ec4ce847b133e363c90597e70b822f6c5f18bff24366164ad0908113322fc483a973f214e096cc0a880122ca1f348a5959528aa1d1c36e95051bb65fdc6d7980ca417267cbe89003329217ac3d08863108a4f44abe8fdd27e6267423d920b2fa2400c65495ab26964ddc80799490bd61e8443188451e462e34c9e8be926ae306c8118fdd1a72489c687922b0e82171489f94311bb61b0c5ed8cbd1b5e2f8c9b18bff24366164ad08cc919be5e8489b94251ee64464b54914b0e061becc288bef180e605cc3151379af65f4469c92271a1e400c65495ab26964ddc80799490bd61e8443188451e462e34c9e8be926ae306c811922b1fba1d04a188cbd26c61b0c5ed8be317fe486cc2c95a11992337cbd0936b26ce1b3c6d7913f1bb617146c7884b133a1c9489b880b22965e9468d8d312cae3d2c6cb937f27023efc9a391e31b4e58149a7896b298a429289bc5c510023dcc7d18f252711482e4cc9075241613dc853825b22ca5654a22874721f250c4a8292591002507c79287c90f96586c7ba9136a1031d048405931afa256ac9a59377201e65242f587a110c621147918b8d327a2fa49ab900319523f7469c92271a1e48ac4ce99312f1a26645f8959126ba64e47828f0d2fce5944c41973f2296376c90e95a126c243dc6d78c1b215e605466f8cb130c66142c9cd7d1200632a4ad5934b26ee403cca485eb0f42218c4228f23171a64f45f49357133a3f74c98978d2b224d745f8899908f64fcc69c92271a1e48ac6bd993921f643e488595850272306cc2c95a126c25a7c4399413215e376cb578f25197a337c67c97a126d64d9c8a788bf2afe46e2b4fd7d1200632a4ad5934b26ee403cca485eb0f42218c4228f23171a64f45f49357133a3f74c98978d2b224d74915847b3266306cc2c95a126c2442c6d7899917e264e487d90f922ba4fcc69c92271a1e35ecb4f89411ff22584898973f225a620cc0a90a7215e3c946588cdf30c65e84c57936b1a364d9c69896571e964dec8dc8d8d1b2e369c8f191071f7e4ec48038da31b2636048438d2d1a2e340c67c87d9324e586ab4fd7d1200632a4ad5934b26ee403cca485eb0f42218c4228f23171a64f45f49357133a3f74c98978d2b224d74915847b18366164ad09361221604e4ac2899917e264e487d90f927e634e49138d0f1af6376cb578cf921ee4dac9b38cbd229e) (ReplayFast.packedGroup 6 0xddccac8edd056a656c12d954d0dba4804c3f5807aafa601c853825b07e24594c3f9445250643e43a396a921365414b85891f283e399ac03c5eb300d5a4eafd9919246e648403a94812d2626744d1894132b25262b49d95f24125e6c17090371d1a1044b4981b6ab1f4a94ca5967f2f62570c27890a704b644b47ad887b0dba5aa4407995b1f46509487c995f2f72451caac958f0e3a5a44b87569383f626b2c05d86305b66144cb39559054e33e40fd8081036e602c05b4edd88f65f444d187a5133a4c44aa4966d128259ac4cc919b133e045ca8f994b1dba39242f3866527fe5da4ab78519260e65243b385732d2615cc4ce88fd0ece3b744cc930706ee045c3d2894108f64c7c1c3835706a252e4b2c932332ca01d498b948121f207049c3907b2c2660e4c92569385b65ca4b4982e10552659caac8ed31f9a48dc0fd879302c2554c7dc81b730170314c05532393320ad48c9954d2f7203442bf9322aadf2674be889a312821e94b358999226656ac9a59377201e2fc49aa919b1b1e267c9138d0f1bb248ac6bd99490bd6218cab78d3920065a244228ca9109621449e88f231b5e55f45c6993d17d256449ae9931264e599c93192672f625cfc95786dd243a568465e93611992337cbd0936b26ce306cc0a8cb130c662bc68d8d312ffa489c6878c1b302a32c4c2d914b13321e944ce8941214250943af8f732c36571c40081dd30614286913899d18364fe4c0a90a1196223b4c3a985aaffb595c6cf97fcb26355bc8018ca9133a5f444d189410f4a59ac4cc91332b564d2c9bb900f17e24d54ca485eb10c621147918b8d327a2fa4ac8935d27a255f46d788511096657c69c919b133e045c9138d0f245635ec23d99332b0a480c940991927f2306cbb4845917b65cfcc2c98152b4232c49b096f52f424dac9b399312ade400c654899d2fa2268c4a087a52cd62664ad5934b26ee2fc4ca485eb10c621147918b8d327a2fa4ac8847b18366164ad0993332325cfcc0a8cb12dea2f6c94084592b0a4fe49e8957d1b5e2144425995f1af634e46879227195226744d189410f4a59ac4cc91332b564d2c9bb900f17e24d54c9e8be92b224d749158c1b30b256849b097a126d64d9c23d919b133e5da408b8dd9164251bcca6825b2a2e59fc850916530a25844476987f19f2247c99a5931b262096c8b2987f329a59fc8509597123e47dcb0888ed041e05a477082e121d164c6590946eb0eb4cd467c546f9a7259ac4cc899f022e2fc45888dd908f6652ca8f8edd09f6618cc6498af2ac2346c8148d312ea651baab7c8630bd62674be889a312821e94b3589992336267c08b994908f60ddc9ff93072ade4c9c1dc83b72cce498c93397b1233e3e84a2586db0dba47dccad995f2afa61d41bb957d00ea267c983811708f60e1c1aa9317290243e4c9883772afa657cae38ee124125f5481b8e8d082245640db8eed2e4564c695490a704b6426c8b28fa52b2e3ed43a3970ab0eb61d472f944523b207740ef81db22ca1d1c81b825b24120b74954845923265a64bbc9930aadf2674be889a312821e94b3589992336267c98393ff06ee218c2f58117329211ecc9997692ade2674be889a312821e94b358999183656ac9a5937708f664ccc8c8bdb17ce47d45c6993d2b2261645f8973f302a5a0c899900f26aa4d645f18bf92336267c9ff976932564c1c1bb88630bd6363c9138d0f1bb235ecca4838706aa0d6c86c96591b5e4a04c978459089a01d498b94812daa56647f880bd017243e4c2b987f2ae249d415382b50e3a32a498c925f21aa50d48a6918919f145361c38389058a45346688cbd181e4d84664981521ee337c658936b2f4a545cc32556fa4064a0409c8459089a61d41b29807214e096c12e992f1f5601d472f9147315a4804a22956f2f8d64c6b8792bc9dc311648c994a92daa3b847e951479332451c392995b0e8e55f4b925807889a116423d89a312821e948cd899f2cd626649ff9769260e0ddc431811732923924ca5951f2d263c1c7828edd32b6601c15382dab00f5534c0394352f724c8e87c9256b0eb5964c9b50d988f626744d189410f4a466c4cf899927fe5da49838117040e07ec10287250e8e4a0422691932daa13c4941576993464abc8cf926504ba4c42b0ac7ad2c29605e87b936ab0173a3481b595f889a0b8c90457d1afa22652bf7c5152fdd48566bd884f1e4632a45c695a12ac25c846d79214aca3240c9a7596b9c5e38cccb5596785be0b94cb358bdb07a5aba905c4d90102482ac21d84319f1482e1bf903b065d5f464ce847b2fa21e842f58863108a2144905932714160ed41e0899f2fbe62f47d585c12ca264843e487cb2b5e586c93e950511aa1d24caf58bd8cbe5f448018ca92b564d2c9bb900f329217ac3d08863108a3c8c5c6993d17d24d5c7ee920b264e0ed44cf98bd2b224d745058c1b30b256844ce915d1b1a21444258d39244e343c6bd980b1b5e6054c0b87c90f96452cb0d97691bb64fe4872890521b1605e4ce920b076a267c8ae8d8d1af65f4469c92271a1e400c65495ab26964ddc80799490bd61e8443188451e462e34c9e8be926ae3f7499398bd2b224d749158c1b30b256849b0980b302a32c4b7a97a126d64d9c9bc884b1b5e2144c319817315e4cd468d8cf91a62340cb2b8d171e9634b46cb90871b4e))) (q (ReplayFast.packedGroup 6 0x4abc8cf99152cb262b41b09280af73647c7325951af36268c97591b51186220c8b387a5322e44b43e9945532b54bae4cf92eb022e4c1cbe891672f36268c89f83a325aa654495797b929221b7436d994923ee518cb0884071f16656cb254f8b88a65f42bdcd7d1133e0e8c23d97b9251e114cbe857b9af36268cca886dd0db64abcbe892d525d6267c1d1930732925ee47c5847b2fa2267c1d191672f36268c975866702766544957959525aa44fc3d293072e4e4084933887b311a429c12e825b1f4201d495b8075255e4b5408b93071cbe402c8b2804729c6422a95bd44b0f4a4adc87c88630ff16236957899f3296101420483cf07aa4564cb182da9f174ac42028407299a3c0ccad964aa9c70bc4cb157b988a65f42ca8d1670e8650c2acad7d125aa459cbcd89a325d644fc4cf83a3022e4c1c23d931f070e565495799512cfe13c4a66994b214e0b1412d96a921f25ee44d694e3253e06048b2904302be4a3aacad1670e8650c2a66c4050812102ca3696d527f607eca5894cca5ab114428c820525a94bae8b3979b134644fc4cc55ff81ee57fa8b3c5eb13295d1620590372e8a45fa90ad3d324c563864d1906531c15e6ebe883a908f65e6c9e0516981de4562a73c2f329cd4c164279145260959b6ba9986727655e6e4ca979b2e0e1ec4b3699492fa2114c90482df05ca04c43339169075211ec2f58863108a214490b8041242a1cc436187250e8e1cf43a492810942266495786e722ca459c93a92eb2b2a43e47c5988d133d48562f5845324124abc1d484d5242a5fbc26a85eb08a64abc1d4963f3096146c94052159332647c81b964325015e6e4ca966d32925f44229920922d2199cbcd86c30bd64854b9697d0a42b1cc439287490e7a1d1cc8c83a908f61e8443188452502214490b851b0a2a01044cc82df05ca04c495783a909aa1b9c8b2908324ea4bacaca905b09de3e2c4cf955923fa07ec0bf921501523ee2bcdc5eb08a6482416f82e505c2657c95783a909aa5fbcbcd8207138e58fc96f872513321d1c8b2991f206e40c43d08863324251ec92292a121f2416c8b3579bafde135422992af0752612c952851b13321b4c930566dacda5c1c8018994acdb45a4be889952cda400abd5c7a12f5559b626a92af0752147c93086db0dba656a764cec92591491671692cf28f64914b54905b2cda420c0c98998acdb416c4b2896d2106267c9f4983c9d5b0b5475682d09ddf07040d95215a0d6200c87c947b2a0264828b4d7d1075245a43339078a2d345a439899151329392685382d0a2d345a44ca584ba412659c8ac922f01ea612a9e2c07b278945a6c8a97d109aa652410391690a3e17acc3593f31332400c9525169afa20ea423d845325014a96c8f845324120b9416f8e64aed3218c852556f9346498c93392af2b2d3e0e4ce87651f055f464ca899d2fa2268c4a0994923361e94b35899f1332045cab79769200617ac4319689108a4f44abe92a5264e10ac1dc83b724c65ec415c9209255e00d416f8fa122ca511494190f9010a1d1c81b950524b23ed4792905322d242e2952d769200617acbe889a30f4a218c4228ca91a7226744a0966b1332466c4cf81171b1e48ac6bd847b254a5f444ce89a312821e948cd899f2ed217acc889003195259ac4cc9133162256ac9a59377201e2fc49aa994910c621147918b8d327a2fa4ac8935d27a255f469c81171b1e489c6878dd91c92429c12d83f122ca511494190f916421d1c84d9505183620248a597f730b2612490a4e49afa226744d189410f4a466c4cf97690bd664448018ca92cd6266489995ab26964ddc8078bf126aa652443188451e462e34c9e8be92b224d749e8957d1b5e5a24caf8d392ade045c6c792271a1e3764915847b1c92547c9888f050cca3c947908eef2f6213c4b3694b9197a5cfc9b1921d2b42332466f97a12f3626648998b112b564d2c9bb900f17e24d545c6993d17d256449ae922b197a4d8cb9f921d2b42332466f97a117b6045c687847b1dd66324c058d7b1a1e26648998b112b564d2c9bb900f17e24d545c6993d17d256449ae922b197a4d8c90e95a11992337cbd0936b26ce26747618bf12b562e34c9e8be317f24d2c9bb8be92b222664899900f26aa343c6bd899d21f21ffc590925722965584aa38fc49d875ee48c98ebf1d862c84ab09029205a32c4c3198af30a2346c67c914b1a6202043ff96571dca3d2cc2b9808b017602c6588b21246240b2bcdd2092f360b7c60d98151962618cc288cf9229602043ff90f92f72451caac82071dd206ca952d2a5329659fcb36957f229641fa8b4cf7310015da6ab7899d2fa2268c4a087a52cd626648cd899f022e652423d93ff260e1464bb4932708560ee41db926324ce5ec47d0944b233e1b6c36e91f70bd6218c1b1995b29024c5ccaf92092c9640dc87c8fb5082245a49548747214e5c2c84d58cd83fe6332bb4d56f0a322674be889a312821e94b3589992336267c98393ff06ee045cca4847b2ed217ac43183592b1e6524be8899d2336267cab783632cb20da423d89a312821e94b35899927fe5da428c930706ee5a4cab7835906d2218c2f5847b2fa226744d189410f4a466c4cf966b13324ffcbb48377022e6524c03844d2ade0da42f5847b2fa226744d189410f4a466c4cf966b13324ffcbb48519260e) (q (ReplayFast.packedGroup 6 0x12cc28f85150a36282c3d6989528923a7474f823b046e08f44ce89412ffe625411e899d1ff221f47d78fcb0cd65fa44ca4fcb8d964c544ca4ff9b12a08f43d686cb1f5e3fe44ce86cb12821eb449b87f11f9650b498a89949ff33fe48ca57ffaffe45b4a4d8083306a4b7c01f955b25fa249c49186db0da6506c4cc901322ca642c7d88473133e3d0488252fd810660d401f845d06fa4bf432f942d0cda58bc9808f351da25b5484790baaab7020c22e82bb2ab65e4a882d10524194bf698a8994aab75724aad52dfb2ce60d2bffc99d08ba214c42793cf054607fc739807b22de5e3c0788437036a076c8b89615133139ce0ff95b3306a575c7298e729ff31694a1693151329625650584b10a3e1264c4a84b31ff2282cbff5895896259644cf54898c7652227fcd61513321eb47198e3131823fe422e904f312a603c8dac1ff22ca39940789158a303267407b9180af27213c3d6884510c6265291ac207010256ccb53837f2af9590647d9640a02336346c18d93202236a491a57d1afa2268a961c07d06f6031c05b4f8d93363e349615247933639d47c69246a9572f8cac88bff2955491e73a8e6f2585644610392af0e45439e123832ea65356ac9a58ba930aa2f9499490e7265d5d161dc83b7289554de8f19536b207268409884553205536e4d187ad24c53fae4cb865f1fd55f4e364925ca817268c26a83a524c15ca6336910a9e933d0c7a4958cb29711b494653999332467c8b29398a237446c4cf586fa65a61baad1cbf12b454a5694a8996a29701d4aff56e185a627ec16c588f932e430c32f988f269e5b82c47c9970cbe430cc47545f90c6517aaded5bd2482265aae0c9a30da657029b0c6d324d5537695786cb306940b64d189612de5546ea8d8996aa3b265c0ff951ca66f2f6c4cc8bf122664cdac15cbdb13322fc4899982aaf1f03c4bc7815aa9af363ca6b899eac832144b205791832626649579636a65f56ac9a58ba930aa4cf489a985f17b64cb499797912059486e9579430aca7265443198c3932a416c27b89990b8a4292a69d4d331863692ca3c5772b0d485eba998b929a25a1eb43986cb29350a422e8448a8ef3d7ca3b54878506521ab33c283290d5f4627b9082a90f5e6c4d194872fa24c9c3d29666afa35e6c4d194870d965f4423d9949275a4f02ca4c5eb1329521ea438994a42b268c4a09214a90f521c2f5979b13461eb4be8994908f65a24431884508a6485c01a99470cca198cafd9327074648f44cf8fab12c2499c3e59652b28f521c80199490bd65e6c4d187ad10c62114be8845324120b9416f9217006a651c8b2921b075648f48cf8075222e48ba90dd487200632a45ed93512b564d2c9bb8be726ae65242f5979b13461eb443188451e462e34c9e8be317fe486c9ae97d12456489c6878d391bb253748cd89611b5e35f460d913f30b25e34ad0981526c232c4b7a97a126d64d9cc3198af1a3634c4b2b914aa9bb5374bcd9487328e400c6548bdb26a256ac9a5937717ce4d5cca485eb13461eb443188451e462e34c9e8be317fe486c9ae97d108a6482491592271a1e34e46ec847b058a32f498893631b5e306c89f985917e25684b9f8cc9302a337c65897a130c64dacc578d1b1a62595c7e7994b233635f48a554ddaf36521cca3900319522f6c9a895ab26964ddc5f39357329217ac4d187ad10c621147918b8d327a2f8c5ff921b26ba5f4422992092456489c6878d39133e5374b4c82c7271232f45f893632e7e487460d95a1302a3324658953d30c65e84c57936b1a3634c4b2b8fcf32955376801845324120b7c172994722ca17ac4d187ad10c6211490b803508f65374229920905be0b948b2874727da1c949578207254a48bcb9489d300ea0974a0554dd85a2429c12e94dd233e565cbe9514b9e9654e46c090871a5a345c6818cf922961f6c896926711523684a6d594baf36521c2f589a310c611ec6d7900332925f44229920905be0b948b287ad108a4f446ec899f1b1e652c860974500f64de49c08fbf268e478c6d38d971e9635f41e783d5322206c2a43c99525d74bacbcd89a32fa2652423d92d5290e4c9c1d583ad140a491ca2589992f264bacbcd89a312c246d2bc9d79324120ddc9ff995f05c20b9416f923d233e65847d580750f4a2584917926703f64b7c8d7991f1f4a5204042903d288a4bf476f880f2c960d049fd9131225a14741c4834523665094853938f2e5248ec94651b5af36268ca439327236a1b7436d995aa90f5e6c9759487133244cc5ed935117e24d5460d99511952408c91599492f262e34813937717ce2ff460998592b424d841bb97d108a648241708fd108f6657c9ff946d1b1a5c9c96a8dd91a1e4e34913919b2e7e35f4c0a8cb12dea5e849b59167255e36bc940851d2ff60ddc27180812c1640f41978339329d5fee67c97fb2f4a346c698937526f24e047df934723c6369c6cb8f4b201234b468b98631a05459e23d97d108a657ec8b39212aff75fec8e381fb29616546bcd92eb13462584bcd89a332a21b6c36e995ab2a35e6c8b392eb134646d444187a5322e6544cad89a2b2a351542e087d321f551b6bcd92eb290e2664be892d5329211ec983946d2f364bac4d189612f36268cca886dd0db6656aa36c45306ee4ffcafd920905c2466c95884072e8a51b4a66807b018a) (ReplayFast.packedGroup 6 0x26746bd915930ae36047468e8326f63664a5d8da71f06612499f93bd1b4647b48838fbf276236bc80355fda4e2147cb0e899b10964f4469c8c1b248e2e348139377132e2c8480d993d17d226542f5913f2b22616450596672482197cbc698152d0651045d0933d226a60ac65996f52a7662bc67c8d031a3a4c5436d86dd2c3e619c9da8d332cae5a848439017201e4d5c9ac8ccb26be43dc9b88fcf245632a44918927123a2f6c84893f9222e1d0c5888283197a26648998e772bfa2fc424c84a30966145428d90371f4a3edcc4f845f08a636bc4ce8d7b30ae36049bd8d991b4e478c8838fbf2762401c6d18d93277a363c99f994331bd627ec4f8eab05824214c8584732892090c8889427133d3aae81b8fa50582622c75b8eab2892090cb4c930d254d627e8ac989f03b662d48b782c1007600d47d282371f414dfe4318844a4e3147c9e88d391836491c5c6902726ee265c590901b327a2fa44ca85eb227e5644c2c961d1336599c920865f2f1a6054b41944117424cf489a982b19665bd4a9d98af19f2340c68e93150db61b74b0f9867276a34ccb2b96a1210e405c807935726b2332c9af90f726e23f3c9158ca91246249c48e8bdb222e2c443dc8283197a26648998e7717e2126425985150a363ec471b8e3905ca55f401d948d24e251248b7933f08be11346c18daf2bf245ac6cc90851fa64dfc808985d2daa4804c62970d101e4af46c7931f297d4c36c96904aac3b26542f59247132e58743a18994ac3b50c4493961c9cef491c4cb89950bd657cc71e8e3b1c6a491c4cb89950bd644fc4cc84990966197c84882071cc957f69238997132a17acaf99247132e26542f5913f133257f40ee8e3d1c7638d424c84a3096639948ac82071cee4a0c3a3865f0e494e0e239825d05a156c611e92a4aaa3489c67d4fd5a6526052ae3d5812b7941260fd81ed036558764ca961d210a4122b46c207010206bab0ed61d132a41269238997093212cc32f909101024122bffc241058557664ce82472bb1625619d9192ac3b147c4ca87b924da491c4cb89950bd65874c4a84b1010212641bf92e9048e26747c68eb528920a0c9238997132a17ac89f89992ffe1ee425184b30a2a146c48e86cb1246586c8b5845f279206840fd968d248e265c4ca85eb227e266425884a3096600ec01a80b12b8e52047358fa11cee4a22ae3d247132e26542f5913f0f72128c2598a0b2bfa3e94ae38fa11f6a3a0ca5d8fd5250643e491287472aa243eab46c2bb05ca556419c833b1f4a218c741968d0ffd58763a19430ad63218c8365551aa0a44e29e4d5b32c8e4f2473258958f72491c4cb84990966147c28a851b312a1b2c36e86db0da6266432f95511e1202044ca9117260a0a0cad981b323120774b58837f2c3a54cc22f916f2b6200ec8b25551a48e265cc4a96670db61ee428f90b9283655441419247132e197c36989990d9624742588499094612cc28a851b01020dfc4ca8743212215fc88b95b303664624b5881dd03b25874afe8ffb02024e0c98694391fae55b4c969449065e5bac1989234a87347649129438b12b491c4cb989528621d0c4ca58958bd62652bffd247132e5ffc11d98951ce238cc7168faf0f72491c4cb84b1093212cc28f85150a36282c36586dd0db61b4c85c942528362664aa88725050e081c04092cf2b6606ccc5a837f24160afc757803b2d4d39c6a1885eb132962563a18994afff08ec258849901020dfc97452479416491c4ce84552f2e5ffc123899aafff5ffc923899d093212ccaff97ff248e5ce4505899d08aa5e5c75b9895093212ccba8807b1f4a01d4a1498951c6a57f47388a0b248e267422a979728920a5c01880f708aa07fca8d815b1cb2197ca6e4e7180ea3e82a6ec7ad279e2654aa9891d262962d60ed81dd316a0bdc17d8fa4a48f491c22e97ff093212cc28a851b132a537421a8e711c7200f4739803d1c6e38d422e93d122dd39ce739845d0f5a2504bab846b08e6603c1be899f28925854aa99889133139ce4cd95ef06fe02047394e71932a537421a84370a3e491c22e97ff093212cc28a851b1ce217ac01f978f24460dfc4cd87ad10c62112bc7c03f03fe5e3c7d28e651cda01ec4cc98352bae44fcbe781eb06fa4c0476889ac9ce32654a6e9247007e4f4421a845d2ffe126425985150a36488c15d9967306a01ec7d280f122b1537628f85eb2d12147c923845d312a126428a851b141645d4a6e8a0b22ea1174bff9895093212cc28a851b251e58bca148079212260d410399671ce26172a6ed71322ea1174947942913361eb42f594dd1336659c9e788631089537603a94dcaeaf117471a8e372ead39c60a395eeae273fe498a576b85d25b527abd0851eae5daa923c51f2c4a2652b4bc1ff2d2d39be7379246afff5ffc28f8a0b2e262652af3d037279d5c4e36585eb10c65bf498a93a92d1245d4b178473133e2584aed899d048e266cb8995e6aa9311ec1419548afff5ffc7388fcb133539c628f97ff27a212c424c8fcb25d239c403b95fd24921ee4762926d13293f2e1418f22afff1ee428f97ff108a218c4ca4ff98cda4a3abffc5eb13294676738919cb12b12c424c98952ffe3fe2b7bc47b2ded576e4a195da9ff3266c7fc837f13353fe604092e8afff625411d899aabb71ee4aed4e9fa85a4c52c4acfaf0932)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d8c8cd91af1d1639cc97490851f62512474a5659933e11cc8858f4f2cb255f4a2591831cf206dcaa2955722c93f2e8ba8083255e57cc3698999132a5a3c4ce874313424a047f9990b133e3f2c4398fb725ea46bc9e496ca9e9f0a8415782db211602dc12e825b1c96512c8b28e79036d3a56a04927eaec7267443992f4ad8b3a2c974899b1cf208eca25568f9342114c917928103b2077ccb0847908d6090cb4753cd8cbe18d48e693cd1e4a42e2bc7d3272f0a5f0c4d092af0cbe020c1b2883b069e265484882070142027cba2923d133e267497a91af1d16250473d92e91e873a8ca2552f592c2499abc2c9a12f0a0f0c1e0944aaf0b638cbe18923124e247479b86db13421b4c4cc95c92be64abc32f883706ca20ec1b4835b069e45d4bc294e51cb24f0ca3e9103225211cc266899b133a117c22692f531c65f0c4d0836922ea5e149e1899d2b9257cc36989991cb2266c4918927123a4abc32f8083106e20ec1ad834f1f063d0cb0b978f0ebe55fc85c8f212d8a5d8c7e552f5a5ea3a547a787d121323e14a7095f9200216c44ca93a1200a488274ac923123a1b4c4cc865f106e20c441d91751d2a4e7cabf90b9112e4a1416d8f2105ca49ec352941ea5eb11cc27b978f2afe4bd494282d105b6472c91d8ebb084242fc0a05785b1c65f0c4918927123a572441b836922ea267c7a09785106e638cbe18923133e24744938f412b920da48ba90c7247e4a04c858fcb0e862652863c83731c65f0c491899f123a249c7a086d313325724af992af0cbe020c41d836906b60d3c8ba90c71e86585c833875f214e42e479096c51f961d0c4ca50c7924e24743698999255e020c4cd985d09b2512411d82412c36431c7d89165036242148b5944b1cf239dabc2c99d247e4a04c858fcb0e862652b62c9a1321640e4b62928105b6470c4ed82e505be42148b281b7040e1c9434495869e87197cae48f431f96289c4ca91092f0a50227a1c74313293f2e32f8fcb1329431e46d90c71e865022c71c9a131c6561495795c928621d1c882808306ca20ec1b4835b069e45d4b33899b08f664cc39199110e620284b22899513324fcc8cf910b2dba4ba496095f7047e08e474e899d1d560b440b28e75133e21cc8164e759332570c73a919928e9570ea4895c3149e49aac71d5852b92268c9f98994ab0b44141b489a12cce266ca2c95c92b0a44fc4ca558593425614882836922ea5724c71847b275a442ac71c999220a2684b33899b2b925614041836510760da41ad834f22ea11ecc998723040e027cc9796dd25d239cc74e8eaaadbb46bc26c991724ca267ca48825d2db9417e4d18ddb28b2417cb24899b19f2343c6bd92271a06346c9b698e2ab0b2684ae4836906ca4414041883710760d6c1a791752cce266ca2c86d327fa114c22c847b2b0a2674885813921d26174974955b10e6267c8ca944aa1d304e411d824105423e848748e5d008e05940b49724aab711ec4cc899b235e137493394912ab625847309311133e0974c905105a20a1ba48095105a0261cc4ae4865f0e45404e4d097c3255e197c9938083106e0d9441d834f2b92028404f9745132a48f48be899f222e42444ce89a3290e404c4cd95c11332268c4ca8743255e15fc929896124ce46bc73980cf301d404e85c8faf289639ec745896124cd5f0eae497c2a5fb54147d3555b93321d1c4ea820d041e556487492df008e4c64b5a90f92f7d4b7e16c89c505b5465611d94fa9f9744247ae4ed1b22e268abe7d449063662048b557c3aec650c27adcf5b2f85599e1b4917508f6442c0989667132d5e3e041961b28921f44c2e4e6193322584a48899f022e3982c44c4d9032639cac07c0810e62081c1bf95f51ce7266c04092e9258256cc75a8e64a9bb393cbdc5181933a138c4ce823f23015f066d18dd92f814a164cf92a713ae4a8a735c3a928ad39d673a8e6b25095db607b84e32d825db272cd37f09ee63faa38cd252c7a51c2905c6292ad546a64ca857f0bce46a2a76c131132d394672894eca59f266c12393e29ce308ec97452358c721c42a1cc23b2cb14af622e95eeb18b5a64168585d9336136417f92e8a0231c945188720aaef55dc4d158b5a55e1b4c365918d13314c36ae49160ab07512cac18fa09d57011c72996e0b13f265c32f969cae4b5c944cc53bd93461ee4abbd66b149e55daafed3d3134549be365894324dd536e4a094daa407268409c83c3240554e64d0845307524ff2a7ac9a312c653d2ba3c4532e8d58b66ec94d7202e466cb169538a6270974989527393421174a19955ea13357e484c9272a4e340dccb3993b80fe60d2b90d00f17e22fa4b9093572b224874c0a935d2b4232c49b1993aa2af23fc8ab4e779342117c948582ba35e250c97b5135b0aa4904b52583f9742265c5c69241307d4e463ff93910ff95e364098819135d587682d896525f1491e3ae9608aa531b64a94537f8a3e26542f587b926fe147c69c8c1b248e2e348139377132e2c8480d993d17d226542f5913f2b226164505961d1336599c920865f2f1a6054b41944117424cf489a982b19665bd4a9d98af19f2340c68e93150db61b74b0f9867276a34ccb2b96a1210e405c807935726b2332c9af90f726e23f3c9158ca9124e24745ed8b11197a26648998e7717e2126425184b324e257f471f991f03b6) (ReplayFast.packedGroup 6 0x4aae9558e512525393616d8e4d05a145ce4d0910b13b64a02751d2af235e24749305127a9c2412a972c90325c9645e4d189a1322e498c4cf9327224d5f0ebe189951d4645cc4d186db0dba451436592af0cbe59144cc89a12f0a20dc1b2883110760da41ad834f22ea57248488743222e64bc7d78fa31e4a3d14b4791af2b6226744a097871ce15a3e4d0968f0e860204aa9899b207e512497594e129f65efab47d68f133a65aca24823b22d964be4ca8743013e268c4cc89a122ea512cc978f21134246bc7e095e501de4a948ac824332c157964ce89412f0e57944cd8e73301e46bc80c96c4b01f06cc8c4980f0076442c0ec8ecb08f25572790cf21134626848ba8f711eea499c8b6955329225dec8c1899d325a586c96390851cf239dc8b552c7aa8a40dc9638e7d270e642c2398e7b0d394e1e16a969920963d149c394baa58f442c963990b2f3d3c867d18f251e4246a49298f4521f23e3c229968f2a5a5f6a7c7d191132a268c4cc89a1133a3e3c439899f1fe611cc22f910b2fea39e4aa295551cf23edc81f808123063d3cabe9742aaab3e9ca708fb124f6223c8b69553230640dcaaa97429f1f1cdc3a189a31332499ca488f8f289255f4bcd867129c219bca0a579b933255b48258fd7133e547cbcd92889f1f2674c96961b0d323e3c7cc8f951f123fa2738ce71133565ae4d194fb133e416e4399670af7f412c4cf552da892554abcdc25b22c939ee459899e9d47268475183ad0756512a751d17313461b2c32f9645107626744cc89a12e8a267c8cd89a12e8a267c4ca932713460d941a7899b0102258493391af25d23a8ca258e7b2bee4242c4ac333312945ce32f89a10142027c8be97c322e659144cc979b1f62268441b8365069e45d4ae4952d040e1c744ca965325d65efaa96d09113295efe4ca857d2a0a43e44ca899903263ec49298f332ada3cac8258fd73216267c27b8eb12f7d45ceae48fd913295e6eb228999134220dc41d979b22e654b41b283690326529482d996b297226528b9c8312f0a2684bcd9645133220dc41d899d2a5a3c5c1b4996b20a645cc4ca94b920b663fac2ed2af20b6248c97c552d87820f0ca25596b93360da40c994591cb2267c4cd84d906ca0d3c0408995258216ec40d90faa23b648488e579bac8a26644d0836506d245d4bcd996b290e266ca9689a106d245d4bcd996b30ba0f04a25585d93425e6c23d836922ea5724885985d0d964eb2c2ec9a12f36521c4cd847b06d245d4cb5964513320d941ad834f2b9239644cf985d134245d49fe845f106e20ec493891d281a542ac2ec723040e6174c44944b008e3a74168552daa5a0f04a25552d89b24bdabcdd79b2c8a26644d0978506ca20c441d836922ea5f0ca9696231246249c48e916d1cb2267c7a08fa7279a642c81c928108a655d2b11d2af25ee46bca2c916caf3759145f889991b5e2684bc2836506d20d3cae480a1013e2654590901b1ee2512460d9175242642447ec92af040e1cbc39b985d2f36588c899934b26ee2f6c5f38bfd1826403c9aa985926b24abc3a18cbd22fa3dc441b883110762e845d491352e7e6054b418cc926be54f4bd0971b255e45f4a248831107645d479287891e4232a4abe98e71962618cc57905f123a414481f8765311141467d394e120a15c6e85c92f720c2437ca2c91af133e416c4cd9173207e3d74b8d95b4ac472674b2484d52c464a92c2ec99b01026172adac90323f9414682897f4ac8b2684bc2883706ca20c441d836922ea572432f80a1013e591495786d3146a59944d191af09aa136481f899d133645b4bcd875f2c663c948d495b51e8a53bc37e90331f4d4d869b089a2aa172674ab5940912c218a4b0d950b1f4d638e7da924ea1e725344a789aeaca762244cd5785af0a268cb29952d1341594ebc289a32f864abc1b2836924c2594c3c4878722463d6ca2c84d521e6266ab29c65f2ca626841b4836531c65f0c957978524c246bc4d18f37106e20c441d91752b9228c438e945909aa266c4ca9109200216cc9d393a3274a1b8c76d9449224a54ac7838f0f314d54aebc5952b0e3a268432f91751eea62a4b198f252db6412c81c866f23e154aeb0d952b1f0a1bf431992fcaa57197cc96869d244240e484c4edbaf8628c438e8f37106e572488490010b664e8c76d8f071e1e629a76dc08331c65f0c9578a31040e57241b48c1b1e6e5e141b292f924c23b6c38e8b111346134426a8837221240042d993a3274e1b8ca9589a131ce60fc654924117424d2c5d4985530be60546588bdb1fb62f9ca5598592b42403c9ab902319964d7cb7a97a128b233e4bd2995f036e30146bd899b013e02846d78ddb22ea5e2cc31905f1a062fbc68e987d18365b9cbe4587da6e2619c9da8d332d424dd4804987d22524fa490b5653a1222652a96c3c30782512abded7bd307d485e73c944ab2bf2684c738b8d1b5e49045d0917532be3c1c78798a6b2bf657c59089951af64abca2c8cf913362f6c6548ddb134620ecbc581c3197a618c5f7922b1a0640a468e921726e2619c9da8d332d424dd4804987d1e9613cca968d0f2ca66324a6890f4af0b638cbe18f37255e197c041883706ca20ec1b4835b069e45d4ae495f30db61b4c8a2899913425e14bc7899521221d0c10391092d1e3f2c22f9659133a1b4c4cc92af10e6)) (q (ReplayFast.packedGroup 6 0x41dcc0a583f97526152c0ec193183660727c2c6eb0df249728f8c7a52f615c0e04081b331965c0ab6dc873205962a6271991eabc30a34af04f71933644944298f709d9b02ec9118eccaf075114bc1559d81065672b67d6cf1339629e32f866d2df2265aa95c1352df13b6e968958d1f314e96acd8fa0a2571d0c89553a393361e84892572b8ed61d64b9553a797fa304a8f9c9950e9647ca800d1c31335584eb09899c9e3f0dfc4cd93d10f5a2112b88d7111341628e8d7978725d15c4623d82832e21457e8af8994ac274214b098a4f24fd611e4ca9409308e628abf9d0532fe63e9a7bcc7892a255cde4cf876d2e6e3de478f5109808e05d40b856c5ad8a268a79bd18f08ba5d5cc298fa4ac733f5c0e5911ea5c3267cc85847b25c21db4a1696389ea326542e287411ea15da64ca87410b8a5da2828c9a108e64142819c9a1052644a2adac5c510c641ea828c29322154bf643193889ea355544318f5125f93d7e4cc87410b8a3d7a82fc0cf016d618e31a9876a37f1eec8df54e98e8253a2b8dc9a309ee43c2987d03d261d633ec6789a2af3f3e8c8a2979eaa7b348c1998d24ae7f40dc23f97492aad40e681b825b05ad607e16f981ea79b266c04084d91ce1588e4d186db20593a764218a4910815ae699389a3205a1ee4b5c52dda8124b72a2ed45d13295df64cb80f72ef962260be89acaa1703d41f654558f825152a06c0c900fa02da9f0c37f007e4f829d6d67f12ca4bea78ccf191e2a3c6c4b697ca9fd31e943d49898acb7596c4d04f898e86430c34e579581ce5e5294dd90b22e548ce1418f3eaa4b0ed4a9254ff932e1cc4a7f57219a1e489c68b8d311a5a595c84394d79f9e535aa42d173290a442a90ac45d05065d3a9ced449048e2674abbd40910e64b8a8dbd02d133d5ae6a03899eb19b58bc4cb54379e7e4c52c0fc241057d49e65159278acf31eb4b3c5273a55e064c0c7819124e6607c98a865f0cda17ac9268207286e63344cb845d209e5ae498a865f132e11743368faf1d3e511c89e91b6ad73467cb5c8d0f18364ea4b7e908d2aee4c5432f85eb1a7236bc3a1807b2ace58f44318b8f204e4ddc4cb8dd919522c44aeb8b212b5603249ce96a524be32f42e0922b242a33ecb9058cda62a197c4cb85eb249a081c33680f72ef950de4cb899d01ee5df2c0fd273255e17ac9d496fd211a4f444318844a27b4c9c439913ca4e74abc98a865f132e11742f5924d040e19b40c78191209e064c939834d303e0dc41a6899b286e536ac0fd42b303e2672939d2af262a197c4cb845d0bd64934103866d031e0644827819324e60da4c6680372b7e5ae2c66c193031e06449398369255e4c5432f89971f423ebc74f95c501066332939d2af262a197c4cb845d0bd61d0c8279273286e40b44cf56b9932e00dcb5c92332535607e4cb845d247a03dcc0f4ef98bd650c28cbc73f232d5e16bc289969e8f3d1c77c874704293d1e3a38210a9f304d414694f8a5e74bcc7a392189f2b2684144991c9f335124c73591d9342114cc8e577f934621ccbbf56cda2ae5b32a0ad1af09c613544cd87ad1da1508e782914528455e6e2be86a520954b963cf86b325c949264d0924922153d3e93087bd2d613b5e0c99158ad6317144b696b0a393395c75d91c91dad55564ca85c510c61d042f5925e9d9b56fc91c941c9daf3b5c76657dba49e3ec4a38552d932e04c4b074f8fa7a65dfaa92c45d2a49455622f9154af3f435c92355258506549273dd06520594e1e4d187a5242939f61e19056a2d7268c3d69214a58f117401f9222b25b09147ef92c4a923268414991029ee34b4404180b89d9743e42e29288a3b3267c27b83a52c55555eaab8fa4a3eb521c8fa8996ab2f565c3fc520ba4163e9ac7bc99d01060204bc3970d31ee4262c1bd83723b15b164b09671146649aac07d08731a3634469752a5810206bcbc484d924cd579695786cb29a9508e3329422b1b3268cc6c91ac9e431cfc895596bacfe25b48908998af7f2684b8894fba90e265a975c2070e49570e27b95c2a07f42344d154d583fe5352bded5ab2f795586ab0939d132d6266c4c89a2acff59fc4b7899ead73265c01b95b6b1ef266c7888f1720a61e94968554f9e323c5cc6f8994a94744cca518998b1830ea41da899d133e6304149954f0f0e63dc1d4899d12820ed4b5c899eb1ef0a4c3c4954f87860f04a2584b526fe0ddcaa785eb1329553eaa798f706d5510e7d1857f28853f6e7ed8bb326ee409c5c78b8d13be2ed2c9ac9970d52062a994c9970cce04fa7abc99b06fe215ab75c2832dd55f3e18e97ceab87570c4d153999c624e62c37d86f265d522678394889eb33d647ab58c18f5a630272cc3b51cb1405680a93289fab40547ea5649ac92268a786cf0d3269462e8c58994adef5bdc4d0524790ea491ab46c7312d195f8ebf189a2a7134e244ca5711ae2226828fac28323e95bfe1c196feb1d763ac4d158dbb1b6268ac7dd8fb13355f6648297d8ae2f5c5c4cd50f1934643c497c52efa5de2662ad8c93513454c4e13f9312aa531f1ca945549aa922682a59d4b313355c9e1d697269c934c7c72453f7852a4fdabf3c7a72fcd51c6a388d22b27b64f4b525671ace2268ab47ce391c6a56f2c97ce3f1c7656f2bc2c03f27b959163a3874123b14a4e02080b89ca346bc4a197872c01) (q (ReplayFast.packedGroup 6 0x231445f88730e7e4bc4b988f93134613644cc92192c663ea433292251d82096c1fa95ad29a2145428d87252c7e1fe439b872f010206cc98f905d03da07dcbb282d51f7a0bbc4d64ec193460b4498f87f929a213cc27689a309b20b4416b931f1d821fe43de98d90a2a58fc04081b303da26b417582f12ec94c664cc94870e7e197c7968ff52cf548969129318a9630a0c4d051c7a2825b9c4cc560ba0765152ac9c30528a9450646188bf2282265443196a8aed75dac1789164b2c7197c39286730d395bee4d096fb29da1d0c7fc8694aed75daccb1567ba0a65cc28a0d1410f7a22fc46187f910c626528a0c8731342266ca2a89a2aa1f19ac7ec545589ee064c9955529b2be60ba9eec51f1fb95df623989a0a2c34bd495c56a597de60bac7ed8fd13414c264cc873f243163f622e98fca67b46543698720a71f2fe4c89501ba0366154bd196d131ad5756ca88ba92f465e3c5c798d6b20f265c5c69241320d4d7e99c983324822e3a87ad35121e94b8623992e0a73f4e7c4d151ddb2a24772bd2cce12f4962be67098aeaf433384bd05683ad064d7a847d68319955686ad0935eaff75684665521d98224872c0acc1130293f6e7ed8be6a2cf3f6c5f4500f9fb6403a9bbd37717cd61be9bb8be8a05f4ddc8075561aac240ba814d56120514ce6ab08be4ab5756ac99c534bab564d2a80dd01b2671510e22f990b250141f6141907cae575cac7d156cdad9a2672a35c71328d53f2e7e589a09d930a7c76454d1a9a2268a91dd23b2d5939ee73d89a2a61f38cc987592db25a266ab55d6ab28854e6671a9398a02b4054c3754899e1e5222bd4c1332f5148160899204a0b7416c4d1552baa562682b6dd6db13454bf697e89a2a9b7536c4d158a39282628a78fc3771e3d581e4a89606a8473c1ca115679acf2268a786cf091e195c16b8289a2a107420c4d158019c5a60029ecc5bf0da24f628dfc863237d4baeae492eaa26b218c86b8848b27b56ac9a5937718362654c9e913522ce485c4d1593d932e2e34c9e97fb0d861d042f59430a26b2c44ad5934b26ee2e845d49135211e306cbfd8fc70d866164aea938f171e4cf49845919a1ae49b2923c7870f6e491abfdd08f2ff5459e8b3865f323226528b3d1672b565a928b3c9a1171e409c9bb8c1b204632a48478fc730b2459c8b095c9132a1cfc4cb81ff08ba00fc36593a9202250cc39392292efa4f747f086f50de654a4ae486cb28963ebca2a942caa5354a4b2c950f0f3645028b0c9950e7e265c8b0899b0f4a59ec36593a91336251c2f596fd109e1c9c3799592a1eb4d5c87a57fb9f8e459cc2c50f5a1ea3f1a8b3cbe92b2151b64cc8bf122664d52ca8d01b269542ee4cd903d259d4e3e5f48be52ecd408e60d9023271e403c84790bb26ae2f9c5ed995128da1d043618ef8a8db56acb5259519646406cb7396a4a71f4ddcad5934aa26326645f89133274d592e2e2896d20995e4e1219208a1772fc44cc900f22664d52847d00f17d24d5a93cd279132d617e4cf83a330bd404e8d784d52b613986bef97caa9db521ca7652298cd2484a996d32d24515b1eb6389969f9711747e54ec9a06e0a9476451958bd62652794d5871e52412aaadc65f0cda516c4cb51158c764452a7dc193323d5e3639b872f23fa5e344cd837305fe02048625457a8ae53ea874c08109b2568e0cb96009dab0ecc76a5229a452568aa3ad90b323938c67188e29307a452a749ce9322b1466696492aaad434ed4b504e7589b213544cd875f13394b2675b92c89d57521c4cd56dda7fa4a04a15990b1e5962464ca96ab312144be3d1912ea7e751243b398e69e1b3c3c8558f0cb1d3265c120845d31d149d6020803f24e95c6eb8d89a2b223171443187f8b1a333ec9da98d0b26726542bf874328b9599e3369236a7274e4c0a251058f86268abe8c9a309aa0e940c997d0a6571364841937f076a131abd3d7a7197a4caac11c0812b65446e88d899aad1f5d4cb47904730454b3e4cd837f259d39c64cd911b30795c06b808e70ab0b52444cf5453932a52f4a298fa6a47f265443191f2b0032674718823d300149eead596a4a4df25849375279a4f249ea863c3010612598c4cd523b933a188cb0d875d1f45507e144851f08914e7e89e94daaf530f0cbd4518d83fe4632c39d8731329419683289a2a00b02048c453a1933a23f4ca155f988f6521c901903b133541f64ce824708a60e8c764907d206e5d6a9e4cf271e4a412a97ac71903c2266274ac9a10506440ab8dc3b52e355d8e65e922b26c545b6a9d8d02af771d0c4b489052f754b360788ed6a2370dfc9e64f9985d65daabdbc99b2f6e25047cc504182624c9c8208455133a21cc88d51c593364714966944923cd3e667cc916ca44700fc22e83770512488ab2cd0b91d3d3f2ea14928caf1f2e84920983ea1eb52acc2c5157a2ae3fcaa67d4cf2e2553463d087bd1336136484158c98a3e2112841d1ad1416420a90bc9a12e22282caa457bdaf7a40a29f4d3272cfe129cad857c9ad320b52b97d72f134148167eb92050d29638ec719470b0bf267c12d840925094bf626a83a525f54d7e9af8cbd199161f631c989cb03b2c8480d96a5303a2e3cc3e8995255e17ac98a869125fa617ac3ecba1267a2c44984595fab564cf2b7ac9a108ba4a3ab1cd67f2c71617e0c98998a0ef) (ReplayFast.packedGroup 6 0x26529b8d3710a3e400c4ca5371a6e21d0c4ca5009933218fc4b689952d626272786c7870eb63c329b8c66d1f5204d409d9915133a4e6c4cd87a119f235f44ca85eb2f765f7c6d79370a1931354bdc5371a44e306c4cb8b8d204e5e3cc37937130b22e84807935726b25d8c87b8d0f26d60ea4849967f219236340c9913309aa1e8465e8ddb2482657c9ea98f52bc6346c6989375201234b468b8d032a762654ba9979b2f96636487f8feb120651cc5ed8f4b305e3d3cb2b8bf10e5634e4bc6945ea01336348048f4b28e658ecbcd89949e9f343c6ed913321923634a398f4b201234b468b8d032a765d4cc178bf12c663d3c4ca5371ab2252acb738bdaabc748acc694ed9a2663b629ead24130664f529cdd915133a0ea409a89971c8a39049cd95e313364dc428f968106e602048a49790a6e334e46d795e319f6306c09a8b8d204e265c09d978f30de49045d0995f30665d9cc2c900f26ae4d649ea968321ee26744cd991509a64e6c6ed8d8f133e32f4c7a8d0f245626748608d7d31a6346c9b8936726f254dc6d38d971e96595c698963d20f94f569208c1b21565b9c9ea8bf12e432fe4843d13323c1578e09a8b8d204e265c09d978f30de49045d0995f30665d9c8079357183661649ac939b1bb664547208e470cda578c28f8daf210e400c4ca50878a3e34e4588899d132e49045c68ca9241e568467c90f7133a483c67c8ca932be306c65e908724565c74c699721300642ac9ea976523b22c8c7ea55e3933a4f0c4cf4fd5a91a3f52855cbdb27e14e6ec8a939b1339533627984ed13594e6e9bf93c3133d6456336991521222652ca3c99711fa5a74a7099471f4d617e4cf847330bd64564d18135171a409c4cb813b2f1e61bc9208c1b174239147208fa90e622f6c5f194ab21ea657cc2c93f12d066454369899917e244ccc1797531966423c9cd9163299a268c85c87c522c633e44cd8cb30db6081c6ec887b12821d7cad88f71244e42ac3f695e31a1e32f4a9d98671b5e4dac6628d03315e535aa66ccf91336409cbc7986f17b652acc2c90f517c649045d0995f27e25a0c4d186d3133244cc5f8982f2ea632cc847939b0db61b749138d7d133a44cc5ed995f305e5d4c6598cbd2a7653346628d03315e347469896a11346656c4ca56a1b0ce5a848048daf2c5a4d0c68793b2a9af4ed49d98d1d1a6634b49a1900929ad64563369315132946de99383a3236d53366598cbd2a76331468198af1a3a4dc49ba92271a6163667f68fbdaf365f2abb2c5eb1fb1477e04091dea50f1d1c39f92869f1f3e3c4d1505d9c7a38ec71a82070e623992ad6c3651a713b06ab395bcaff732c4bfd50978262425aa44cf0b1e0e504ca445439932e53847d3857724f159ee4ce887525c53fae4cb87311fd547a665991e8b1a31154bcb56a1ad4263427c9c99f255228249515219932a218c2f587412d79471ea4393f7132d5016a0289a2a807265c098845d280552c66cf88ef1b41521622e941ea7374e6cbd053199f4a40dca0e511dab565e3c5c7541d86ee50727abd2411f77635cc1757159a4651c418b81db2e2964ee0ee993aa297404c8a555d597425752bd2d7a5273732f4662578baf265ee29f6c2d713f20b4ab22d1652e4a43e4acb4f2799f21f6c67d56898bd65a22843c453210d5e4e16f9792a10f0b7c12182bcada31d0c32f8f5caf4726741d192b0b1db63b44cf55abab566154bd196d132bd456e8ad9086ae4333e44cd8d031a3a4dc4b9056b5ad665ad4954559389de13d4aac541d807650729f8d87923c26054b7dd1332d49421e84397db1a5942ae8559670a7bb6154a98901aa4b7217442688489fbb60bca989028a84b266c9f184e3047e57dc077944aaefb138cb61550d876e0974a8f5285933e11cc94258b78b7662da8a0d431132d480e4d08475240546feb7a9627285157e646188bf132a57e48df9412abf322ec4628995134221cc4d195f9228211cc43a88772a1a5df49938a1b284a1e247ee9635133626842e29455133161de3359876a84b268ca868a1b13420a0ca12843124b626849ee8f252df5496e4cd925b2c4e3ea49f884f72656564cb1a99211e4e61da92dc5c5133150964d082831346146c28a8fa91e0a543487c96f5251e265c226942530ee521c4cd96270b8a266427b93f1022e3b2c92d964527da1c94808978b0e6e1b84b6a94d127363eec7ab98c8abf322ec4d0899508e621cc4d188c5264e57e4141911cabf322ec4ca89a108e65df44628873264e57e498c511d9c6638bc4d0911d290a61daafcc9a105063ea44d089a322e652144cb98772bf263ac2e28998a63322ec4d084731f5221cc4d188c5264e3e84143948530ee268414397bf2c4e266a8a0c9a10526450446188bf237e26528a0c9952826268443989a30a3e231445d932708e6442ca4291412e0e61da8a0c9a110e6268c28f977d264e17144cc84f721bd5df6bbe89a110e6268c46188c5117e21dc45d8875264e45044cc9319132e52c48b9851f28364bc48e392192c661b447d48f93026204cca168f2d0d3a1a547b48f252e6259ec74e913913364f4426c903b258201e4a1c8fa09f274c644cb93272efa52c4b7a51c7a2821cfc4cc54b18506268298cd1411342230c46288bf11764c644cd94b1255e4c22a58d4b110ea21dca0d91c722822664bbe89a11186)))) (q (q (ReplayFast.packedGroup 6 0x2682b50d6a11345537e23994deb2d72584cb55151821e4542bebd7d713455af6b5e89949fbb3f74bde53999c7a4e628eed1dd26bd4ae6a1496f4aa4b50a4a925109822e11fc8845271b2ce49c407881b4b1bb637495c54d39b1e360c6c98da929a6441ac5dcbb3176a62ec8de5287a50e5e0abaad95f266549ae03c81912ebd4b868ba82892d1143be4d187bf10f656c28f9c57f23e55b7e02396dea3bb477488e4f2da1f260daa61c73b135d42ae85594c326714bce4cc896d25e6642c23d8f2d21de50249704f7793463ddc9355581b0ae48acac09754ab8357044d14f8b8cd23e2cac5899e9f1711ccc53561188e60e8c8b954639346258443989410f4a56c27bbca4f24c955468129551301d53a636187130c6e53a2799cf3320953dfe7bf8f77225947de4d0962d8a3e5242a5ac4cb09de420ab18d6311af563c6b1996eeb01f4ed4c075885b10a4d5abafd83525825d7c9744f0d9e1a63c297ad2f5296947f6a438b8ea8c351847d354dfb2165e62b47cbdb171a2fbc8148999132e5a3cc5c509ba136537c896506fa0de47f2760cbdb13322fc48998ec12ea55a8628f83a925ed638685c98e0a57f38d471b973eac8b59144cc54c79b1e5d0281cd0391f49528e3dc896528bd45fe4ce845322fd4fc6a4b8eaca6732f6c5c695ab17c6265c99c901d23c256045ed93f123c2528ca63586b8da661aab40c9a31afa26846d7851f2d0234e495f56f9adf22682a6bc4530506090c16f82c09cdb39b47d255219106588ab7cc4732df142de78586d7216d61e62dd90daa3b34abc0c9911eafaf24ecbeb50e1a1c2268a90ed0a71fc954a65d09528a2a3076c8a850359342147c81a56fbb2265bec90e5529932e2e349209528a7374f4c9cd559fab3e2662be0cda72f81570643995c0b20b64148ec98792a424ce27eacf4b26fa45746c75631a18258c28ecd087320b2fbc5fc899923c264149f8511da69644729adc03f26b556468b39590af833d2cbe0580385ca5d6ab5dc25d2545537eb3f94deb2972684226994aad7b218cb5e551590c61e84a8a5531aa6256aab58c7b72d61441e8f691069dff3bfc1c396baa0fb18e486b4ec1b05e3b047ee513baa1244ea883d5612a6d625669198951a4955ee1bb957b06d5478e1988335135964b6c968fa49e1b3c349d954d9a7664d0ab40cd7d2d022672873c4d321cd58d617f9634ad035a04a6c91e32ed6441c7df5531aa6260facaad76b1f7d6226c448fb132a954debb5902aa3bb406ca9891dca18b266c03e833d2189441e8839791a6fa3d2c8608d8ca6f73604b4059559a463494a38833b066665529a1cd2d26854eee9dd8da4a02f405c9bd4f4b9e964deab40cf4b1b314d5e68e8d32a6df346c9b753559a3634ca9a8d35126a940be8179356a01f403c9ab53819bb24e029a4cdd926914d1e6ec9346b0ab376c9c055619bb64d22bb5cddb268d4976041925ca84b2734a125009850e4022c5ed8bd13455b3622996cca37746ec4cd58d1b1a226728dbc3a9236d477e8ef899a9f333e64bb554d18f725342987ce2d261d4e667149398adff1454b7f50eda1da268ac1bd83713313b5676a899caa1b54344cf555faabe268299cd3392ac15ea60cb97a8a84717c4a11543d8cda50f299cd5ab267156f6ade9720b023064c26a9810a3bb4774c2a4e698e8e39a2b1dd0f726d95e3620894349e9f1ee4ae15473aa1e6462bffc2df2ffd55262f5874128615ae64d089952d72485c4ca89970e6257b2b5cc9a30d965ae4aa49441132d3fae4ca85eb2711578612395e0a8db403ca3656efa85a484a823cd9f1b42531420b986cadff116cb7f5941b28240daa63d4c7208e5bbac6cc285007e118c11e97dcaa772fe499c992f30653c3691597e0a5f7301c97a8c049e3b38fc71e8f1caedf38d471b8f1ca4df268c439926eaddf5bbcade4e719336065c81d8e70ac0f2154b0357d38b721684be957bf93420a0cbdf592fb25e61b29f0c03f06fe091c9f089f52edd46ee42793a2a90b04c4a424fbb932e2e34a638fbab0f361e48434ec9af4e340a9eecba927b93dd636589a2ae432fc4b908998aea30a04172941caf7f5efc4d055db8d96576ac67c9a3076a147cc674e6b8526147c735525199f6634ab1fd84d315d391e4cd837f00ee391aaf1d8f52bc53b36691833b1a495e9665897a4b113348c69298e306760cccc445721b0665c82803d83330f1654e19b95bca71f2f8c9c757bf88f65efabd2d08f2f49562e4d1958b32a5635691598d4a9e326841d494f09cd31d0473453b1a76236bc8034e479336091c26992e8a01311741b89618af47265c7d094292a3945fe4ce917f2f45611601f845d258e611415d539b8f4a24da910c6a524414dc69b8874313294dc6c8a899d26e24e6c4cc819309aa40247228e411c8e19b476685eb13293b363d08999133a114c8088725323e081c76693d106ee21144318994a7374e6c2f58994a73704d44cb866d0e7e391c7208e45322a4e6c8049371267a18fcb73899d09aa114c1d48e431f5258fc8cb921b24a21eacba88ecd27a20ddc4228841263e3dd476482d5237610dcb3f92faa6e326748048e411c8e483c4cd533393322fc48999332a1db147c87650098cda390409a8e45132e40244ca9163212140269cd8fa913361e84804899b322a4dc44cd866d1f524e6c78690b9262a) (q (ReplayFast.packedGroup 6 0x5bfc4cb803f2eca19b4a8d56ff8bd61d0c32f9010aa8f551c913828324565bfc7e28cf9327a32a4b5c8ba1183626746bd915d2bb6518cc5e899731d2282c28f8d39132a2c847a897652baa564465e962f162261649b1847320ee5c746c694c92f4a60a4bb398bf237960ce43187a1244e343cbef8ecf302e60ccc38936730b252b4b8e972131a653248ad58e9b17a5bfcaa38fc5050626744cb8995197a306cb5c8ba1195264f4915946322062c84aea919d171e635c84388630bd63634aed915d1af61e849138cf91a1e5f7cc74981730664c9c1e083c330b254dcb5c89950e86117401f899d12a60a0c1bb93f3326e0aecb2682e7059261c4946857d0cda3ccc9295537ae3a34e4c699536b1d348ccac94f51932a17aca8a86c329d23d44b255077ad722e845c78b2131ae575460d9076b0672e84c1995912a2a62c2ac9d7651329467665e9362b17b197cbb28994a37b4d9c8de56ff9342267c23982832dfe268c1da8995317a265cb179764adff551c3d0899f08e60a0c3659407132a533e3659441299d456ea41965722b6345c9159828b17b1cc432f87430bd61c927e2c9a106fe551c1418fc5007e5d5c76292bd063e2654c5e89a32dfe46749578a312106564c0fe95ed132a0c841bf97650cda63a406280b6a33b3f141bf954705063b148ce93e12eae26542f58743289a267486689532892117401f950f0e4e4faca198733249663a48428fb32f76218cbf498472cf562f67e293e1133a576c8ce4fc5932e197c39889950e8617ac392519da33a268ca2a899ea33b267c23982832a8e1b2c3d69407233a1174b898994a33b65544cb5547aa8e268283bcbf120ed551eaa382832456266c1bf8cfb327a32a4b5c8ba1183646744d18fc5132e2e3c9f0803f08ba5d5c76296ff133a4af48ae82e1132a2c842f588632f765754c6b98bd0a36282c28f97651a7219b47fc8cbd321611cc9b18d8d281a4abc36194b52b2262ec9ad98592e4207f4b8e97a5299256dcc1497a128e2343c9ab540d8cda2654a878743132e00fc1bf93eb281a63a4c399412b2a7343ca57959130b25c74ca998d326ce4de4c2a902b2ed662bcba0965729065ef4b1e95bd299152be4b68ec2b17b266c1bf82832a8e46744d18fc5132e2654b5c8b212baa2e845c798d7317a0f0c99391032f76218c2f5803f257a0b849f0899d22ba3b1411d8d7b2dfe5d5c22e922b19f664f46548c1b2eca19b4a1e928d08f20b24c9b8cbd1a724d8ca0692af0d8652d4ac894af317661640fe97212b6e5e94a6494712c764d9c9a6540d8cda26543a18997007e0dfc92693eb0e6663a47d9940d308e517434690dcb17b0a0c4cd8ec5047663f48c88e2931793f164ca865f2ec946764cd86cb2bb61ee44ce824708a646dc8d1919caa8f266caa389a328aa267aaa3c99f08e60a0c36587b9280e65544cb845d2e262652caad44113294d364d18cfb076a3634915937930526154c42934ca2b7456cba08d9f1faa6552725ce4b05b9495ec16922b30515746b4c95d0b01726542be980b28b93b0e4ca85eb2ed1602e309990eaeef0ddc01f82812eed42ceb9596c89eab3d548594e618e865e6c8e68e609f7b197c3a18fbca96b52d44d1565bacb6268275fcebf135965be4cf94bb250a043ccb74eeb81064a4a839c87d20e54a8622f82b8af6b1704bcf4f57932e2e347ab57b3af661a647f797b49e533e9ca708f28b0e75034c3952458f425f7aa4ad8af1dea45746c794b6a5cb5124b6650e5a1ca4b92a9dd8d7200d46664ce845501ee4664a4e4fc39f86265a83bd0772a765254c0950318afe412a924d249134141f643189991ea247cc83e524988e649227dcd0d72fa65e7a7e1c5771f8541f64cc911f20fa56d2c97d227317d3eee5908b8d31ae3eecc97572da2ea20faa9dcb21203654ec4ca592f96422654c17992f1fb9596e1d4965ab09748f4bcad4292f294adec1492b72ea544464ae9110a9c762bc77a9631296d4eee6d1963127754d5e68b93572cae3f3c812901730d26552a9bd4832a6d402e6c695f922ae49f2c0ad6572d4b5d04c5751bdacae46f2a9bd3672cae54dab18d6311af9403e7ed900ea10f4f748b35537ae823d2ca9b5007a00e421cb529814a56f3c74bb797acaf7b520cc4292272f79623643097d8a0432fbca3451f3a3e62652ca9d0f7302e5e946918d252c7a654cb904ec9a3d23b22acad2272ecd562e8608d8d296d47368e68a171fd9456eba0937d30aa3efcbb598af1dea3684a62915b296d46f6ba091bcaf070a0cb7a51bda6fa6556c57956132a954dec5795612a6d4d36b2b934d2055441e9d793b2a6bf11bc17182daaf7b33ecc145961a96e3bd28f6cda323d95e8668797a0adf7401cb7d534dae8262bcbb551dd97b6477499c5015a02a4cb4659934caa2b3c5478d9514a16f268c78390b6aa634d2ca98911ca7bb5754ca893dc9deb36a477a51ed9b5247b29a4cda7269155866d39560b15f369c77a536f9b06364a847ccb3211d61566d79854a70336bc9c053459b5e4d12c84d90926dd5e86bd0936ea1ef43dc9b7536bb2124daa9b6d90926d95d9ebd0936cb06760ccbb357a7af4e62bac82d7a71a096136c268d049f1719ac7c5509ba232426a8eed1dd320949ae935899ab1c363844d154d7a9ae6582855d1dd21555506a6b9540a9d325b4a745611ac22) (ReplayFast.packedGroup 6 0x26642e291a93139515e1d4829328ad3d36c85944322e6627ab8fc99f0b8a266427b8eb12e3d4586a0494e11f4e18d48b058fb851250247d394df0c523e54c9591c2adbf5b7c7d252fdacfe25b44b292fd133d525e1849057292e390c168558d8b7a266c406958d31f63d347ad92351f45571e4d1896526c1466603d9198a547268c728905aa13f548cbcf538f933244cc5f88bdb32a24ddc898938e9d23268c36989650f5a3ddabd9d90b2f655e164cb845d2f095dd67428e832d153a267449774a1635e6c858964aa52b265c4ce845501e64a54748909eac7358e49515637840e07fcb1b5249acd24922747ce8f22b145061038726ac4332a4915902326c554ee80d8ba1248254eab1bd637132d4b7e96f8e4d2c415bd6b5b873f2dea45029d3d37729564e9cae3983ea71f406c9c752fba5f65a1ab7dcbdb32a24ddcaea94ab1742265c5c6924131ae5bea91cc0e92896030abf3d785209d540e14e813b2a05604ead5946930262f6cbf3995eab7f643cadf9238a0bf00e482f4e9f8cbe3a7a937c041132e07fc937929c9d3f19b4b07544d932e117401f9296afcf5ae45d05021a04247829a2cf3f232d38c626a8e309c97395c725510393424dfc8814e939d1a3a4a9ddc99b06e6477a75bd7391d6e63429b7d36f1dea4eec9a24ebf8102081427081b29dbf3b7c7798ebeaa1f0ea4c4c56a189aa5a828f6d74123d95c7e8b28ecab1d326746bd94c531d151ce4cb81ff007e50baac5d8af2b163bd2b73c3a90e7e4dfcaad933cac0f581cb7391ef13295b9e4d0899f2c0e2664b73899708e60ed4a39866d2f0551cebb28994ac0f26848ad89950bd6581c36386c9228a51ccb8f89952a1e0ea4aad9764a8e7543cb0386c70d9626542f5915b133643b4a39550fa2b6581ca87884f0d8e1b248a289950bd65eaaa87d6070d8e26542f5915b2a1e147ca39550fac0e456c4ca86c7133a1b24365899b255e5c6c4cf979f0bd6543ab03d15b2c0e5f9c4ca87430bd651344cb884f10c61e8414198c9286653c2b8fc51f2a1e5c7abf3d15b2c0e267442789950e8617aca2689972fce218c3d098c90506440c4cf92471d3d581e4ca85eb22b6266cb03901121da543cb7e9918a0230ea43a1937f2ab64842b03d15b133a581c4ca87430bd6218c8089327076a267cbdd9247219a1eecbe995c50b823e14c2386f72d5940468ad899b132a218c4ce96070e8617aca2689972022543cb7e94330e4e646428f962d05fe45544cf982b2fb265549238fb92b8a17048c598471e721bb437795050d1a1a1cb679369213943364ce90cd2c0e26542f58743285a3e8c394857f0de21bd48af96acb2ab4334bcf57edb05a501ab17d2571a2d3b8e65e95e2a7634dd49d85407a45658fa985d22b26d541cea4196572e8262bcbb58fbf2ac24de49b3922b321146fe2398283237d3d5e5d08f56a4df276c94b51edaac252dc8f6593d8a3e4d04a784f2b932a15f4795945cadff55848f6d1ed2dfd3e3e4d098fd1d42511a8adc9a122b60a0c7c7993d1f165d944ca515b9f1e2684141915b327a268c3e186cb133a49bc4cf847320e64c2ca038ee32c5e5fb44ca4ee39dc6265a7c7c99b1f1e4f844cb993d32aa268a7c7c99d1f1e456c4d08283327a268c3e1926f133e11cc365930b280a501c43e962f2fda26527c7d93d134626748ad87c3132e3b8e4d186cb1dc63e3c2f795f2b27b64f44d0845d26ae1b0c14194cf141653a44cd9397132a5c4c74f84732a375ac44cf54e9a2b6533c4d08a0b327a1ef49ab8283060a0c0c95c847329d2267aa67d15b327a1ef49ab8e95133e53a64b6899529d23b0ac9ed3572dce265a9abc99526ae268422e803f327a533cbb2866d2a35533e32f9765132964f64ca89a126ae117401f82832456456cc9e8ca92d722e8460d899d1af6533c50084b1141634e43de85eb10c65d94c64950f0cd2197c7fc93d1171e11cc15d899f1b1a0b9c65e93632b225f9c7a897e9282633e488e876f29be459ccaf9832ab2364f491589a105065ae4a678a0b26ae11744ca915b14025d947fc803f0f7a218c2f598c927a232f49b18473133e26748ae8d8d0572197c69c84b11a1e32a45d08c1b133633ec18a8b211a465754c0b959130b23f145889076a99f35ec4ce8d0f13424d5c22e803f050648ac8ad993d19525ae45d08c1b1d2a533c4cf8d8d22ba576cac992271ea232f467c9363302e4474ac898592e3a634ca41937526f261547df976b315e5d04b2b8d392b5a0ddc184830720ae53e415d82cd1f95564e8ad93572b262e3c74a899f133a576c3de915d1b1a26841418d7b007e48acc9e8ca92d722e8460d899b19f60bfc182837f060634e4c0f98fd1f9649ec5909327233a32f4c6b94df32a5564e32f95929ea30c647624fc5af4a3f129abc9970e6257b44ca4fc5a992520cc1496571a2e3f12aa3d8f91a1e345a7e2d0251f894ec69bc98f92761456e8ad954723de2652a67c9a1078646428adc9a10506551c4cc86c3133e11cc8ad89a32bba2654b7e94cf211a501a8adc9a1133e11cc141954713325b9c4cb845d0d860ed4b898994b17f62fcb2b8fcf22b658c49ab4fc59f9e61a480b8fc4b1d34de49d8d7411f8b61547e258bdb0d262f29a2d345276162f6c5794b7268a368c9d8d3b11f7d551eaa389a09f8b62bcb7fd76b1f7d551eaa38453132a))) (q (ReplayFast.packedGroup 6 0x3eacae2917d1cee5b92a51d50d0e7e1b4c4b289952aaa48642f5886329463d4c9069388a6131b4c4b29308aa1b4fdc5d0960717b63f6c898900f183661649ac89990326147ca86967f29a226545908cbd2ec646b49a09585076a0ea44cf8d8d133a35ec4b090cb21f645744cd8cf91012203440398b0a35b26543a185eb1332064ca86967f29a2147c14991ad0526265443193f70e8617ac92c96992a0e581c4cc913318362f6c5f88b212baa51a48f08ba11fb644c4807985926b25d8c65e950503265434b3f94d11a1e07fc28f82ff20ae39f44cd8cf901d2566c91398172bc65514ae9899f1b1a520c84990fb2fbe4a6c87f8d7b1012613cb688b8f31ae58bc9d851adab0a4c9c1da83a9133e26744b090cb21f646b44cd970b235e4fcc7b394df2e5d5616b3f90df12c25612a83c1350142541aa86c9950bd6218c86d950d0f7a218c83d82ff133652e49fb874326820d941a596071332064c0ff9805093e12d4a0f84b505fe266c184834b0a3e0a4caad8f8f212e2672a0fd2110db61b74cad943f2446399422e803f283e03c4bd9815ab00b54343de82ff27ee0d541a5851f0526218c3a185eb2a0a266c43187ff0ff2429c83d8cf92c0e60140ff91ab17422f6c7ed9131201e306cc2c93591332064cb4c96e1164232f4bb182d108f211cc7cc973d1f0d54369fb8ba12c0e2f6c7ed9131201e306cc2c93591332064c28f8995164217ac3a18863197a5d8c92c950524be46a4a8688630e8617ac14987b90ff21ffc7a9920d21721dbc881899eaa1b4184b7b8cf913365a843d087ff20f63e1e4cf8f5321fe3e1c6c68d7b316362c44cc913318362fc4aea946923c22e847ed913130b2578cc4698f51a1e489c405930b29064ec468b92572666635c5c796512bd95bde0c981ff0a3e516426c94212b3e45f2b28d6512da1483628f872120221a34347899d2922483284bd8c10a3e0a4cac28f55a32a4fd443992470dba42e48b9942d29be5182c0cc87b3031601622d9804aca7266c1b99652ac3b25b4b2f961ca277268c4cc899510c61d042e28849109e266cc6d82ff09b24abc89d53f7a7ee485c4d153f7a7ee26643698965132a486443187411ea94fde9fb899d212e4abc8db818f03224f5cb7b53f7a12e064c4d187b9255e5b6c7bb899f2cfe045c9fb950d233d4f9601f8f70a12f5ae40ff829327ee425c4cf959b319e1ee49f28e351c7638f403d95452e7639944ce91af2cd65ae471a8e3d03fe38ec73291af133e566c9fb98cf022e0a4c1ad835906aa4104a4097b11cd559aeb35899f260e045cacd847b27ee0a4c0ff81311f4259a4a86825d09e25ec494282db227a41040a5845b06d20d348e453e5932a425c4cf959b27ee633c9838117052604c49f28995212e267cacd93f7319e1ee408b847b052604c49118eb730be567474c93272cd24b7cba29095210a5ae44ca9097133e566c9fb98cf1d6e488cace825b0f72045c23d829303fe3a2c0db931720ea267c12d87b905264c9c1da966927d258349318fab255260dccae96750db63af472f82db32b60d1c95d5075a0ea4c4494290411d760d6416d5095933e0d641aa83472e5e5b2c84a97b12d694b7e4cf825b1c7e0b6c96f8eb32cea4fa48d78941218e573a9f2d3e5260600e40239109041a5acc040807513363e84a43950d27064c04278838722f55ace01c81ff2d6638dc14997451e9e5cfab59d6b306b63d3ab59c047007211ec14981ff05aa4e0c72b944b2d66030a981d6b922ca3e94981918d01e2452c4ce566b813e52041b19057208259acbd89398a39347240614e6baa1a3e82b59c34d22e53d3e1a380b89d33267c12d811708f60a4c74c92851e9e3aec36d86dd05b6656c1aa83472d654c5e4cf825b052606f40dd951f2cea59a416d8355262d452eace914aa12f4fdc14990971cd62674b6296f6a12f5ae40ff9097253a11ec9fb96b903fe521401f837708ba4fdcb5c81ff02624fbcae58377007e4fbc22e829303fe488c16f959d304e580411b9582ab974f940ad93012b9603c4a438fa1206e40244cd54859346521473e917d210601d404f8eef2a0139ae8d78f29235e147c73584d913364fcca43952d08f60a4c09890852e5e5b3a794cf2913454a7671a8e3b1c7a399284bd6b903fe267475b80f708aa425cbdc559f934601d4184809f2a0206cc0e09082a29700fc911915b03fe1174098815b27ca55140c9949da4e6268a75bc99d30be3adcae896c49d6f488c4ce8eb72592268c271899b282a1b6c36e995b13294b264ce845501ee4b24a4e56c5933a4c9c1d4923d134606444b087b92d8a452aae8c99d08aa03dc0ff829326e24fdc019951d014226540ad865f2a0e1d0cae84eb5850655f288dc99b2076446a932d22f035a46bc9579264ad975b2c75a98a2a22324148884e519346566c728959ea3bf3ad48ef56879272268a988c9a324ce416c988825b133d48d63dc89a29e531ee482d569d932e5a74794558990c615f42e28606acdf32f4c7a51a786f64b0c8d380b6a15342a434f94432cde53827aac9990f7217147aa5647a582393cb239588b0fb26542e298912c6651da787c9991e1e61f2a32d4652d5541ae403885f20d558be999962eaec348acc1450ad932a26642e28f5b235242b2ad7c99d3286537cad7509fa742267447e87a1213e5f7cbb04f5b932a) (q (ReplayFast.packedGroup 6 0xd94a25917d1f5e3a8cc2e942d0b8a16ec50d899929ca2654a7892392bbe027c0508365289617144cc85bb1e764fdc7d7942d0a3e45f4c2e92af0e8617ac79e829309b2266cc3184d913362654a7892392bbe027c05089cd289617144cc8f3b1f5e50b428f917d255e43e414984950db642e4cad857f24465d5c8b2929b250d618ec67899f25363cacbe5863530c663b2a72d66529ca249c7a0929b28a5577ea7892391e764abc28f89951e7a16ec50d95df309e0ddca0b584fa4724abcaef94f11e7607fc28f899521f20a4cc27941320ae5404bac9665213e266ac27d239255e577c4ca94f10b8a26642dd960703fe147c14992cd1c7e38f47db94713166613c84b82ff28aa5bdcb29899f31823d5284fc6db32b5504e09a9518a12f306c9fb8b212baa2e84843960717b652acc2c90f5132a53c42e2899922662fc4a3491e12d0616ec68792391e7635ec0ff851f0e8617ac4cd8cf9212e605ca48899f1b1a32f4af194832762345c92b933331ae2e3cc0595232826427aa0bc1ff132a1d0c2f591af09b25c5ca0b899b0fa23baca48899f311a491ca168f791f92504c89188f9308e4b8aaefc99529e217144cc8a1b2c0e07fc28f87430bd63cf414998e7244611741bb803f2fde602ca2497570576577c17082e313364b348d784cd1ee2643c8298fb51f4a03240629253135a5a641c49507318d4b368b281ff259a399291cd60703fe147c4ca87430bd653c4a48899f206a4c9c1e083c3289648e4336865f0b8250b42dd944f248e064cc73922308ba0ddc01f980b289256dc7f0975728124b8c8d78e64a47326543a185eb0e4140d64ca87430bd640d4390589987526264aad92af0e415d661b980812eb202041498373132a3cf4a7890f9247226542f594f121f2581ca8090e909b245f47d08faf23024f349f793f32c0e4fdc4ca87430bd63cf4a788293128250844cc8e593142267cbef95772536620c3358f2aa7df599497b92af27de26629e6d4f121f25404b0390e91f420dcc9e65239a4724c9cae38999230a59a491e899f133a5dfc72b94f10cda197cbc2866b0cd25ed44ca5785b1ce5e14ae64e57aa26395a91cc45d0526265404094f11e7a48e44cc90f9230a5444a15968531ce00fc11d95ef05926522bacc03f0185544e2e096232f3e4514b3e95129caf639c911845d007e08ecaf7919f1f42395c0749758ad0b268c4ca85eb24261b6ca788f3b255e5d941498f3d06e648e44cc976d133a544498f91451c9e4a4cb4295132d565d7c9e99325235e1fdc933576d88aa5db4a158fd8a473268c3a185eb0da62594a198f77133a115494854218da64fbe2df96eea7d7077403d92649e7b3cf44ca8743107a4f1c91490d69e7b1ee44d196071e7a1b3c4cc96f70f42266a79ed0d729e23cf43dc92af132a20ec3de8f091f525aac02093eb1346147c1b984d927de59929f5c7a113355bdeb7b89a2a9e353c44d193eb0db6508441a91a921195086a7889a327d61b2c0ff86d313321b7436d92af132a1d0c2f582932842266c91c98b503b603c403a9159235e5a9ca7889a327d61b2c0ff9239316a020ca1080f1255e1b4c4cc81db22b246bc76d8fb513361b744ca87430bd64fccbdb8831105a46a4a82925f21724f4c7a98f7b25cd5a9e4ce96a7105a213c791925931b20f1cb4c94292ee6541c7d056a7aaa65124cad98e6a473508491c899aaaef421407b9576a47353c44d193eb0d9607fc36989990dba1b6c95789950e8617ac431995b2352497c85c845d06ee00fc7d7916f00f65cd40649238a84353c44d193eb0d9607fc36989990dba1b6c9578995231e5084cad98e72446485418f96a6a8434faca7889a32bca267436580810da6266495781ff231e0dcc36e89950e8617ac14988632352496492f90b927a65a64a108faf1ca259c492391af249939464cf84731ca240f47d0944b29023cdca08905f214e3e9486a8eb931164d4a926d93b1e6d4fae4ca87430bd653c44d1829327d650cc3dc88632352497ca18924d13360dccb7c924d13360dcc4ca87430bd6218c92f94f113460a4c92c96992a0e46a43dc930928664facb6d899f322e46bc4a197872d86417c07880e9207a5b2c9358fa524920da49df5917933e11cc7bb967f06e6268c9319917264e4f4c89e83690a3a0d6428c925d089e50fc9df8ead017a65bcbc68fa4adf32674b7c91b7133e516c94a90fb1cf6468c1b48363218a4974a1f992ca49b53c44d189950bd61d0c390924d28620a4c43192592d32541c8d487b9261250cc9f5938713461ee4b7c8f8b133e3b44b8c8e7aa70f2674b6d8941270e267cc8b8fab06b24e0c9d257199f5646bcb8c80f72a3a266cafb923d12824662984c9950bd653c44d1899926122594319907d25dd53c6a7894a32682543428f96b7255e5874a8694a329e25adc36886cf30d64d0409981ff0a3e0a4c4ca923f10c615fc86b98f12ed264447d796b11f6a3dcca14944b133e2124a8098eb00ea0ed49e89527227661127b6c73f0c663db49788f691eca1a74a219268a9e317ac4ca586ba94619b4a86986b1329528e28f8293294653c44ce54a3aa1a265443191a9294658ccb58962d133d528e149950d132a218c2f593892d32541c8d4921929461cfcb03851f29e252444cf96b1216a25b4b2596f72832266ca0487a12dda43ec7b294891f46) (ReplayFast.packedGroup 6 0x64bcb2b8fcf22ae489c43192812786117c4ce8d7b1a1e52e468b98b3241640947a58d8f3179455e9208ba12c0e44cc0c98bdb1a7238d471e8fb32c7a559c03d81dd276e5a8cc6590251af633e49bd9157267e482c6c7936e9cb31b4c39f8720aafb4dfc74a54a583262654a52957d076a4dfc27b84c71e7a265c72c899b290e52444ce89410f4a455c149865f247211cc3a1931521225f3491489230dba218ca5c920b2e3e15fc2be96592a6639d431495692c355c7e3a1937f23565c7c7eb90a92ad9482e4ce89411f065e6c905557d9e7a265c72c899b0f4a4dfca4883b522ae0a4c32f923908e6265498a97cd2452445c49186dd00760ddc7d8899d1282218ccad957d289263dc7b39599016e414c1ad957f1c95529679e89971cb2266c3d2937f29220ed48ab82930cbe48e41a58365132a4c54be69229222e1b74cad94a51f6255f4727944931ed5296b038e591e7a265c149865f1336521c4ca93150f4a218c49194b9093e424482e835508e613dc1da94a52aae3ed47498fbd297552961498473021e555aa48d37f2922581c9bf89970cbe265427b83b50326396426a94a5323e40444cd56519012202cb2858e792c22414c3d5011a4720d2c808909124521b7482e995b2a815f364939212aef3033cafa50a98cde42a2c3cc99510c661e293bc62324ed5d2e4cd837f050626741d48453048e5d2cc0197792589620e402876f3105486690c97cd2a09650eafc9942aed326644ca8f5f2ed1473e4cd8809239d431e85c89a2a2d3063c8b4550989b20bfcb3f98ff2a12266291cc5eb13294e6e4a0939aaddb1a9435096eca6df4df49b754d9933633e491394d8a2e3267c23983b5239603948b8849322b13cf61498f3d132a17ac3a192391346431c8ad98e7244611741bb94492eae07fcae8899f08e65c4c95786d3133246d48d7959b264e56fc7da98b5231e5c344cd905330160da494055bfa18e1174ae8899f2b364c9c1498ff306d256faacdd0c722b6488c1bb97572e264abc91c89a30da626648da91af2ba2267cacd91650db611ccc73944908ba4fdc4ca87431e7a53c487c82932f624a247eb810f1f4a5cd4b8492732cce56fc1b4944b28863ebcc3b92d2ab7f07fc22e8377007e0aec91195bea4e7431c91183772eae57444cf923913465c4c3698999255e53c487c91652512043c7d2807b03fe00fcba280b8ae2757444cf90c706ee5d5c8ad845d244648e44d189951e7a0a4cb8993272b8e498c4cc91af24e646d2b89c4732e25574691c95d12db6431c1bb975722b6488c91c8f3d2ba257044cc92af236a46bc79455d1a18e456c0ff829306ee5d5c9119239134626543a1899d2ba203dcc6c8e9f24224abc36989992d465b14b9d807526325e547d050c78526431c1b492a327ee26542f592391346431c914836903fe1d0c79e94f1247a4c9c528887311022674a10945b01ee556c4cc94332eca4b4caf2891727d63d24782523d932a17ac91c89a3245253c491e899b0b82656a951c99f2e8a11cc8b9523d9e7a48e4ae38999132a17ac86383690142027c0ff8293010248f44ce96db255e4a8ca788f3d2472431c14989950bd6268c0ff809f01420da4ae38999010248f44ce96db1e7648a423985bb248e2584bda94df285a5cdca3052a3a2e60d944e689a31e524a8c7a198a2a47b48f4bb650c7a472268c4ca85eb1e7a53c4863899f213e2674a9095e51da240b43a1943303fe2204393942128625bbc37a971913315486863899f2472268c4ca94f113361704a90995a9e0b1d0c7828f090cd615fc3c495232d56412c90f926ea13f48e4863899f213e48e44d190c7133e21ccace899529e20dccb1197b50cd6544a84fd4631335431e86384732472268c4ca85eb29e20a4c84f9239134653c47bb9239134656740ff803322ee0dcc05c5177a4723ea40ff89a31e7a53c44cd917727e6250479a93e527a61fc49334f779eee266c8bb8f352cfa3c1c36d916aa13f267422a92292e263cecaf2995b133559f691c89a332b626527bbd239134656744ca94f121f20dcc7bb92af1e761b4c36d91d313324514acd8fa11f5e59f485c4f77a472268c4ca85eb1e7a53c487c8f7712ca2664acd903d27be3e847d785c12ddd59f6b3e96aaa18f07fc91c89a3132a3cf4a7883a3133a5674863803306ee02e2863c9a3264e571c4cc83a3133a0edc87c9669233e17049ef91d3218e266c84f9262a4531b6c9145239ac0e07fc28f89950e8617ac79e9239133a5ce422a84d5075203dcaad97972892626491c899d052664f2c4cd89924221b4c48e8725255e2664afb9629245a580cbbb5239ac0e07fc28f8293247213541d49035255e529caef80f703fe4abcb1494d50da65edcc8f8998abbf64f493052398a3e2654a78829327ee48e479d95df1f5a5ea41e18fd72b461b4c49189992b36267c94d987725b21dbc7d155a3ab4646bcb0395df21d2266c9f983c301d204cc91c92af03fe265479e94f105261714bb995a32bbe0f0cbd48e2f29e248e479d851f132a3cf414985c50b76286c4cc81bf21be0d2c1b294171f1d5dce4cc81b72ee65cd4af39552ab47577c1e1960721d25ea40749239255e07fc4ca94f12b4658a48ac8e852f6e4bfc72d954aaf6f020c4cd8f3d0526579cbdb55dfa9e248e479d92af0a3e4fdc4ca87430bd60a4caef809f0142))))) (q (q (q (ReplayFast.packedGroup 6 0x567e8ed959ea3db476c8f64e599cb2268ac73d8e7134552964b289a2ad43476cb5058e9a3b663a2c5fd1db317d5bfe8ed96fea763476c9d85073a3b641ca7e2d1db1f8952d68ed94b4a22344444d15855a3b66152a69d1db29a555868ed9560a5c34b844d15681a3b65a02b22d6451345426e84d89a2a1c3476c87058cfa3b6633a876d1db21d95a26b4489a2abcb57944d1571ba3b65c6abe8d1db2fa1420e8ed9082a38b47144d1559dab3a268ab09d61313454fa69f489a2b28b1ee44d1539da73a268a78fcf1f1345565eacb89a2a1e3476c878540ba3b6502acadd95b13455f8e8ed97e2ac93476cb2458dba3b6636a8f3d1e7134551668ed9458a927476ca495365a6ca268abfcd7f913455e1ebc389a2af135e244d1547fa3b651fa97bd1db25ed3b9e77389a2ac4b58944d15121a3b64482b57d1db2d5d59968ed9664ac2f585c4d1561fac3e268aa08d41113454b4e96989a2a27f44fc4d1553faa7e268aab5d56b1345433e8ed90cea1bf476c86f52ffa3b64bfa96bc7c5134550f652889a2afff21ec4d156379102268a99ec91313455f9e48f89a2a7371b744d1555f8f5a268ab71c8731345606649e89a2a4c3476c93057699106268a80cc6db134541868ed9060a5f3268c4cb9487132a147c43185c523524be4b3f899d20321d0491c87a126fe267c83098c32ed23db43af9632a6ff5ac48cb550faa1e268ac3dd829303553ae8ad89a1047a19b4ba8828908a65e4ca7589a1032664548cf54ebaf72445c4ca5877a22e26527bec5bb20d542e63d2865f0e8642e42bf904b0d4e3df4397873730ee4734bcd91db29d62584c3d905310be44b44d788c12fad450ebef8fbca6371e944b0865f0e8653ac8298fbd263e44bc89690b9214e4c6c8a19564a78f60a465e94c8a3b7476c4d056d98a2e5b62b0ac5bb101a4e42c94c5eb269e1cbc7ce581b9a1e489cc0d590dab6664327cecf9d32515b9e4cc86d312ca1ee4aa451dfa3be4b02aa4c9950bd65da28edd1db13325524b73899caa935524b0a83b523b62664369873f278e265c4b2937f08ba606422e91db13324dfc98696e30506557ac0cc99b0f4a60649cd8fab0bde5b8cbf39344ac2b476c4cc899f2c2a266c39f933d0da625948eb88730c7e581cb1b9549132e00fc22e837f23b62664369896526fe0a0c91997ff287a12dc96b9945319555268ed89990da655244ca51dba3b60ddc8ed87b9294a267c4b08f3d132e55f4439919526fe50944a093f5290e197c7a0905d093a265443187432f3663ec7a285bb101a15fcc41505da94a267cabe887312c250944a093f523b63cf44cb94871e82197c3dc8193132a218caf687432fbe4174bcd96d129c23e9c880990b20963ed48539699206e4fb2846d08522c150968ed8f3d132e197c8ed899b132a581c26c82ff2776064ca1291db13360bfc9dd9449132a020426c92c1211a1ee479e8997294a267cabe8873232a5f0cb0491152bda1d0cb55867725d550964cd8081222e591a975d60713360bfc9dd808103261c8439292eb123a5094be7508da3b63cf44cb91950dba50c43a18994ac8f56ccb2351db932a476c8ba9688a3b7581c8ed865f132e064c84684d92c4a49361bf924ca11b476c3358669211a46544cd93cf10c621129e7c2830cbe265cb03937f279e4b3424e8f3ea3b7476c6bd960722662f6c69c94a5133e55f4439915d232a306c6c6937f1cb22fc44b089952c4a5a244319229242642446549175123a1b747a0922b1e3e408c65e934b26c64ddc89898592e3a5efc4ca9625195252944cf91950f72484c65e8c1b2c0e39645ed8863108a2c449a5937722626164b8e922b20464d8c78f957d10e6258448e8f412d1245d488b988d17e2476c6bd9133032634e48ae8d8d09b25c0c952924d210a265c5c6924127f2604c8f094c92c7e5e849b393792a9e509c67d9829310a595cc5e980f30ce5d4c5909028af7f266c67c92272f7e634c5d0911d26da51a49b391e126f25324c14992f2cae62f481293b530ce5d4ca949031258e2e3cc109754a84f1f644259426aa9f2cd4599954f0c264582926c1ff24994b360c982e505be4b32818c743290e19e43398675206254ca8edd60709aa53ec9bf83a92ab6064c8ca89952c4a218c88b8f1f23b65502abec9950e8655f471e8e35133a0ea48ca937f0326135403d955b0e4a081c82e96613021596e88b91daaafb26544ce91952afa596ca2b97ccaafb5894b0388631e3e1354a7d9540a8af2674b5c84d5032626548ca937f0e86515c392899b040e0dcc17f80811ce6509472757cdacb64dfc4ce8f95294a267c8ca89952f9a2584abe97330e86642c79594bd1f4e16ec43198f3b1e61ffaabec9292425596e4ca899d26fe19b4970965aa71b4e345d08c1b32be401a997cb8d17422c449975101933e440483354a5a94a581cabe899b01020ed49bf84d9132a5a248ba92331d4e42448948e792bed3a9e9bf94a52afa266ca2a83051d4e0ed44ca9525132e48ccb4491752c1600d484891291c8a458abc0d96f1f4a3af4bc0557daafa17ac4ca557d850648aca5296070f4a55f44cb948718362f6c5c6902726ee5e3ca55985921ea490432f8ba11a7211cc1da937f1622657c9ea96831cb22fc4999908f132a2c8488b94370e865f3491489230dba4c146548cbd30ce47a4bd3984d2b2a) (q (ReplayFast.packedGroup 6 0x3e72a7fccfb1a1e43dabc5cb8d32bd3b664cc8bf11db15f46a3497d0ae930b94ba450fd8102138c87e83dd2f154a4e94994ff2c8d5d3e4318994b04b0dfc01f981f22b607fc80298252e9e57bc8b28ebf2ab160962309824a88b511487c8fb5021648647d351df9336020426c82ff06e6477abe8cc1b23c13d769228f5cb19f267cc67899f09ee045475850e18326135487097d1323e3bfa864c19321913bfeb218fa4a98740e4b9f835b2b3159069a7964129861c92be0d4310e4a4abca6ec20729b942ee9ff90baa6ab32a4c3399051a2e4d54b2b97412f825544a5b543b807e07fc098828308ba50ea903c99703fe03a49034ef783ba06b2c68d48b016d44ae103912aa8e7265ca3998d09cdf266c26c96431cdd60ee0ec983ab02b4d9cc0a4f9da6f23e72a80c09f2a0160569bc98149f3b5a94c2a5815b02a6152717ce2f05fe136428f81972cc93e7ec579854ac8f591c9744f9b9f363e7c7ce4f039e063bdc77f56df85065b7a719ce2d1c66446a9a3d3472ac24d22c2ad34730aa4e0291bd2372e5a4a3ac3ed87d13313cde8ad8f36ae0b5c1495289a2ab131d2cac452b9a5722682760d6b91d81432e86590629e1f3c1c78756cbaf0e5b2c4d15229a452268abc1d783134142ae855933aa3e313dc8f889a2a82b1354a0a89a2acab13dcb2a54ffa9fe456abf2c19323b65f92a20d6072882268aaf9d5f313454c76b5c80e5263a4ab48d793e8a54f43d4bb15275840e49d2b1cd639254d56b6ad6830728c62654ae4910506ba0d847408ea905fa266c4ce9173227e265a8b9c9950b8a1d044d0908922e61154c81990b28563cac239899f2c9651acb085463ab5a0c1c17e899b1d4a3aa41b0835d06a6518c4cf89a1270611cc8b953839342518c4cf8997290e26847198e2d270611cc9c99050ab5b56b44d08361256956b6ad693db134156b667c899b06c256b473191051836343c0509227132a2c843a097451e3232f48fa974520d6512a8fad15b2c422f6cc0b89a122fa3cf4ca191f52466265c5c696fb2a76578ca4196572642510cb198fe30afe642c8258f9529c226746bd957322ba3d2c4638d8d2de541ae8828361132a32f42e2899b20d63c6459099510e823eb491380a11a1e306c67c95c92b5a398c9158fbf17b64ddc81789a122fa3cf4ca191f5132e2e34b7d86d12a763f1caf1936321ee520cb2b9321288658cca328fe323e61e449e4879332163e5c48186a329c2526c7ca90f31339510e3a091f524665e6c4b6912f2886414a7dfc6c332862682ba2c3612b925d144d051dd971a54ea99dcba1267647729a3d3471f7d3a067408307032e512a740c9a11d0226543a080a1294a4abc1b0834906ba398c88298c52e9a2654ae4913eae9b265c22e974d22e64644c7e8f8f2dba50acc85903d1f5e3a8431f8fe30d3a266c8f3964b29ea3da4ac697ca9d033a04754944ab18b0d84ae49745933e5d141448473318a267c5909951132a306cad68d8f2382267cba28473051239fa8e0cf3d23824ad49ed9943171a521c67c86c320362e84b7d8d0f17b661bc87a924131ae1714913953b1c9a32f4bb195e30df61c0c97e98172906301c5f7899d1af64d9cb2b982f2e825d4c9be92572de6606c82394d327722c448834e4d933e5d14919847301421d0414491c127b6650c83d94870616415c3618e4d0d4a1a84bf797e320a644b49c890a71c920b9417182e105be45c4b4c8ff71f4a51740268fb300f6032485f94e1240a01ec919837705121c9410380b7054e4d82902d2051f26547c8d28493299a03bc74b4e4dab5a4f6c68791c1244e4ad467c8b2132a23cf45c6901b30de306cca186c317b643d4a4396fb2ec6605c65e953b2bc6520cb2b93210142415c185899f2e8a48cc3a08d8f05123934853825b0ffa20248fc9849317215f4a219052b173489c67c8b2132a22e3480d986f0d862f6c87a96fb2ec6605c65e953b2bc6520cb2b932124822e843a0869f0dfe2c445f798b9275e495c9da93b329b24ee4c34936e9c9b5fbc4cf8473263e45e41688e4d26be45c4ab282e1206e5a647fb8fd70dfe5174026938b2a3e03248f2821909e65334c9a8f4732ce5faac62d173132d39fe0508353221639fc8b9903d2896266c752948705a24e4e7268ff727264ca2882c30b220941ee2e2899f08e648e48e082892d52429c83d8353318a4e2283dd1c127b61714b5490a7061641ec79e8997290e52e4a70899f2fc611cc91c97ef0cbe1cfc1bb828928f23ed4a7786331fca55941719037071201ec86d9435315a1c92a3cd3db0b8a0c2c91c873f214942c64b6906cb28748e4ca156f3ae8255847df98af268d650e79e89970e7e50c2a21c2890d423fd47f794431f2a63a44ce8d8d3286363a9edcf3d2112265c39f923928614d86c859280a56b0bfc3de94a5256a4c9c9b052b585fe4ad28e0cf3d13360bfc18087bd05fa47049ed9327294a4224b7953dba46664549ed51c19f424ad41d693bd13394ad691990890e7e48e439053db81424f6c39f8035132e458c84494a505124ad44ca96990b8a218ca2f94ef238241ec4cb94e1132a17148588fa7133e51e49e1958713394f6e02493daac23422407b92fd03fe17148b996113216267c7f190b5209a07848ac922f2026020c9ec9064a68f4d1c8ed976aaa1f476ca8750b9a172268ab73d6e71345) (ReplayFast.packedGroup 6 0x3ef2a80d501132a43e43a1979b20a643ea9ebd51b0326442c1e183c128960ea44ce93273296266c8ef851f220a0c2473e849b27ae5fcca8d91df2d72540c8da96a8afe75fcc8858e7d3296266c8e3951b23be442c1e183c1289639f418493d72a324594ca5899b075226743b3849b094a44140c993271cee581c8da8ed71fa6265c9d088fd2d9e3f9c8e18f91129e50e446a8fb31f4a3a0cad48f7d13295fce8ad8377006a54644ca9165236a1d0c4318fd3132e197cad7979b2fe6414c3b2876d11b24b6c17394a905753df64cb97f31efa21a4c474e778cbe3cf44cb510b932a0a4c28f910b1cee4a44ca58e2f2ab63cf44cb555b9336642c23d955b1336197c3a18fed2f36414c4ce8863311a1e849228f5d297e1d94b3f895b25fe46bc9d1927d10a2212c45e8f88aab71d0c28f955b08aa65ac7f489972f363fb4bef97ca9c5f064ca8d594baa36147c17f994b2cfe433aca5c51f2a360bfcca583c109b24bdaca5d94b1c5638baca5cb2132962e8484389950e865754149951b21da0bfc28f8c1b28963cf4b039511132e2e345ed96fb07120e1c32f98d703265154a9d92a728b2267c993979b27761e84ad79142a777546c17f960728aa36344cf851f03265164a5a808109b23cf44cb92390526265443190ed197a0dcc67d93bb2bc65124a7f93a7133a457499392412c0e2f6c6bd8d0f1836117caba924f29064ec468b92572666444ca5791f321ad4e9eb6c994f08d64a32b6cc2052db1652e28f951b05fe5ae40c994b5052651641e183c128963c0c86784f501021364bf7994b329d47de79e96a9a90e265a8f6d4d923d9546e60d951b1742477c5f7960717b62664b54896d133e47dc5c69027274e61647ed89972f1e43d4a3492210df6301c8f096831a1e46ac67c967f076a11cc8f790f70a3e4abc97e8d7b2582489ca4193ad235e2674149947d08be437cad691052e52363c39f8377245648e477a8ca9056a1d9cb858ff51e9a5fd48a4879d2aa55c2e3b3970b23753bd665e937519f22fbc4cc8c1b299260a468b954727625d046cf8da126fa105cc2a83551dea4d24a5b8e352a525604a6c522193325aa44b68293133e0ed428f84732e521cfc91c8720a3df33e477156a9ad523cf44cb56a993325aa44cf863f2582546c28f865f132a17148f7922123b24bc4a878999133e18fc32f9221313a44bc3b78875101a4b72c4ec9990c7e197c91085c50e7e62742bf94ef20a643eaa87c99d075213547f4950f1e324bd48ac80ef20ae3ea4c4e886320d943ee3d090faa23f520c92b968ead535aa488f829308e6147c1da97292582546c4cc873f132a55248828f1910c65fcc76788c723995aa679e8996a23f447c4ca545f90721c9288fd5490a3e266488f92af20f7218c83d511fa23e3f5c7af89992a92441478785c508e6147c1da92c128be218c82996a9312257ac254907aaa933c3c4cc85c52582218caa489990a3e0ed495786d11d46543c96089990b8a0a4c28f88632d523c3c23983b52e52546c8d490ad208a3dbc7b68ec2aa9346a48229548a3574b044cc873f0a3e26542e28863235246ac2be965f1e1e4114c3e947721624abcc6d899ea58326644cd965f13362654787851f1332171417f8863235615f48d4837309b2020496093f7132a218c4cc863f2d623d6a9fbc99f31b64abc7af913921ae1ffaa8dc9990a3e546ca4393f7132d546e4cd89950b8a218c8d586932cbe47647ad98db2a35597e28f896d2cbe5422c73c7432fe547768ee8996afe75e6cbf951df9e7a265c8ef948731ce477c79e89970a3e197cc8e899f076a26544318feb323a267c1da98e70a3e064cc679061053a0d548858e431d593fae4cc8feb2d320a4c12d8ead1fca0d5475d9639255e502c8ed92f8b23b3cf44cb91df1f6e64744ca97af933225b4c528f0f1e3a5ac4bd7591db23a0d5471f8e3d1e7a40dc144899731ce477c7db82d52d32265478ec65f0e864914893591d9c7a38e4c7382890a3e64744ce98571af638fc79e9607032640dc1bb8c1b17b62e348139377132e5e3ca55985921ea197c9208ba11a1e477ca388f1d1f6e41846c6899516421d0c92298d72a7632f4bb194e12cde412c9b596991fca3ab4c458f631d5e3bfc99997ed305a520c9d88d17308660a2c73d90b08e6639c3a18994b1cf3cf44cb91df290e267c32f8fb71eba2652b47cd1727614bee59089952ea64becb4758e1b1c21d0c32f953f0e5e1cdcc73964f20c64ea42bf90b92096240c350906f1f7a44b47be88b92fae26bab30c4532f253a7e74f865f2cc15e466be899d26f65e44ac598549e43081c0ff8f21132d4d2681b908b2d3248fac11c4d930454a5e43189949d1f265c0ff80f11d1e4a5aab0cf15132e3f0cca382072ae14e36920938caa03415ca808fa0a237064c94e5897a44e625aaffd7a52c754dae687936aad8303dc0ff96c12bfd3bde03d8ef6a7e301ec03a93f11f49592682b96489dff4c7c767569789b25a5a90cd2272c7565860679554b0f733e4c3d5631a7ce26729a3cd7b26f662bc9a34fc59af6595c9ba8f9cb02749045f88c1b302647827cecd8d133e26746bd915d1f394c86a6498291a2e409499098691f8a4df4b18996130a94946b2b93212181554668b9550b21358fcbde536ba6d664249139250ac8f3cf469c50c19afa26744cf8d8f2182))) (q (ReplayFast.packedGroup 6 0x63fc67c899b244e343c60d8bdb3296437cb838ba11fb64d044cb8b8d204e5e3ca55985921ea4904890899d265a51fc588995f200e5a0cc0b8d7b23be3c544ca984916423b8ca4193751f6245949158f11052611ccc9581932266363c3368bf1202a32f4bb093af1a2e551ca6c9741296e4df4b7f94d330ae54bc03d956119514cb6b038b112966267c1da851f2a3613dcc7f8cf91336489c6878c1b17b6652c86f970717423f6c9a08997171a409cbc794ab30b243d4920995f200e5a0cc0b91df1f6a5234890899d298a35ec6c78b21265a3b8ca418cbd24ae345c9d8547f8a3e0a4ca8d94b3133e13dcb039121133a51fc8d783b531fe266c82991df329619b40c990df2e0e44948e5899510c61d0c5d09341171a657c968847320f6558c42791ecaac72654ab197f72dd24954172921ca0f741ec3819942a3db267c1da851f2a3613dcc7f8cf91336489c6878c1b17b6652c86f970717423f6c9a08997171a409cbc794ab30b243d492090072d06605c8908d7b19525e94a4193751b1e4de49998ec930ce345caa391eca397147c8ef951b329619b4a59899f076a13dcb03819331fe44844ce947f235e44944cd8377289228e43b28eb51f4e3ecc7d291cb214e265443198b6a24b266c8298377224a41548e794490ece020c7d38eb51f6652848b2996f1f4a3a1c8e58e8d2b52429c0db8801040e517aa59d4b3210a546cb03819329da0dccca5851f28b210b4b6c808105fe433c27a84d9296a0a4c1e183c128963c0cca78f01132a4c9c876899d2196515479e92390cda5b1c7209665222e567ab63c995132e4524aae88fd2d8e5cdcc4f954d29c25b24c3c54b3a9da546c0c9899509b23cf44cb968d2bd953b6a8d960703262f6c79e8b8d132e0a4cca5866d1836266c67c94ed174252cc8d789950e865e6c9228b212a76635c73e93711c863b5c4cd92271a1e33e460d960717b63cf45c6902726ee265cca594ed2f1e52acc2c8b212a762e84c6b951b296646bca3f89951cfa3b8ca41866d0e865e6c92290f52d06605c87f8d8d2ea235ec9d896ed1a2d3b5e76b992303ba076c78d92ff210661c4219835529ce0b5273ecf3d132e652c33687432f36218c3d0951b032639f4b3f9923297e39e47da905726525a840a091d51ff539f697f8e7d2105648eb03951b1dae489c6878c1b17b63cf45c6902726ee265cbc794ab30b243d4b419817248a652c33687432f3643fc431947f1b1a49043d0967f324652fc9998f1b197a423cbf68d7d223d3c6e78d862922c15bb679e8997329619b4920960717b648e460d96ed266645b2ba8d51b1336652c9b882930a3e0ea489083dd2ea24a02a59cf3d3296266ca7692390cda147ca598ca92456524cbee90610936402c4ca5061a966524c4ce915d1af6266c9138cf91a1e581c5ed8f3d171a409c9bb8c1b132e652ca76978f21ea52acc2c8ca92b42605c915951b0326147c8308d8d16425a3a805cd7b133a2e3481389972f1e266cb038bdb1a1e306c3a1979b248a5bb476c900b22ba266c9138cf92c0e2f6c5c6902726ee306c4cb978f21ea52acc2c95a1302e5e94a4193b1278e345ab76c8630e861e844cb863f12da4dfcb769770ad1f54ecbd293c729065a3abeed4b329262674b0397ef06ee266c3d0951b03263cf44cb82933296477c28f97dd078639e4bf292ff1dae59fc27a81dd22ca65044ca8fb11d6a5d3c01d9245297e512415d940920e15f76a8d947f2966524cca581930526477cbee94b32926581cbf783773296266ca76951b03263cf414991df0a3e13d427792f72a3613d4b3f94b329262674b0397ef13361e840c98f3d132e0a4cca591df1c865d449ca86291fa63e648b28f631f6253044ca5395b2963904a5983771e7a265c9ca8e351c6e3ad4972916ea72b266cb0394b32fde5d44ca58e431c820284a8d84ef09ea59fca4983770f4253b40c98f3d132e0a4c8ef851f272a59fc4ce837713361e8479e8997329619b428f84a506aa4a04c9596cd132a3dfc3a192451f7a5a747da93f122914e5678189952aba49147de81fb1f6a399297bd05726524bdcb3281450782027cacf93951e0607ec7fe96eaafbb4bfc84183c1085a10cc73e83551c825f747fe8251270a3ffca4b5751b29659fc3d094ed1e7a265c336990b132a49148e68fbca927581cbf783772a36064c149994b23be147c1d484d522425a84a4994d72ea2114c27a916921924a0482b81fb29d6390476354b3b296266ca76951b2c0e064c79e8997052619b428f94b309aa448496a96a109ea0c241aa996b28921d843b393712c9245a476a8f9908522654be48f1cb2d7581ca8d994b0cda3cf44cd94ed29665a841aa834b06ca0c2428f912109ea4b5426a996b109e1e840c989970526477c8dd960329362024a708fef29ba651a7f7d3712c9245a47cc89950e863c747de8fef2f9152ce4cd884f311a1e844cb899d0ece23f4a599717239e526cb678807328e18a439b872f269e4394829594bb296267c28f9032b297652c4cd91f722163cf44cb510ba216652c4cd865f07520f041e193270a3e56bca80910b264e652c4cd83a90a3e56bc32f93d707860f04a258e292fe246bc7c1957b0f42265498f98e6afe3546c88583c30782512c14993273296266c1d4851f2b5e4f5c0c990832cfe38a4bf8957b0f42265416582cf2c2a) (q (ReplayFast.packedGroup 6 0x64c8898fa91ce14b66a8d8ef9133e4b649a592470c76506c74e87893232265296cd2d9134259fca6889952a3649b296cd2d91df2267c3b6930d132e197c9a592472156266cae494e122c63be44cf930d132e1db4345868929c2265443185eb1e89458ea8d91631d3a1e2493b8ef9133e4c344cb951b269642ac4cd92470cbe57248b18e9d0f2e1e3c35186a711fa623443b862321ba428c46b8737269e5b5c85e92cb29e6265293bd9191329458e2f58994ab934d2c4cb88fd2a36136493c87971d3a5724a0d804122c649da96cd51b25b21e5c74e85eb13294b66855899b2a363be44cf930d132e4d2c96c942309b23c4404088fd0cbe5fd44ca926d32321ef443b8f8d20ce44e4a0485bb2e61508e9a5930d132e23f432f90ab13361364a1185730d1649e2986d0ab13364c349a58ef9133e491c87492af03262664c5295dca1d342ac71990e8abbb57748cb50e9ac0e42ac4cd90e92156266ca148fa12bae546c9a58ef9133e306cb038bdb242e2e847ed924728523e847d5911d29566164855899b09b240ec03c8f8d1a1e4a9cc1a922b197a4c34c46915d1b1a33ec69c8f070c7621dc7ac919713323b640ed98f52bc64d8c8558e46a6c735ec9b1907310aa23e4bed8e9d11b61e4493f55d786fe575aa14d42913420a0c90b96072156266c71492b9223a642c235926129aa35ea930d4292a364d2c77c899f1342306cb038bdb242e2e847ed92a71f52498428a851b197a42ac4cd924719f63c2cc8c89949e17306ca8d960717b6485c5d08fdb29566164986934b133e45746c68d391e1621dcc4d919713323b64c7a95e31a1e41cca9e8ecd23d65f6aa14d0ab133626849a58ef9133e491c6c68cfb264e282c1d483c1078635eca1492e9209e3f2cc85979922fa0204b03930d2696457426c98351eb25224367899903b65f6ca8d96071a1e2f6c69c8cbd242e2e8488e8c1b1fb652ac9538ed930b264ca8bed51b13424ba48be8fa932322652974d0ab13360dfc60d951b134242ac4cd83c11df24d2c4cf92471f56581c5059217078650a4aeb930d00f213647ac94890d9e266488e983503b62f6c5d08fdb226218ec18292e928924c9c65e8f8d1a1e50b41d48d7b22ba363467d8d39251623e493f88db30b25f6c9538ed9326763d4af19072abaf42ac4cd960700f20c1426c92e904823eac9868ef9133e4d2cbcf95d703fe608ca459932a517485c915960709b260d4986988d1e0e4d8c39f963325165f14c405363aa36581c5ed8ba11fb6403c9a5915d1a72266489881db03c261649ac9363223a3b64c7a95e320e63494bed88191026236c30f98dca853268422e899f26964abc0c9819913326294a14904f0e7e18fca1692f3251949864d090ab133613649308303060a0a0cc7e4ef99df2546c4ca968d31e259ca77cd0ab13363be498689a1076a4abc0c98199032e266482784732de93be68558ef92aa24abc0c989990e7e39c47d4899510c617ac78785c51ebe435c8524f119e223c52aa8c997132a5a3427b9550ad1b546cb4689a09df3546c4cb89a12cfe265477c968da9a249b277cc9950e864abc77c5279932e49e4b4695869e2b265c47e865f1e2a3f0cca3968da10a5a32730d9612be942aea8d9003132947fe429884f2a8160064cb948723b9444e4cc98a5222547f6ad591fd22394dc61da8f9ca9c70784c655197a85a465ac78c99510c617ac93691f30f6e1eecc7856a5b0aa363cb524fd59b1e4dec8ae8fd51f3d444e889934aaaa3266439f951b134217ac93695233232486ca68967f1e1d5ef691597bca227444cbcf5905b20a5542c34d86926fa538cc2a58d599526352a39d5d523fa406aa4ad37b1faa5254c2a5159ac0e13540cb80ef29ae45629a5d607133a4d2c4cb8e3113420ea4a39534b9342546cb03934b17b64dc44cd948717423f6c89898011b1a48ac65e92271a1e33e469c8c1b223a616476c92a72bc6605cc4b9657264247fc654534ba6e2266ca438283133a4d2c4b690ab109e39844ca50aba6e2266ca43934b12da0a0c4ce90ab2c0e1354ada94fb223655049e88e61132956d69a5896d26e2266ca4387a1132a56d4bd74e618f4217ac4318e61319251d2c00c47326e2266ca43899d07524f0c9e0911d30022e346be951b1a724dc44cd92271a1e33e460d960717b62e847ed92a7302e4d9ca559859245632f4caf93d52bc6625cb2b96811a2e60a4a648995200632a2c00c99d2c0e60047189428a6974dc44cd89a1290e343c9b8899b244e546c69c8d7d19f2581c5ed8ba11fb64d2cbc78c1b21ea52acc2c9763302e4d9c8609657290648acc6991ff195232f4b8e51ff932a546c9b89003133539863d0865f1cc14dc64ce89a107524dc4b0380812156135422991ff06fe576412392b101de0a0cc0187a121ce2674a8d89a108a657848018994a1cf40ec8738ebd29ee6434864983d133251ec88c886313294dc64ce92cf26e212bc9175371860a0c0c4ce89a1075248bc0cb983d26e25972917c99d2c0e0204855922f13421354ba552b7ad6258ca855c1ff132e081caf68994aa37546c4d0508bad32422a7ddcb111f753f765ed8fdd2156532495b92569f772fbc5ed8fbb25f5546ea8d851f2966267c1da84f720f6441486f507ba966267ca8d84f7076a147c0c990df132a41eca59899f076a147ca8d84f72c0e) (ReplayFast.packedGroup 6 0x2f6c590995126ee40bc7388ca92baa52ac9ae93d12fde1e849138d0f132a47e44d08d392b425e94aff98972cae3f3c9b896431af6114ca27934724564c846c6865f1fe6647c4cc95152f5d590e8fc97ef244e39c4654951b2c0e2f6c590995126ee40bcaea94ab26ba5684aff8d392f4a625cb2b94c91a1e590c8fc97ef244e39c4654951b2c0e2f6c590995126ee40bcaea94ab26ba5684aff8d392f4a625cb2b8fcf269645747a59855315e4decc0d922b3051590e6c7922b2641513ea8d8d392fde47e47388ca92f4a625cb2b92271a1e363c9159320a7a317ac4ca57ef932a17ac4ca97ef268e4f44b03899b09b2218c4d08e71289e2654bf793471336218cb0396430b8a47ccb58863f12da58cc7ad904d2256538ab21d6431ce248ac4ca97ef268e266c1bf8ca9204633ec6878b2123f22684a8d96071a72266478d8b8d271e5e949b598230cbe26543a197ef268e4d2c4cd96071e263c5cc6582070e49608ec11865f222e2652c11d8cb3046535cbed8d7b29064d9cb2b8f9ca89f265c9268999289e47cc95b5643932a5fbc9a3899b2696581ca6889991e36265c32f91173196590c7898f16ac872654a8d8e7110c6266cb03808106fe4f444d084732fde4d1ca6889992e365154b218f1b132e57b432f911730465de42dd8b11195247e4915902317b62c84ca89377257252ac8998bf128d2644c9b58d3922b235ec9b38cfb2f4a49045c68c1b1a1e61b4bed901d29064cccb2b8ec91a2e409480b5779932a1d0c86d92592d325de481c54d1a69657e44ca8743268e218c4d096070b8a47ccb58863f12da58cc7ad871109ee0784a688f212e055fbe9e889a1133e0ed423997ef255e064cb7a8998afdf26544cd96071342267c3a193d101025fbc26c88632f0226642e2923f23e65a64995967f09da13cc78790d731861fe431990a725da43548249558a65733ec738922b23f232a465e94c93052546cb038bdb164265449bb8995133e4ae4a55899b13420ed46c7837f2046343c9a58d39265643c418296432c4e306c4cb98590cbe5fecbd2936b222e6424c5f98232cae3f3cbed954131d15e064cd96071342267c1da93d11ce20dfc04097ef09b2265427b94552e363c6cb21851b132e197c88b98cb304640140ec97811c7200ec8d3955ca7a30a0c4d0591fac0e1354c8f899510c6268473898c927a2596caa05217a42e265a9b8c3a926e14daead097fb26d55af64cd8cf92f4a625ac3dd87b133540ee68797bcaa174094c3451bfa37e26829a3d2af0326513a80bc9a1076a39c41bf84d9269662cc80b934708a6091caa0840b2a15456673889a108a60dfcaf09159207550be01f960703fe2684718942e9fab3f549905595ab2a53fa8fcc99523f25af4a628e71195247f4ad0963b1b1a3be44cb8e951df2265cb0391f92d7a53147388ca923fa5684b1d8d8f17b64ae460d8ed912da18fc8ec89a10bd6146c9389801133549c64d096071ce25fbc9384ef99df2581c8fc96bd298a39c465491fd2b4258ec6c78bdb2572306c76c896d0c7e47642e287431b1a2684239934b2bf20ed42f593d50cbe44a4392911732be268423982832c0e521c912899b01020dfcc6598231cde398481c595f9742657c5c6978332c619e433a8149115e5a5c800512992da18fc8ec89a105060ed48948e95171a657c5d094870276480cb57899aa4e3136493851fd9ce232a481151f999f647e48fe89a0a3f3306c8fc960719f213644d08e7117b60a0c90a837f007e4b1c95e97ad259a40828fcc997171a409c8fc899719f6521c4d051f997425e3ccaf93d4ad7b5af44cb8b8d23f244ccc09960723f2064c6918d2510362054b5e899729c2197c913899b010213647ef85eb2696493c7d89589321a3cbc871524fad7a265c738922713360dfc040963d13424d2c92798e31f6a00eccb095f5313e117c8b751f9ad7a2e3460d8d251a463f7c40a960717b626645f791f923c256aca3456bd8e86489c738899b134217acb5e92271336581c73884d91a4a348c7ef89a103266072b5ec9992d7a4854c7154c5ac0e2f6c60d9859298a2e3481393772b5652aaa62d60717b6485c5d08fdb257252aab1dcef91af658ec6d08d9f269623c4a6298df2c0e306c58893391642485c99d53399836581c59093389df326842f58ef910c64c34c6493d12c0e39c474f911705061d0c90d851b08a65fbcc83803f2e7a659c15d590793420ea44cb8b8d320e4f54caf8ba1290e41e44cd8e33259e0c14c90530d9836581c5ed8b21261a4ff4718953923b94ff65908c1b1342114c1d485eb10c6581c5ed93fd2baa477476c98fd23e63ebc9a2530d8506268277cc7bd0f424b3ac00d51b0f42306c431884527a22c84c005815a9066052a39ccbd31a958ee738951b1a7232f4c6a963b26ce4de4a8d8d3930aa62bcba096571a1e520ac0ec08103fe4854c8652b9a23a485cc835627934211cc1da82832c4e4ae2938c28303fe00fc93892bca437486cc0e5801934239c4141960717b66004a3992c71db22c44a8a9849242e4cea78dc9a11ce20a0cb0384d924993c5e78b8f1a9ce32654a8d85eb10c639c49a58ef9133e4c344cb911325b22154855899b09b223f432f879d24f2623442690c311ae1e6452095ed323258d43378877259e49fa738d30d132e548c4ca5113a61a265c77c899f2156)))) (q (q (ReplayFast.packedGroup 6 0x51ccbab916f29fe2e34c4a901b29063b649ba94c93052345cc7c9495204a34e41ad91492bd93ec64cf8e391c6e38d47d88995134248d48318863291e2674b7196df214e4402a47c99513424b84badc4532806521c1728eab2eb6266a7ebc9a1280638e471b8e351f623f5c08b899f2dbe0a0ca4382e5214e62ac4cd923520c6523cba4899f2dc64b72ba4c99d08a63aacbad593fb27e267cc1d89a1280600ec71c8e371c6a26542f5994521124abcb6f828308f6521c17290a72e9262ac4cd923520c61fe478f8fc121f260dc8d98ef303be4c8428190eb1ffe3a9411d961926a6113476f5321a642550ac9fce391c6e38d4ca29089134264fcb6f90a707ea4a5c91a90631e5964fe4d09403290e266c1bf8cfb1b1e268423a803b2ede38e471b8e352d7265148448bdb164265449bb9131132a17ac8998bf126a24abc65e96df0506011c1728d0f214e5cfc94b993f246a2e349c7901b26b25d8c8218fc103b239541c48ef31de234e49219837278632a48b78eb528e643e46bd8c1b2e3a117ca2494ff0ff24d9c76c97e7267a53247b3982932125f6ca854e55a55e422471a8e371c725b7c85390432d7244cc5ed8bf126a22c84ca89377226211d4023993f171a4e3c9ac976305065cfc68782e513360dfc67d8d8f0076395495790892086265484d90f90ff25f9c99e9299019e436a94cce35008e500c172837f007638dc7d8929903025b541c3924322de550475a845f289242647a990da9cab60dc1f88d9f1caa4a640c098892daa605c1c38d3924865504a398d7b302960ee0fd817d019660eaa85cd172cae542a7e0c37f08b2138410282bb1f82490a72ac1df1c72033472a90592401410e82190f92642565aca2d94524c65ae44d0917f2c620a0c4cb845d02624e7c4cd940331ca265489e8f3d280246d4a4e8863248545fe4ca865f2629498e4d09263246a268423a811722fe5b6cae18eb132ba4c9c1bf94db1335498e4cf92632db626742298243236e5b6c4ce93e7290e26828dbd579236e3af4958526393420dfc4cd9679133a521c9f3595d9d62657499394db24c646bcbc392c51d7a3abc954517f9c7a38e44ce824322fd41964d08f3d107e490c8ba92c6a09701ecb9d96c1255e5052c25d19f231a01d4c258fa09d57091c75593e6a73758fcaca511186c634e2796cf2d0ff1557e99087430cbe5e6c4d0955f262a3cf488885eb2bda4e6c1418673209615fc83297d73252240c8e6931b1345638699098e0a6ab4c849aa5063a642418ab73d3212dcd4c76990931caed34c84bb44f29a6423ca2748d3211d21581e9908f28ad974c84b655229a64248a272cd3211cb149969909264a94b4c84a525217a6424442970d32125c143be99090eeac8b4c84b22509ba642426a85bd321216d64569909914ad134c84b4455e5a64257929cfd321273d471699091c4ab3b4c84ace5613a642584a9f4d32127d1416e990905aadb74c84b6d54dba642536aca2d32132894e76990939ca93b4c84a4e4f1fa6423c7a9ded32127795c169909704a27b4c8489e89a2acf34c84b3c55c7a642571aad8d3212b6159c69909670b2b74c84cad556fa64255ba8cdd32123354d969909364aff34c84bfc5787a6425e1abc4d3212f113b9e9908ee6ac4b4c84b125617a642585ab0fd3212c3d50469909410abe74c84af952d3a6424b4aa9fd3212a7d55ae990956aabfb4c84afe51d1a642474281fd321207d431e99090c6a5af4c8496b543da64250f2bffd3212ffd58de9909636a46b4c8491a533da6424cf2bf3d3212fcd42269909088afdf4c849cd5905a642557ab43d3212d0d5b8e99096e2b0334c84c0c5663a642598a931d32124c5406699090189eeb4c847ba57e1afc26412990ccbd26425fbc4d09487242d4c86990960717b62c84ca89377205e39c465495d529564d748fc94c92fde489c6878c1b30b25684bfd930b240e39c41bf951b2c0e020426c8997007e07fc4d0845d1a1e34e4915828327c26424af7981f2cae3f3c96693711f3a26648df955503323a3cc685207afde489c687960717b62c84ca89377205e39c465495d529564d7460d98592b4247e4bfd930b2642265c0ff89a1240e11744ca8cf92d7a35ec26a942f289e03dc7189347289a413cb4d9208ad7b5fbc9138d0f2a36581c5ed8b2132a24ddc8178e7119525754a55935d18366164ad091f92ff64c2c69c96bd2cae3f3c67c94c9269648acc3d8fd4a64339c465491f926425fecb218cf92c0e2f6c590995126ee40bcaea94ab26ba56845d093d1132a218c78d91f30cbe4dfca8d8d391a1e47e47388ca9299248acc8496572fde489c9858fcf27a2306cb0389a1050653446c7986930366134c3398e908a64f849079793007643847dd58e98cbe546c69c8d0f23f239c465494c924566424b2b97ef244e4c2c7e7963f27a21e844ca934b1af663a48398ec3296258144b58f9b2c814dfe9bf899e9e372c84a8d960717b62fc4990964319f226640c98f1b1eae44cc04097ef244e343cca89377205e39c465495d529564d74ad091f92ff64c2c69c94c924566424b2b8fcf09b24f443d0899510c626849a58c1b2ea65f84c8298691b1a363cafc94552e364564c6497df1e4e3e0abefc65f2bda1d0c88b97df2bee5e6c84681b2a643581c5ed8b2132a24ddcaea94ab18366162b21d51b2c0e) (q (ReplayFast.packedGroup 6 0x4f041b48363322a5664989919f2d45495e65e9256abcb17ac4ca5441a88226848ad8f3d2c4a2652a20c99728822652af9c995133626842f587432be6265c07b95e52866583aaf9c65f222e17acaf993e30e86266c271808113425894b44886322ea3c7c22982471fa25d1cabc8eb9321a4abca1853e38bd6266c4d08f3d06e6265c9f1824713354f8eabc93e330c20d7c1b1836513423cf44cb865f222e17acaf9837325aa138c04081b32ef640f4c8a910f08f211ac73680bd1d36478a736c9a11e7a265c2f595f31c9e02f4c3095b31cd961863a192af2861512ea259861255e5dea970d2af28615b9eb7389950bd6218c78f89a125c2343cb5c9951133a4f9cb9384531afa38e4590994521122fc4957913317b632f4a438eab2176266c67d92cf2af234e4b1296612bca62a42719715204a32a4b1095f1171a2c44c0b948d271e306c814936731aa5d4cbc894831e196546b5c994521122f6c590995126ee44c48998bf126a240149c7901b26b257ecbb195fb2d7244cc5ed994521122fc49a88b2132a24ddc8989005271e4d644ca90192fde343c913995b197a32a4ad0971d26155d8e67d9763304a53faafdd5fb244e38e4afd9471328a4abcb5c899b010246344cb8cfb328a42244ca8b21200a266cafd8d231a4a0cdc40a9849197a26842f58e392d72020423d947110c6511c766982d1622306c80e8ec09d9b4abcc548d7b03b63afcb1e8ecd2a7a206ca22967f1032204cc71923530ae4e3cb92903b26ea3f144cd96b9328a4abc040918d246a268498e967f03b626542f588631e3e38e4bf793ff207a39cc79495b127d2267cafe930f1f42512c9ef90f923513f1669c96571f8a3d2c27d985532ae62bcba08d8f2dc6581c1f99703235e07ecca7955920b139ce4cd903d0102265495791af303239ccb808fd3040e3e84a2593df21f2541438f87490e7a4eac79855fba00a57ec590901b328a4224b5c938f1a1e520c8598d0f1642406cca290892d722f6c60d8ed9328a5fbc80c8995197a656c654908916425ae49c797fb299248acc8450b399f66092afdd5fb1342595cc7c9647132e26844ca85eb16225ae432f948719f648ac4319235328a42245908b8d20362f6c60d8ed917e24064bf79133197a42cc65e8cfb228a32a4a6498291a1e345a859c8491a1e345c92b98292ea653248148ca9166a2ccc47e879d28ca548cbfa90b2abf73f3cafd979f132a54b4b5c966d1f3a65148448b2113423cf45c6901b17b6306c76c8d7b132e0a2471c8bf1290e266c67d973f246a268479e8d7b132e4abc71d98571e966154c5797411b1e5b8cb5282072bd95cfeb5c913317b632f4b9f95671a1e345c92b9753162240a2b9fd23506ee615c7d2973f1e960d54c2a96cb315e416ca63579f934240949a18d392c8e265cbcf89a12c8e4c1c69c55fb9c725ae44ca85eb328a4abc4d09869292a36346c78d7b08ea0e8c22993e72cda48d443192e12336416cb128f1f2bf6266c44c889b2b7249d487e50059c725ae44ca85eb328a4abc4d08b8d171e117401f81ff1e7a04c4a43899b06fe401491a886325c2589483292bd249a459417182e12e2244f48d78ee927f655bac12d6b917b6306c76c9725997a578a859d7ff216554b6a9696b9132a2c84ca29089255e2f6c4d09487133633ec040837f2cc23e7468792e12d12589468b8cbd195248acc1494c9288e5c94107820d18363b6480d8b8d0cbe445c01f982525866112b92d945164226542f58e392d72045c431923506fe42245f8913317b65c948328b8d20365f42b92d2af21125c94b2290f91ee646a4863552da7ce3e7408b89a108ea5ae4a96899701e204c40ff803f08ba26542f59945255e48d443192e12c4a3c7c91b943b258e4c9c0ee807b253a63448d796551cd23b2c92f5447a1124abcb5c8bdb231a2e3480d8c1b1db159864d089950bd62c84ca2908917e24abcb5c886325c2589478f8cbd19525984a438eab133633eca2398a91a1e2e34a468d171622407460d8fdcacdb4f9cbcfc9a12e4e42eea4390baa60f5ae44ca89a118362e344cb8b21328a42245f8913317b6521c67d93072f3e2c44a91966caf3f265c9838665132a3e744d09487133611d41448e39328a4abc6bd98571e966154c5797411b1e5b8c7ce8377246a416cbcf96b9222e5a92bcfcfa52aae0d54b655307932a26844cb9487133635ec71c994520325fbc95793072f3e265c47e91452bfa02042f58fb303ba44d4b95879d0cbe5fd4ab08fa6af3f615c7a59855315e5d04bcf8d8ea60f6514bf795fd203240fcb5c89951f3a26844cb94871336020467d930708ea306c5c68e390bd62c848448bf1255e44cc5ed87430cbe445caf6900516225a94b3698ab207159b6ab390291a1e59b281cc9a105120ddc81c8fa52aae5a641209853230e0d6c22c970f31595a966bd8e3b03b6615cb818f4b20c65a9271cd6b9328a42245ed8b2132a24ddc89889950bd644cc5f89351134238d471b8e392ede00eca01983b1fae64fc1078c1b30b24d647d88d0f10c64b8478f8cbd2dbe5d8c95f94872eb6429c4cd8cfb133a35ec04097572d722684a019487133602044ca85eb00764b8491a886305ca3f040238f1f1f6211d47eb993f041e1d1cc1d8e391c6e38d4ca292af1e121994a9f8207200a469ca6192432ab95d5e86394111952) (ReplayFast.packedGroup 6 0x55aac42c9a105060dfcb73961f132e197c3a185eb28822674020803b310a3dd484489992dce587c4cb89a1255e197c88b803b05061d0c2f59441133a11ccb8e8d8f27363edc16f825b22f23f947a29126a73739948d79606ae3b26842398ca91eea42244cc91332dce2e845ed8fdb22622fc4b0f8997171a409cbc79469322632f4b8e946d26b25684915865f00762c847ab988729924e6cb1f804105060dfc04087430bd64904a208d7b133a418c71e8fb705be096cc2998572aae45e47f2845f1e8a494cbfa94e12d9261b4ac398ad16220d6c9988d3926ce6132831cca9197a5c74844946d1eea2f6c7ed913126b2568491594c9273658fca46963d1f4962164cf979b310a3edc91a985308be5fd47d3886320c616ecc795885ac3e265c32f899f288226747ba9117211226649578e65235e581ac26cd0f26a958f6b1e8cbd245632a44cb9241171a26648998bf117b6306cbc5986716226134c4293b726ea63e4a4a93431a1e4cdab0fc9a1132a3cf4b0f91752d11587e4ca89a11e7a5894b0f899b134200fc762824106fe11749578f7503fe42244cc918f010233ec4ca96472dce2e845ed8fdb226244cc5f894411af632f4b10924d242a45bc8d7963d16424f74a34991328e653fc9b387430bd651046bd899d1a1e3ca4a418d8f2cae6344ba0945d26fa15f4bfb8f9eac3f26542f589a11e7a42244cc90192fde3dd4957961f050654c4762831f249954c6bf789950bd6268479e9019197a587cb108f752c8e4224b738ba117b63f6c898899922662fc4a208d7b133a33e4a989469322651cc90c9367312e595ca4a981b2996306c8f05441a882579407b81ff13421154af999052bda267ca5289a120960eaca1e95e52bda267c07b84552be6641411e93652ce152964cc94a521121cfcae38e91216e475ca0a93272c6e506c9e292c9286650c4955504b932a5104af295ed133e412c4d095f32dce38a4c2591ff2b7538a67148e2aa87b57b44cf95e52be65b9c4d0943d00ea38aca1e95ed133e5da4b1b941b264e5104af2904b01ee5df44d08455248600fcba795e528822684af98283309608f479195bb13295d3e8b7974f1e3d38ae7158e2d2f46557c4ca52438106506c4d095e508aa3cf4af99905109e490cb0f91c51dce1fac92e543d934257ccc8295ed133e5da4b1b941b287a5104af2904b01ee07fc79e926503b647fc4228863132957b64d0828313425104af295ed13325bc4b9d952b2d7657cc9138d0f01ee5df467c96e717422f6c7ed9131197a591c60d911d30b23b6495395e3302e625c928966311225b041ef8f232b762652b60c0f703fe6414b608ef723fe554aa95c473052e54aab9dd6f12bda26644d083a32bca1154af999052e7658acb3f91f12026598c8a9573babe66414a2095e52bda2664b9d89a123fe2654addc9a12bca3cf4af999052b755cee07b81ff2e763bdc957979cad7711cc1d1984b021e102cb5d56f1ade20a0c4d056f1abca2684239952b2de217ac4ca56f1a8825794af689992096268479e95f3320a5bc44d08473314e5104af295ed1332412cbb49637118a22ec969874313294b4e4d095e51e7a57ccc8296e725a61a5434e8f2522a247fc42056f1ade247fc422886313295bc64d084730746579422a94412be66414c25810f08160974201967f23a2404cb7855ed93420a0c4d0908908e6629c98a8994abcb265c32f95e52bda39644cc55edabda466c6be95e528822f6cb738ba11fb62e348138997248260fca5595f3242633e4bd58ca92046489c60d938d25c26164b4197a51d9257fcc429375218263e46878d16a5c3265c32f92e0af5757cc42795e5132e197c4ca87432a465eac3c390c70e414b8672c978aa427265c32f94412be62684271921325c2265488b828330be5ee480195e8a5c3265c32f92af262a2652909c99506e6484ca2080812bca265c32f95f30e86445c970985f2d4648a47278e5306ce656ca0e585fabda617c4d05213932e5fbc4ca865f2bca484aaf6c9952dce265caf9865f2bca57b490992172fde4914c709063225e201cb28519babe6466c92b89a1133e0e8ca2095f31d2226648998bdb2dce2e847ed8b8d204e265c920983f29562fc4a34991308a6617c239828327864f04687938d2f166454913908f197a60b4bf698972cae63e48888d1726265d8467c84e3048e600cbe05257a4ae363cb738ba128822f6c8078fdb171a409c4cb9241307e52acaf98e91133244cc5f8946932264d644d0938d2f165a0c8478d0f23d257cc748899924ae267c4d0985f289626528f4cca908a6091c1bf828323d257847e894072b2a5ef47e7986909c6267caf98e9113322684c2f922b2fc253f48cf9876afc35b9c5d094412be63a44bc58bdb132e2e349c691e91a7232f4bf057c1a33e61daa25d5e52be651042718081132e197c8018743222e0dcca7e944b2f81495e6c796e7174251045ed900f1fb62e348138997248260fca5595f31d2226648998bf128d2644c9ac8cf924ae61a49c696831dc64864c4b8fceaf17265c9208bdb18365e2c9995877932e197ca2098772f71495e67c89a1133e57cc74889992dce265c9208b8d28822f6c5d0985f1a1e306cbc5938d2666495cc0d8d171a725364c339441132e57cc748990513420e8c23989992cc6197c427959d2ff2473cca382072786))) (q (ReplayFast.packedGroup 5 0x5384b82869f210a584c7b09438a7db0b449f6838906b60d5494984e12b4e3e64ab85217933e485c8e8899b2b624cf4458923aab635c14ad890852c265a1cc0c88d5311d4746a20899d23a222c4b0b4e37a882267471b899b2dce2e84844946d1eea2f6c7ed9131133244cc5f8961f132e2e34813978f28d2644c9ac8ca92b4233e49138d0f302e17ac6bd9473312e4dd49c6899b244e343c67c94cb1a2e63e4a4a94d925c2619a71bce37310a42244cc8f7503b60204b0f89970cbe445c95797752b6646bc7da87430bd65fbca20899d246a218c7658f7501024abcb0f89970cbe445cc4295b3235e51044ce8f29133e218c91a8e37211226640ed968b1d1a3afc74491890e8617acbf789a109f65954afe857f2e1e11a422682e3253d3b2e76591a924be57f486396c90eb2519cb0d4e379eea2f6c8448bf12c3e265cb738b8d204e5e3ca3489992266621471b81db0102197c88b9183255e5dd4ad991af16423d5cc43968b1d1a51044ce8e3b30ae3ed41bf8ca9174251b47ed913132264d649448f7521122664b0f8997310a38dc0ed80810cbe445c95797752b6646bcb458e8d1c7643e494181c92c3e265c32f9441133a020488b8e35006a42244cc89a11e52267ccb796691cba47ea941d089255e51044ce92832cfe218c87791a9218d4a26944967f2dc6343c91a8f2921de4fa4915936b1f52010405b56e39eea5b9cb0f89970cbe445c3a185eb20325fbc9579441133a267cb71979b2e063d0471a92d7207e3e9c02096ab0afe20cc7a24fa9a18e3ea46c78f752112266489996e717422f6c7ed913117e2587c4cb8b8d204e5e3ca3499132ff64064bf792af288235ec4d096ab197a4a14a64825d2c7e5ef47d0937526f26154c5797412cae34e4be191d2b10b2684141837f310a607cb738f752c3e265c32f91171c6a527ccb4948b01025d0c4cf948d0bd661e2a46cd8f291a48ac9579089133246245d0946d17b63f6c898913317e22e34813978f28d2644c9ac8ca90e8617ac92094411af62674590932f2ff65174654922b1eea42244cc91332dce2e845ed8fdb22622fc4b0f8997171a409cbc79469322649044d0828306fe6214c0f948d16424cbca36935926d65feca208d7b133a32f4a64963f2c795176a2e916f206e62cc65e919321165324687936b071258fcbde8d3926ea5e2c9aa4e3586fe020405b5879b0f2183405b574393420a0c1bf9885303e3dd4b73961f132e197c88b87430bd642244cc92af2882267490b979b2e8638d475a916f2892117cb03968730325e24b09940911aa53ccc3c5607a882581c4ce574386fe5d0c7d28e65210a3ecc8d7939d2542) (q (ReplayFast.packedGroup 3 0x5106a20899d277a587ca20899d2db626844ca8999293a587c8ad8743228259e41bf828308e6536c32f86690cd663344cb903f264e3cdca00993aa9b72654b0f9314adb75b6c4cf5679ac3e51044ce89a1133659e4a6d899f264e11cc1418995262a633632f98ccac3f2654b0f89970cbe4064bf792af288226742f591171c6e4514a32952311fa4b5cbff875d2822496c90b8e372fde4064cad8e372fde40648a29689134211ccbf790191c6e4514a20899d2dce587c4cb94652ffe548cb95886313420a4c2f592d713365afca0890a70eba567432f91172112266495793ed0e865a644ce899711fa197c92c8f450fee) (ReplayFast.packedGroup 0 0x2654a2089a12c3e197c4cb8f3d2c49587e4ca961f26295106a2085eb1329)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000800800010000000000000000040a0000420000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000800800010000000000000000040a0000420000060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000800800010000000000000000040a0000420000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 58, 77, 79, 86, 156, 175, 187, 206, 215, 219, 234, 250] 0x4000400088040000800800010000000000000000040a0000420000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
