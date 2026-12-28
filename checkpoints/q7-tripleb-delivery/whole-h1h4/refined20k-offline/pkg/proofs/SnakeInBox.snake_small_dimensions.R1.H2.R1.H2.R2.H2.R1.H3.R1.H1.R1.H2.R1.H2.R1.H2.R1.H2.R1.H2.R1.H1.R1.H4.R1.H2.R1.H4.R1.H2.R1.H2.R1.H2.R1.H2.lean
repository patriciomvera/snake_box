import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6985b)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59833) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdbdb035e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x5602c)) (.fork (leaf 0x1c629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf4de2258)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe6dc6250)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x101dfc260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394568a5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12781e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11f88e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x1161a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf03de)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb5563234)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xed5d3254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd4da2246)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x107607262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12689c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de39c718a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd159b244)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe3dc037e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120890)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf0dda256)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd85a9248)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10a60d418)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6985b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdcdb2362)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12d8aa)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c728e3)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe7dc8250)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10c145) (leaf 0xcf597242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf616c1d81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10c15f) (leaf 0x102dfe3fa)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc5a8b3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b806)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeedd63aa)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd65a5348)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b414)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdfdb824c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x102a03) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13e25c4781f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd2d9e33a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105e04262)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1288a0)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12c828)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e638c69873)) (.fork (leaf 0x13625449883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12581a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1338b6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d85b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc59893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdc5b1360)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf5de4258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c7250)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x103145) (leaf 0xce595242)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb6565234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d5254)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a163) (leaf 0x108e0a264)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdf5b724c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd1d9c336)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1318b2)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c1380)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xca58d240)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba56d236)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x104159) (leaf 0xf1ddc256)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ae0e41a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1722d452895) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdd5b3364)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c63867)) (.fork (leaf 0xf61cc3585b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf7de825a)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce12423843) (leaf 0x122894)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc8589310)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfe5f525e)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b8a6)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2ec4f89b)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12620c09803)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfb5ef3dc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb4561234)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123896)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x106605262)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe65c5250)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121812)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x104177) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x4e01c)) (.fork (leaf 0x15629451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf3de0258)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdb5af24a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10ce12266)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdc5b124a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5702e)) (.fork (leaf 0x1c62ac51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf55e3258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe6dc638a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3945a8a5)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12789e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb5d64234)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1328b4)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2944a835) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdedb624c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c71867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf95eb25a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x202384688a1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2344580d) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd1d9c244)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x131832)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc9d8c240)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f725e)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf15db256)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd8daa248)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdd5b324a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x7506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf75e725a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe7dc838e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1035ff260)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc7d8830e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12f8ae)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b826)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63d479873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x109e0c264)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x104a07) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a824)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x114a27)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105e04406)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe5dc4250)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xcbd9031e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12c8a8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12589a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10c611266)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb224a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe618c29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe75c738c)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x109145) (leaf 0xced96242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe260)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe24e)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6d66234)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee5d53a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b264)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdf5b736c)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd259d338)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x105603262)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429843) (leaf 0x128820)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xffdf825e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x85)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf25dd256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459833) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x133836)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x115195) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12681c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf85e925a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1298a2)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e00260)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba354668c5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe3dc024e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x120810)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8d6a236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf05d9256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd7da8248)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10a60d264)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c5d89b)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f80e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1131a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf025c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4d62234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd45a1246)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c456891) (leaf 0x153876))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106e06262)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe65c5388)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x121892)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10c177) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4f01e)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf45e1258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdbdb024a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cac51d87288a0f1fcc4cc45019bce0b546f441fb83f207ec2e644ff8c12181c15444fb8f3e13ea27ec683145a1a220c5c18b055113ee3ce82a8835f06bc4c1420783ba081c15644f98ec61d944cc44f783da0ab227ac7d9148a1f4a131c2630559091e6068247181d13ce3aa8a3b0ea513c6365891510e5099e133898689df1e8c15444ed8bfe2632138c271130d13ae229898c89d3260c0a084230601139e3e882590fad139615e85f90b161612271c1370471134e36e87d0899f1f6451c87d6899324bc3c387d0898f2364262c1a91305130e004894d11ae24b44b444c18c9a12e225fc757146e1d6a25ec98d120a291c48044bb90c6219415444b98ece1d8415644b7867a0ce43e884b5925e2632128c25110b20aa2259c4d50ece1cba258c3d308ea113a255c7e1095512be1d38391095b0d0c1a282a489571f9415644a98212042c15544a78d9222cc43a44a58f0a1e2415444a18472275411a449d86760cdc152449980da035a1e4c2ed07910cfe1a0833f05490c8e18e83230555124e7048e1886070c0c6374489860631b2241c30318d512061818c6888ff0c0c63340f381e62e1223ec0f3170511ee0798b8088db03cc5bf444781e62df216ec2dd16ed111616e8b74887f0b745b9443d85ba2dc221dc2dd16dd0b7e16f8b58886f0b7c5ab442d85be2d52210c2df16a50fd616f8b5087e70e2457a43f187122bca1f0c38915e10f661c48aee879f0bfc5694305860a2b0a1e6c30515810c6e18d8ab4875b0c6c55942e1954a0eb41708a9687970eb454942bf92ea0afa043c979010d011e4bc804687930e841c843c58ae215cc4cc43a98d8e22cc43b437d8d8e22cc37b4101820225fa181cc6300023192180c1a513050b8e036806285bf2d3415e8b4e85bb2dac5b681439306050a16dcb5b139e2d7216ccb87171205be0b7898281e72de41618b7a81cf2c840738b228017002c5998b2116460b64005837f07122ccc0798ae515ea2c1c0058b3516222c6a16ccaf9138e2bea079cb2316422b6c4de8adc80170f14079838915ee0dfc574837d15b20c1456482dd05b60b7c171830105b2002c70b8e1514b1002e0058a6685b30b6453a4301860229fa171c2e315190b7e16f8a9c85b70b6c55642dd86062aea079c38906fe0bfc182831b16162c3457c8afb15ea2b945738adb15ba2b545618ab501e60b8416e8a95152e2a445428131150503ce5528a9f154203cc1d443c596222c7a1d6c3ad15020abc54143ad85ba2a121d4c55512fd0e2657582c115d90dfe17f837d15ad0bfe1bf838905fe0b8416e8aa715522a8454a8a9715222a140978a8287130c6c55b437f860a2b121bec37d06360c0c55c437d860a2b1a18dcaaf00062ac2182cabd05762afa181c2db05fe2aaa16dc2df05b62a6a16fc2e305be2a2a171c30105c629f2180c301060638547098a568607002c532430185b229ca17fc2db05c22a6216dc2df05b62a2216fc2e305be29ea171c2e305fe384c7088a5485ff002c53142e385b229c2170c2db05ba2a1a16dc2df05b629e216fc2df05c238447078a5285c3002c53042df85b229ba16ec2db14ee0b7416f8e0d1c16293a16fc00b14b90b7616c8a6a85b70b6c16e8e0f1c1a294216ec00b14bd0b6e53682d992f229a2005c97514b500260048a1300150b5e0048a1100150b560048a0f00150b4e0048a0d00150b260048a050015001e00489f10015001600289a9000d0b0e00289a7000d0b0600289a5000d000e00289a3000d000600089a100050af6000899f00050aee000899d00050abe000899b00050ab64bd897713290aae4bc897513250aa64bb897b13210a964ba8979131d0a8e005897300110a664a1800a852f237c005429190a6002a131c6f5000d0986379800684bf1bc4003425b8dda001a12cc6e9000d0956372800684a31adc001424f8d6a000a125c5bd000d08b62dd8006845716e400342078b6e001a100c5b5000d07f62d9800683f716bc00341f98b5a001a0fbc57f000507c62be800283df14fc00341ed8a7a001a0eec53b000d075e29c8006838f14cc003419d8a62001a0c6c52f000d062e2808002831313f4001416b89e6001a0b3c4ef000d054e276800682a313a4003414f89ce001a0a6c4e5000d052e2718006829313240014147898a000a0a2c4c3000504e62608002826312fc001412f897a000a091c00709720012090c007096e001208ec00709660012082c0070962001207cc003095e000207bc003095a0002069c00309560002068c00309520002067c003094e0002065c003094a0002062c4a1001103062408008817b0f3c00440b9879a002205ac2e3000902be170800481570b7c00240a5855e000204ec1530009026e0a880048133053c0024097829a001204ac14b0009024e0a480048123051c002408f828a0012046c1230001022e04e8004810b026c002407b81320012033c0970009018604a800480bf024c002405d8122001202dc08d0009016602c800480af015c002405580aa0012029c053000901460288004809f013c002404d809a0012025c04b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x261a04fc2c1013d1ac622b898c889f113c4c6445988b22632003c0070d61175e2eb89808dcb000435c42d585aa251a24fc0050ded0b5e16b849e81b7036c4be46858d0a261a340c681130d15061608540898720e426140878106021a158c00105610f4615e812485930b241e845c185861702371c2bb00c5035606a897c81bf037c4be40d781ae25f206cc0d912f9037606e897c804b0abc01241ab8356260a0aac2c302a910c61698430834f069c4c14197832e2602362c191130106560ca89808817102c4c54405880a262a204c4091315101e203898a8b0b0af42c242a7800e0a9a206c40d1315174e2e989808b9b17344c045d58baa26022e7c5cf13011ade16b89608d6b24044c646b3920a2632357c00912d11ab647e898c8d0f1a1c4c346ab920e2632344c90313191a0e47f898c81ff03fc4bf40fd81fa25fa228c451131909be13789868ac7158c4bf45038576140a2b3c56712fd15762ae897e8acb15944bf455f8abe25fa338c689130d15862b0897e89af1a0c4c3442d8cfe261a1f0c00909450c6e465846710e500d601a84d7130102a621680a916822d0c59c8b37162225f40888b21164e2c5418d8af9016e2bea054c3e1164219c44be8b11162a0c6c57c80a915f51aa669285b71a4d063e0c789808d3b0bcc17c82a48d3702fc05d82a48d331b7c264467d930605a409d83008cf7260c09b81b3035d19e641d86fb0eb5040e081897e8ceb262c20589fb081119b63368aa287c30f84595465f8cbe3772339c65f1bb519c61f08b2c85b30b6456746378c6e2b7a061c0c303b20692192ccd3064a33520d2c2bb0676069231dcc0d0c76303a2cccd250fce349a2a9c49d074a0e5a298cc490526311a270cc1b183a30346078c0113da2fe2265ccd30ed23352207c38f13860e62201c97d01ae26fc06a43f18d221a02022c04509c225fa1e7c98b07ae108c1c441ad835a260a1dfc913121a26621c4c40b13ea100a1bfc7e30fbe2662198c39d076e0e6217fc42902ba103a150c4d10e550a4e14982ff0542260a17fc6a912fd0a4e4c3829285bf261c13c826885bb0ef41df897f05b7148c2ae412d8a622632079c0e30bd9039e15784ca81c704b42cc8980818f334c1988cd480170b6c33880f305ba0c145b482df07e20f3c00582ff06fe0e245a48b3716962be458880e315f22cdc56580c712f9038e5698ae701ce2bec57c8b39166e2b6c56e80e30aa625fa073caf515c62bcc5848b1b01ce2cba1e7c3cf16062c4458c43f196220fc458d8b3100162d2a338c16517250b6e5d38ba50ce22e5416d8b968ce30c145b2844508fa10de0b28b90860b10dc33883e116620c141f88b1c8ce32d1c1f08b2b16422c8c5a28b3913962cda1f0c30516222c6218dc2e115fd0c1617083cf16090b861f086710ce60c1418d866d05c119ce16c8ad08ce318dc570466d8cda25fc54f84e1154119b654f8045154119ae62a800718ad199e64780051921199664e86ff193d0f0e332897f1aaa0f0c6ab46659aaa211c6ab46639b5e23346d6465f9bb2119c6eb45c79bf20b5c6fd43f39c02002470143f1879e2c241f9863706fe2b921e7c3f10b8e0b641e745c78c6e2b8a16ccacb12fa01e45664165970e05945c382d9130e171c5c4416593022e240b2898a8cb332043708c828cab260c0db8039098918de56d808315b906a66668ce119c6334c66a8cc713fa32fa0d2c06f00c502464c181a5012206a231ac6370c6a12e2328c76b0ede0ab2327c1430106188c117464d90ee28cc43c464b8c8e193c27c46478ca2195425c445588aa26322e8c5d1130105be0b785c7130d119e48c84671319190e0e781d10549190648a8855120d18fe2088415132d18ce36f87da8c5f26e4108462d930205744c0812b03660652315c23d0256084a314c4690482083a313c1d100c5189611e81cf024e084a30ec0a712fd011602289828c330f7c1ee82a48c2f104c20b89968c271ddc3c082ac831b25fc2b0818d0ab915a63ed85690fa1183611782350126182e11f82aa8c0b1a5c4be83af0c0301dc06b45fd84ee0a1c34045f99b2622dc6ca45ed841a26d410845eb9316102c4fc84048bc720b441c89988bbf21842b945cb889a11041174249981a092460745c98bc6177c4cc45bf8bc2179c4cc44ef8f4a13ba2dec9870b86181c34045bb8e020aa22dcc9870d4617fc34245b78fee1fc415645b58b2621f2215c983098e10ac2d9c9d1035516c645c88bb133116be27d88fc804f009c4be45ad97862f622d5cc0d0486303a2c0c5a90b01168e50b85668b4324bc3ce86dd0b3f1f6c50c87d48b3b262c1e9859b884615ca134c269130d160e4c181af13a613122c0c931097615fe4528a37115115f62e1857b8b1a16122b9c403131515c66e082d31b8515a60e382628a4f1b7c49785268ab7041c4bf4549906e133a29fc901145a241a292c39313fe0e3a041c0830a4a25fa29eccf71a1914ee6b082c91ac514d66f185348a730f4c22745379402115a280c5011bd914d62808dea8a6722c445789988a6311644f3844e84d7261c13589e504cd14be4c183ed07d206aa296c94f125a1a9c4b442019302174410085ce8a5714ac4c041fb83f62602287c92f0a1d14ae125822b0b9914a62c982ac8a4f13ec3e8451d88ca074c22a451588ca1152289c1d70559143e36f87d08a1b)) (q (ReplayFast.packedGroup 6 0x1484154482793160bd4413426782da099a430c0410ef10b4616882b08da71b4c3ed825f0eb921761d2839090a71b1c39741538b9e054c2ea4851919612ca427cd8b1b3121361de840e90970dac15548478c6e14ec28086ed086e14d423e483d872a27dc1c8483997d63002419c5e50b991e463c8898a905f1cb4517872e89ef25fc29187d709ce13dc2b147c58a161f12115c873045621ea2b3c56714321582416c6cb10571cac0b38732905311942284827904e262a281c51f0a05209e0b684290ae520763d487bc903302b405882a48d171a443fd868a902f2364203481391b210a43a946c38d860b7a11ac23313a208d2407c1eb03d21d2a0f3c1e704f1166e0ae859a901724544c6846703a61152404c42d144e1a12403c1e103be1d2a401c79113051ffe4cc8533118a21da3fec6a10d4e14ca0b5c18d0ac205ac3d44273851e09ca3fdc5c50b860aa2003c1ed03de001a3fcc4d101cd1f66152864303b91f3e09487cd827a0f423b9c97d015a1dca0eec12902ae0f420cec19d03ba158a3e1c9270d9621d23e0c5c30a591efe15684b90daa1d723dec87b10f21b1c2ca82ac8f77207441185328f73215c42c82a88f6f1afc37247b382da05744c0869102de19c23c9c8570f2509e605982788f63015402b80dc8f5b0a9432181248f5322cc45a82ac8f4f1afc16f4031930206dc01881908b67260c2d984c48f4b119423386828f370bb4058802a8f271b0416f4791880a2774206460192fa0a04300478b85160a744cb47818d421a3c27e477d856a0ac23bcc0290162056c012451d8a3a26323bbc44f0eeb07ac0f482a48ee725f4140806b01ad1dbe149828f08591dae350868d0d091da609d83d08ea306cc0db82aa84f30a3c13c815904e512c603584b08e9f26041408129031d00ae015817100491d362a185028e970bec17e82a48e8f217442f82a88ddf2174375c6d90dc9037e4be80df136e0362374cd011a351b9e6808d148d733364677466d879a330a335ccaf198519966578cc88a6314c433246679826309a331cc131859197e5f38bfc8cb32f9c601443b88762f620b2c165176919065cd8bb48b8f05945d7458197362eba23fc43d0cd6336a21ec3cd0cce33121e6c581079a10f423f8c788b03196465843cd8b020f343758c3e8b0315f43748c288afb126c3738c148937111c35c8bfe888f111c3368be8888f10ec3318bda887710bc2238bc4885f059421d8bb085c70aec009833f05c505961fa816517390fc60b6898702ba05cc1f88980878f034c0678580875b0af442f86070af90b1e1e382c6809310bc024437589360dd2170c2e1164e0eb43208b3e87eb0b841fa85c7165115c62b8865e8c6f18dc37747459b22367a3a1cd8f1b3d1d066c88d9c8e7f363c6ce47399aee361239bcd771b051ca66a284828e4b348c69b47219a4234da38fcd211a691c7667b8d0e8e33333c672471599a23392389ccd119cd1c4623d8cba860730cc181470f986a0c0a386cc0b183d1c266048c1e8def302c61046f597c22fca005c00b17a11bce0058bce85c31bcc1708b008de72bf458b43f39be20fca23ecdef07e511166f88df4886f37bc6fa40a981522ee21e5c0a9176d002e054800b17750c161e58b9e81531bcc21b847d088a02a41828b668de70f2c5d146f187962e821f9cdf307e514066f285008cbf375432f46ef9ba6197a339cdd10ce51bb66e786728ae336ac2b846379b5215c229dcda50c6d12266d184888907354c24144819aa212021e1cd4f0a760f0c6ad453b8a76359a335ccc10ccf1964656447b98fe11ea236cc7d08d910fe63d843e8ccb31dc21e465988fe19943338c750cb23212333c667192519963328ca0860731141814421988610821eccc4107b114c661e83cc88ff1bac23f866b187614c4625466b8cd63162375cc250dd33044373cbfb0d732f94336cbd70cc72f04223cbad087705945cc43f5967a0eb20b2c64102ca111c21d8b5f16760fd20b2c1651715190659285c795fa2c4a16cca9105b1124e54782d887e7124c1f985c71bfd0fce1f98e068927124c32085c71bf919061f98e048ae315c46df86631b6915c62b88dc88c6f18dc6de86631b6518de2b88dc6891312246dd86631b6112262b88dc48907120c1e18d5e890714ec6b5448189020f0c6ae44818a7635a223dc47b0902196464644818cce326a23dc665195111b6236847b0cb2322a23dc667193111b63328ca6887f10fc2368659191111b63338c96887f1994652443d887a10fc32c8c86887f199c64a443d8cca328a181c303087a14c4629443d8cd63182210c489084214c462844218cd6317a1ecc48307b214c462743d98cd631721e6c481079a14c462643cd8cd6316a1e5c3cb08f602a45b1843e879705945c743ad875a11b421e842116c10eb60b28b8c85b30f6431b82d9079a0eb41e5866c8c5f00d44be46279b6e23646dc4081857602043134125857a05a409d812485bf000438286db0d7105864c3816105bd018e15d806b00c5028615d80a10102018a2bdc23d025618bc315452d857a15ea258c2bb0c4d128e320898c80130024296437d800a0df222bc98d122e217447f4425896226321c4c389131509b621280090776122c251410792fe015c02781068327261c13489db04d906464c08191139a064a229c98d08ae280c22944fd89fa) (q (ReplayFast.packedGroup 6 0x1f3e08e89be8f4f125413b80b302da09ca12dc0a304b51b3637c86cc8d8724044c6449190ae1b0a0f3c49103cd166e2cd898a8ed7200c4c5474d8ed6261a377c79d0ddd14262f985090e991e060ab87ce85e71e044c342ef90ae1e9a015c2ef00550b8e00682e2859f0bcc167405d807a01722a2c7990a891f361eb87cc901325744c147939012261a288c5f10b16170c2c245058be61444282874c8f1b1e343c9492992522efa320c5310c81040e4bf807f0205275e49786aa93ab24cc34449d387aa27461eb82a4939f263430c8450939724544c649c9931a1e1c4978900859f0f5416749c79a821202267c7890a3e133a4e1c787131926fe3d4859510e90ece2c7858483970ef41cd41c5839607144cb40b7816e25f20adc3b30e6d0176051815b04c1016e02d805d041d0afe36782be878734b4138c2711a7a0f0a03dcbbd0b7e2efa033c0670116083a030c06100f6083a4dec24b055922e6010801f0032182c45c49479a4a0dc469349138042007c08c897c8e8b35e46bd8d8d0e8a18dc28089130a6a1bb44a3853a93771a8c4bf49b799a627f466a45bb8e0616ea4d7c941130506564c08197135e06524b1c96312f90fd66008c16849325f458883f4848f09241238996917312a445c460b847a182a4dac33908ca116a4d8c59310e5114e4c6847503a6114a4d6c7950f320aa24d5c91712a9128e49784a28c930ad418846458c8a19241564653981a194c60749a98d1e26024d3c26f1afd26964c0815f031d1ade34988c70d6d268e4f9835c9343153c2a682a881ff03f44df80fe933f020c3e847cd82d21f324cec825103e0d724cdc0e310e1246e41a87d08bfb1fec2fe407980f225f20c7c9810832063a484c5f5123624224b9c9731305265643a8a2110f5264e2ff89311211063e019818e9323049c11e85ec805f00bc06c497b8dba1b92415c917121115462a8882b12f508ce11b89bb0465263e4c181ab136206b24c4c1290502082a15cc2b90d820d624c2c7010f6d25ee4be802f075e03724bcc287041525de04b84a88d2f1a5c06a802f12f918ce41a863292eb209440f835892e700e44b8c29b060125be42a892f121120ae2a5882b12f9062e03a835c82930524127818a92db132c66e496b874a0cf441e45458a8a140a087c18f012a1b1204bc20b012e083a086c10d021e265a09ac127026a0f421fac2e107ea04445904969893a217248cc5470b8a137c3fc48478d7e0c6a394c46506b1189e3138d8d0e8a251c423430592322eac4c18981172e236c1828bb3178d1bc6313884687670ecc39444898c4e12221e1c3b3078514c648c86f0879b227c29842d99232227c16c83cd199110fe44f843e8afb246416c857d185911b644f846c8e23227c38843cb92320f2a4b3c9190609059616c891902c902a648c80a8887b246444f82d9087919b616c8919113e19b224dc91905b2126a23fc2d91232227c23f8cee8b8f0b6448c85c6923b0b6448c857d184d10ee48c82d9087510be48c82d9085d0fd648c82d907e90b8648c82d905c1111e48c82d9088e300a37ac00b0de918de31386368ae3189c2b8453b8c4e14ea39cc91d0e711cde48e873689030ecc24044838766351c2414271923a35ca137c91d1ae904fe09f83d082ef261c13789c904e105d60ba81770549195e2d58c1a8ca7195c32982ac92cb23642b9496381ba26ac06d46cd8db61b32480c9151201258605582aa92bf26042eb8a210ba125760d389dd035d256e4c5842902e215ca4acc98d0bfe24cc35649578f5221542bf467f81c6165c1094117822e045431f45b9930e17fc4c385b90d46289c33f495590aa1ea443c494d930e05b4147826e928f17e46cc494585b224645d5843a92871c1c26cc835103503664be80d9136a0372266c4d9099a039a4a0c98b08320574204493f80e208fc109493d92fa00cc1d78600926f05040d644d7930e135c343854709fd24b61928cc7195632ca494cbbd11b617844c049118df21bf41544193816609dc248819285e30e6441e82f110311bce42188350a49002e48c86f312522ea44928911001524a61e5800a924b236c5ca491d9ada216c6b7491996b6038c5ae42d985b225f21d9c3b312f9244e6fb83f292230c14054490781662172088cb3902222cda41dc03d107625fa3dec3a50735079640f81e484b700fc130425584b609543ed4261805200920a6c563029a157201bc2ad0f7a1b1c1308732804f009c01b8024920b1b7c45642cf859e0ac22b6c56d0ad62662429c4b910a60ab2481c4b9055a1b1c399490190aa1ad208fc11f0e6522a63b388a891ff148c318432b86560aaa47ec47508b5019603e806484cf261c147826691f724cc47cc5230fa1239e5de81c9177d19166068645181d238e5d5858085c32c4417048e1806a035a249c11b054d0b66249803505b1237e6598cc691bb2ef42ee8bbe80a7036c02980d691b72ef40dd8bbe91a712ac2cf84cf0dae146415648d18a3e0aa2462c7e50a321f5a45dcbe317d520ae085897e8c9330343248c0e8d9b1af437241e58d9a20aa0f1c1e303ca0a9245cc07f013d22a626a88d3105d227e63886cf18e50ece6a483b31a9522663ed81c70fa121f6365887c8b0f161c2c2411f942a1cc208ccb39166e046408f82aa912b1614154489182de2602444cd1d1a61019603286e2910f) (ReplayFast.packedGroup 6 0x2ce459b8a930231284e19c83a5107923fe49c85a911fd1d3e16582b0810301bc04041579302055c3a7491d82b2284a1e6c91d0799280e17283a714aa280c51f4a9b9536283a553cd111a311b2625587a90d920ab22bec4ff10890f662be83d884eb1ea44554177930e09d40bb4aa5828a0aa2551c3a5093a20f2550c71f1a3a056c6988647938e361c6bc85f90c8d2a7e16889da953b16b432c4a73824229ca364c6d70d92127a182c30514c5299e66f8a6695372a5460b4a99874e0c4254bcb2305c12a0e59c8b37150604623c7c9df0f1d2a5631d8bf88ccf199c1e64a93800a15d20cbc19701c621ca3b8c47b1b15199e33986668edb334c66a87710ed929fe5cb898113062eac46d8a7e92db25b45334a91998e2a124ddca8f014e26ea547c0b7016610b2546c5ab182d099605b826508592a2e0168196951330bc2104a87978e298a09fc129027d2a1666e8a6695070b0c2ba4a81878a1ea253fc5810b5929f60ef81e1054929ee14582a693c7278c11849cd8e4a34c40ad89c70c8d083610689cd041d29e6260897e8ef716b45f646738b5a197a241ccd319aa120c3bd89988a6b19cc29a4a77996a331a427cd190c8b33745338d0484a7094c00286448d6330ac1ec46478e7e269c42786b8805700f4051802a8983277c15484df01cd118e32384c0876b0a141da84628cdb0aa4284c51f0a111386336827909c20c961928caa88bf11bc22f86b094eb19ac27046bd8d7a25ea539c105095614642a440ff81fe25fa538c843106e103a537c6d70b3d1bae36086ea940f147c4ed48458f0e281a357c8450d5d29b608e81210b2a2552535c6c9149927b609489ec84a730341298c0e94d31ea4455857f0daa169c1564a5d8b4e15fa414c98d067220a252dc2c1055928d633684e093f31d6450b875c8edb1db415649458a4624e44ed46ed8dda14d23a2ca5d0e89189e52e86268de3296c51a89448d73297437844e189c21ae216cca5b146a27e416c457d946a296c2be471d89c21c7229ec4e10a79059651a81648cdb28d452d866c893728d452d849a8b8f28d42e3491d946a296c48e443b946a296c21d42e1946a0b822d6ca5b0b59111e52d8a35088d1bd652d86f48017296c0058be117e9140652e85008a6b297429a4a6789c233ca532ca5b17bd298e52d8bdc94c3138467a45a38b46158a4f5c84109be1d4a325c6df1155130632584c109f111664c6845913d611424e2c93b13b511fe1c889c5073110f634d838e84f3296c2708a35087a1ae44db847e83c7078c13c494d929a01da52fc58f0e71198e33183d8936f26dc65f4a5d9bbe24ec6f044e199d20cf46754257980e1382129c25704a60aaa52dcbd303aa2f5252cc98b08321e4232bcbf9180a195a52bc0b3074e0e4252ac3a71479294e4d38d8a94a31c1438382a8949b22cc43d457b8af62932527c6670799293630582ab00ea084a524c8b3132924fe140893e94870e5c4fd839484cf261c24a826694832ce459b85790aee266251fc3bd014e0e4a51ec3bd014e0e5a217ca3512fe2c8c088842e9477233420346e5855226b43724a398c1608e2124c249146b2be405b8afa941f2fb46008a0e9467200c6654a2f874a029c1ca4a2b8be217cc15447dd8a461f72514c419080d09ce0b682729443038c4394a1b82d205c42564a1987b2305c615463d8c7a17020bbc1cd02ed0f664fc83d8879b27e41e6442193f21082387c9f90e1d0c0e4fc8302887b27e421e466d93f219b223fc9f908fd20ee23386aa8eaf0114020883b0ead02fe05f803d0049285622e8461037108a623082d6844b08a41128300942709d41394a1190821a624e0c98d12a61e5c35648bb9836138431d88ba929b119c48b820a84cf261c4a689c104cd17965de85e5177d1dc6669877119a9283e2d58c16937b054c4de85d488c7118c16b4a0d91422924451432b802e004425640c799a63354063832a940f24544b745d78bae28542ea468f8d1e1a544cc4a0592a613fc4b748b980e222e2296c85f0a59264e4a989928483090411d899694030a1c343461399a6184c66a49ff8b5216124fec98d0f421ab2066c983051e05b4274403f92fe0ef401f8025019a04024fccc39050e30da054c0a917562eca44ac747112927de24689f5867221724f9c5970d9627c64388a4910e527be233891506b915d62b78575055927b60e783d7027d27a603b82810416279e4f18208816b148c0a640af816a02bc1af45f7903e20944ce80ab06b112664be82a510321262166c2cd056114e62fa85f7131a11d419c848d0a71096e0b1825a93cb21d4518887893bf150c2a382a8837306e40da899693b71f4451e87d2813f205437f839080c30aac305807500b70184033805b013d015e0268057034d09ce0e6827289a71e7426949bf8b3234b2283c7eb0a0d26e641b88430725257603b820a913f12ac15686d70fb5209e4c38277016609a2108c2111372084a3fecc0d04a6303a1b0c35f13720d823c7c6a308591dfe4c58495104d1c3648f82d48def1c3437b8c0d181e30145fc89ec8e73245c4394737903e1e3c40d448399a61dfc66a416b92fe1ff40b5426f890609ba21fc4830e6d0f661ec843e87970f2c5e540a981522f32137c26f0e7111ee1378d8088db11b444f847b197924062368cb8900711b465b44819a861202143c28712f9)))) (q (q (ReplayFast.packedGroup 6 0x159636585b488ef0b2c57280b708ee112441e83a488ef2b9405b82f5085215cc50d883d07490b2e165897c88bf1ea4294864d1016164c23b84ab14de0ab2165cae511520f741ef8819142508e6493856483330bd439584ae822f04b423b83a705ea0e44056840f07760edc1da872b085210342b988c3082205a415882cb113e020c29181d308be090431f878b0472138c13e8199054e046c08b82aa915310a417a8ae51152286c2b948a995ca116423245298f5221e45358528913f103c2578843153e20622b2c8cb13e5016e305805b0555157e2b28a1d0abd13c6465858d10be13c2426c98d0bfe2752038c84d00e2128a427c1c105552136038898d145a27223f0c0a513a106fe2a58837037d1cde3ef84ab09aa1f820dfc5bb0e6d06f60df81bd132d1c0e138884f1a59176e37e8ae909fd17564f38978872f20641cb44a3931a1e1c25142a18e060a8214ec997048209f4107426d88f20a741364099813208221bfcaed124e165c4f8424b853613a2116c1530baa227c125822d0bb60dfc336c2d513311296252866c904305c4454434b82860c02183c30706160362038c07106951e060ef878080e3123403844cf924a2a1a1a7cda10a7501c617a807112fe133c05283df159e0d3a3f0c5c90ba1133e267897c8e77078403144cf80e225fc2a484cf025a010c367842905ea0ef40e58aed104a0e9c39d8477106a1f823ffc54f0a9a2b423f0c97f014e276c04180fd0535152617a884c86a7164c45a887680e301c44be41e587760e4a038c1e5091a0d4c05283df1032284a02dc07100b50d4e26781d3091a0d4a0f2caf3014a0f7c40c8549103e1f84579878314e620dc2a488cb10b6123436787ff102a07943d489950c9a202c2c9847711a51ffe3c18837103e152c37d881a8fc3232c17a86cf143612b402080250c5e14322a4caf307be029440c885b0d9e1cac30c84ad05cb0bd424683a70736078403586e301061e0c2a487df0fc21f8c53982e510860aec2a58aef0d421a9c3ff858d0b260ab441088c9103625ec334892095df05343d48995101611dc57a4921899a0aa2464c58d14a1208641087ab15dd1ffe3ff88c90ffe24844394af58dbe276a579c48d099e074c1a94af18a3e1f42577c53313292a06055860a945322bc4588a8088a30114021855c882b0574514435386a60d2c22843f597d60fd435842ff88320bfa1dac4150769238e32088e312310b6e35182da95db233c20645878b4a161a575c16f0ae5230e214895b115215ca267c4cf12f910f61de843c915305a4152472b80821e6a267c4cf091a1e1c465872b10b6029422483df09e220642c6891512a61b3c35e896f060e0b94304883512fe16ec2a587368e57133c17a848d0f0e1b3c214840d06121af64658915103e254c4b786090c0e16ec39586bd09a215f2267c2f5091a10a42678449143615ca267c48d099e02941ef8819107a0e92267caeb11d625244a788f111ea123417a840f0f4e10a424682f5081a0ef446684f10b1a1e1c4bf8843118a1b3c2b9816f118616d445484cf0a860bcc1bf4aeb85ea12342078aeb077a1e1c4bf8843125e2314367891510aa211446586090c0e16d4454c48d05ea10a42068309122222a22dac89f0f5216d2575c48d014a0f7c40c883d07492ba643186cc820725fc08481028d0f1a0450e868695cf305c2104ae5892e262a512c65f049229fa453c8ab144a229a55ec80315792b8e02284f2833f067c080442f92fa2c442174ae199c21c7231dca4f0c7629920cac1b303290a5614a8b2095bf1b2c3954add8d961cd20c7c9810502063a39dc6fb0e761cca53accbf099629d2309c3a708fd0e7e1cf83b90729031e06382c10c252ade24e8ab6888b17fc35a43f3888a0fca144c1d305fa0a243a54a9983a626d206fc10d01bd2a5620c8a9887b3198c54a83d8953300cc54c47bf89721efc26e84be95b734b424048c3918622bc43d4ad985da29620bbc987051e05da0e5c0a703952b5e421873695ab24046654191805a06423f2c1d307be1864144c4ad152502860f580a084530a2411447c58fca1f12569c2bb0c312b463dc89850551145649784770a292b3e34d81ca8d7b215c35e49ed82be27b2323c15b0c8d2a8629e8a0515412b362c789e495970aa43dc858f10e5043e08782aa9593153c2a689a10f722b1e360897a8c97119c48a845088fb24bc3254437886e11f2562c9530e0e1c142be4ac3967215d459b4a099052282428a4ac194121142172c2e503950d462308350957f0b842c04abd99962aee6708a04957334443734ab7874211fa28ac3390a292ad601983a701ad2ace2328077041d2a3649c86df14190d565f18beb0cb22a321a8c97d06a20d5422e810d12c52ac616184a894cb2f8c24d8a4f0b55298623189f888a71194229470f9b2622dc6ca403f81620bdc01f446d8e1e11b2181c30308d91c4638787108a030c0c38844458a02111221bc501086d1c76530871c94c729846854a0594c234221e5c3cb14c902a60548a64884330c421049199792298a3c7c79714091e163c78986827f073c09f46eb8f0a1baa22fc45f13191f3e09087ce8f4f07343d343e390b60f8a37ec6fd123117ee2fd88590b521f02023c045008d2abe0a188a2955b0ce451744d9903e1362555c46513d12aa60f0806b04152a4e03580a094ab) (q (ReplayFast.packedGroup 6 0x2a92045c08b00be08c256fc843108218745214ad38d9e0d62567c28f05260a6c26b897e82ab08f40d98154958f01dc4f483590d9e2882425cd27128e212a55ac48b07760e620e0cbbd177e23740e08a54953f164c4aa4a9b81061f4a53ac15d1301241e24a890685af17d448b86b2830303b4070417d856a0d62083c0e30411035e0c0817d01ad03c624382d681df042407680f101de03ac0834085874a01b4537896306ba02144b04a6f874a01b41ac42cd85660b320c5c46906da062a535c1bb131d28f628d87d2839306dc0e4428d88ca0ce41ac4113851a044c153462f8b6606b401d862e943b1b3c1af404f835a013c1804a07874a28f2501c14306012136426898c93e707542fa862a93cf02dc49e49d58cfe0c6a4acc98d12a61e5c426c84d149625624e8c5f5122e1ad2050c06d014126c641a892f0dbe1e5c44c4445931a24c422247558b2e245c43c425984b2097c3aa42639362098c43d49c59b32362c4d389c713832a9c69949a382ba101a4cfc46708ca1aca4bdc8cd080925e6233891708b1024e47382090136024c40441078122131408382aa92df1fb43fa89988bdb1afc4bd437f8b860dfa119c59919f9023e30582ab0bda023c119495d8b1a2b424adc4470d61143e41a850e928b01dc4be4921933e156a47acd2f04e10c4615b8310905717d441548f1800616da473c08f012a2022469c8d51331232636788cb10e50c9e1938240917701042d9419183220aaa39cc28112b90b7e2a7854d05bd13be2cb873885bf12ec15484ef05bd01ce4be81b30ea212a403989628acb1a742b24197919a065a454c1b3026e06b244fc06d12c5219648b879712dd1a96466840889871a9426145b59306057421485b4880725f4140802d0805213e211894090370a04305805b025617b240ac9830852010c21e480b93460d6a402cbeb0cae301c45d41c18382260a3f1c843106e0e52223c2490a622ecc5438bed088e2a6c25143d587ae0f5440c47df85c229fa34dc69b0101072e1d281ca8eff07ac5494197930206dc01681968ac325fc3d48a2909ba158239bc98b02ba107c382c413080d1b6e20f84068d83244437545db8c86182c2ed43d993160f542cd43cd89360f620d0cbf90799067e0d0819e8d7b0f041dc81b8817f0a943a580be8d5f25fc59181110b8d19b62a187928cc732ac53a43ab875625f232dc6db0f6d1936006833f00de1b8a31fcbbd177e260c473884e8ba3263449789c0839307242e845b5836e00ec2d945ad8dbe2712294c6df10821d4a286c33913f913de49885170c610efe1df866c89e31c144d044c9962225f44bf8b2302222992251c2490a622ecc54385810b5a0d545f1849b0b56198a242c0b7016613f2031c2f500c510ce37e82a887c3038c18943b5897627fa1bfc8650b090d2e149834a80e3054c294406380e2018c251434392fa0a0455a42e58a7a1c7a038c07112f90b461f78d86853f12141da41bf8b1a2164439407180e225fc286848d005606fc11ac013002e18fa0dfc3a7095a072a0ccc29f07c1045e49a86ae80e3143439586cb00e2216c1ee83df0c322064256819905c901c6246806300e2032c07b857d0b6901c6246806300e216d427881be80e3123428684330a1a10a424681d309ee1b2c1bf88cb076a01c41a182d1081e210c1db83bb128a103408b841110aa13241208873010608d407944338332004c4614235886608d227bc48d0c96286c1c44199891a20640cc414d829a13da31fc3df11851436286897c8c5f04dc155450d8a1a018c25145db80fa08d22eac1b903590cb6305832d04811436246850c836305743a881b08acb096c152450d9196159440f86cb0542018c3c185d510b6176c2ea85651196207c365863f0fca05c405f862f0a1918fe2b28783103e018c4bf854b106e1bec40d45db931a245427886830c1213fc2dd86ee8bab018c25185650f061b2c35e85b583a620a22b2c063094615941ee83df1032284a2b2c4290aca152450d85728acb074c4bf80630aca074c3c388288acb20a42ed8844899b20641c8447791ba1794156445f8b2622d4326443d853619f2189c2870ba90b2e59c8577166d018e031898d145a2722031c2f500c6205440282cb07be0c4c50d8387095a232c02080250c5e2b7c395897c862725f446582cb07be0f7440c82f515ca0c4c1de87bc8627018c40a88110596216c563880515ca25fc539845f105a0c4c3958ad30ff50c4e1658063102a2014416872b0c320aec21482f515ca10544bf83df07ba206442d880d143e133439d82e501061b040a682a90cb616340a942cb80c60bd457284290ae6286c4a9845908c90ac650382a880c7018c4bf83bd05ea2b9415883dd07be1a6c21e8393143612b446580bf059625f2158c2f515ca0ac41a1834511850b2e317897f14060eac365850c8563018c4bf8ae50a9225f2116c8cd0819018e4be82cb15ca018c1ee83df0892206441e83a480c711dc16588eb11ee23c44a7894905ea2b94038842915d61dfc206857305e608b457282cb08ee23ac47b88f111ea01c432d82f5085215cc50d840f1086231403183130561018e17a84290ae6286c20788430a9205a420688cd12b6230c40c8a7d00c6020c0a68564845b0bd450d840f108623140b4815d119a16d440c82d10b3e1f8c3ef822d0b261cda2dac3a51079) (ReplayFast.packedGroup 6 0x266c52588768b8306ec2e041ad82761da40bc81ac94f302cc4be45f789ba17da52cc97f0a32158c0f6c1ed0fa527ae0a8875c92ab23642148859106a1b7c51187b914a227aa0fcc8b502420474497885512ae11f40fc871b12a9295e38b89e094471e64578474f893a05f20eec13b03b91776159874e837706ec2ee89808e0f0aa42dd8706943734941b48d2694232e540c18b968b13162443b4a0380ee11940be49e3808a236418049c590f6288c43b49b38c32216c2e845678ace25fa4d1ca03076526766708aa089c708f4271497992de349a4a6c8d908150bfe173898308520bfc575898092870a6c0a088088eef24ec4978777131922464ec88910ae524762cb89e091df123412648758f52215443a48cf944e173214bc753052e1d6a01ec98302e200f4125479192fe210416d40718f22296446780708daf032c2dd8a108a831b5c3f487da8a17142c2a048a3807a260a34ec98b0d3a15ca412c6df114506be4c181ad136606ba0edc8dd14b618fa0c9c1db03251fe615486d90dc91e964c5848d07be0bb43c8475f8d52000c425472790f6265446689a31301063e4c0815d031d1c6e46688d90815136626c89828e0f26b421e405d85fa017235cc2ed14ad13be46584ee8d570bf424e4647883e109c4cb439d87720e7452145f78ece12fa2efc3df0959136624a80b7123910d623384350d65100e19c848d12f10e3603182ff13010e1e6bc8d1f0e4a2704323437b9a0a347c392815b0e7e271435c4319953e0ab2117c9e3045d09ae1f6830084ab09c40a2cab91a5d039e0738987028a02cc4be414581ce262c4c38495130e260c0b6828f04d503f624682f51091039e38389530a9e13643cb8943028a039c07e870712a6153c26c8797128625f442a892f105601dc06880cb1316051441286df106a0abc067828104aa075410580e30252127418c897d050201dc06880cb019e0a344778aef0d9e21cc201872714f10c664eb846714360d64029840307160e3440c897f014a130426f89d90e3623643af42558a9e250c4be82810e0e01dc41286df106a0abc3d286ad0a1a17dc246899d04aa1ab40e94255812e019c155805308060e2c056897f0c32260c26f881313b103f64c086fd0ff225fc4c184db05361e5c49786df106a25f44bf80a71242232c42a80770a1e03f41bd89b10c6609544be882508ce27bc2fb8ab10b6d05164be89530f2e153c4a188250e0e1b7c41a892f055e034406587fb028a260c4c0898b02ba204c355898b125e1e5c1c580ad071a0e1c2ef85730c321ab44eb81d508ce2c0c03b831905491aae4a6885b12fa20ac03b8601050200b4549885b10560a040ea8a1b0d5611245774a938f4a1ab428686190896025c042494d8cea215441586010502061c10581d50c861ab417d848d13b1082e03b820b129a11943554a1b8502119c581849d15d90c66052835881cf1c1c2a78045142226044a98797128625f426c8825106a24bc15780e70e3600d44c584bf05ea0c644c1815d00761804056838d070e177c2b9861913a21ab44eb81d50502119c5764a118b8a1fe24fbc98d158211524f0c9810ff6173a126c98b08460f4c2054113849a044a49bc98b07ae15ca442ca1b0b39212619c81ca84bb0a1c12e84fc8013235c004477f85da0ec2004c849001109a64c18423126d048e091812102222b0c4bf416187be112c1ee8449103209a44bf81610e9601ac44286e282c31e1c0b086fb0efd22160418a108eff0f7c1ee881913ed18be442887f09e509a61ef83dd103209a44fb878704d21bec0b0426987be11243a5877e838f12e425f417583da071c2af41618892112c1ef83dd103205d4246885b087218bc4c08161074a09a41c8462f8d96245411c88cb10e60e9403580e30722082c13b898704d318bc2a789e082eb0f7c1ee88190896112424682a5055e1e1c1d289e1130e05d413b826893c30e444a9865b0af918be1c8839b12a62b5a18ac843062a13ca287c0830a1d0f2e1e58bbd0152259c5cb8b9513c22efa038c07113010216042897c8bb718bc4c144a3802a176a1e6c3cd0945111e3c18ac881df0ef442186df09e5039607280ee887710ec22343b5819e0ed205fc821017d256e21d895a9187230c4c5438f8df61bfc583838e941320d456f484f909e262a1bfc60706fd092e12589828c9b078432648a99152260a32dc8570cb510f642b85ec846b08d44c54415887a260a16dc2db12fd0ec620a898a85ff0b9c17f4229876208a2430ca0913191e261768a948d0f2b644c5445388a6263229bc98d0a6e113a29fc98d0d66291434143418a7e2632050c3410141157e2af897e85ef0bdc43042f98d0e261a0e8c1d11525096e17c825a84cb2b9413245098f121422425c84b1a49275e4eb898c8b5f034407c898d125e16ba583c48d13152c1600e80190c7d1dce011801f0c7d055e4be898102ae1dcc1524b0388ce245c03b898889b31e0c26c4b01931a13fc4c688550ba127664c5857313b2103257fc58913c92bf642a8917103912062408d2d1a5e166467e86e695f721544eb425592aa1ea44978593132a095415648f9927223e257cc2c30d512bde052881895eb24bc3ed497b8dfe25ea579c98d14fa20a2577c46503a62bb603b835906ba025c055805a95d31d2c4fb4aa585ea281a218c2410c2e06e4218423183ee))) (q (ReplayFast.packedGroup 6 0x34b41388d7b1b1a366429d857107e614d42448d971b120f6c6c344af90aa262c034892f016e20ac3ff8ae9088701dc2328442893f279c4c041018202210c490444383be26220d0c63b034107ae22184490721078617684ae80d3127c49780b700d21bfc4fa879703c20b8c041891a80d301a441a81ea89471ff43af41eb8dbe01a43cb800d00260cfc49780b70fa2020c39d406980d225fc0504069893e02dc4978547057612ec0068013067e0e944c58a1314121b7c4b481eb05c6020c3e887d30d32149c476846513160034009833f074a2824036835d0fee0e8c03487be893f12344c5442b80ee2622210c72f0e5a1b3c4ba440b8dd226fa1e8c42311410ade27c85e30eb90a3e149828f0f250a8e15185328267049c09983df07a1079617a848b03c9043e4c082b70832043a1f5c5ab149d051667e86e902890f9648b885515fa0ab451887ce87c725f440c889e849f215c375824f0d990ebe4f58752875705bc27443879b2622dc6ca437d91b6260a1bbc6fb0f46196a1afc983037205744c7435b8f4226321aac465091a0f4c22d42c7950a299c4db866a85072c142f2825284c72a8453e417d875e05f20ecca9711c5058649c87dc80fb1b7c57a87db131a1c143bb406983b20bd437f8983097212fc0b082c702c21bfc1768855068a28dc02284b913f6052c15687a9000a0df436385b704c607ac4c0815d08561d44034807d0dc60ddc1ae89ef08720a0a163c3450026011416384dd0c4e25fa163c345146e0bb425c89fb0dfe0ab41358853000a0df44c088cd0b6e05744a6842b08721d4403483ea85071c6c43d41618dfe0bb425c89fb02c2052c3644161905e2334465897d130205840ae894c83b3076400982f500aa1bfc25c84bf050613744bf82fd093a189a14ac92f13a10a0e25c86c905da12e451b82ad06fa16dc36380050f52004c17e849d131a215446c8983008a0bec4fd86ff0506263446c8983008a05b41478301028624bc4ab42839846098c4c0815d050624c41e38957028606ac3a88069052a263437f82c7057e0d6c1af846707561114398812f09f50a561f283e3129a1c6c0bf817b12060eac24c428397560f2c005830517e21bdc4c1898102ba33f417a8da1008a0bb42658cbf195627ec37f8bf90cae0a0c3888a8905361c64401897f164214f466584df05c229fc50786b119fa132c6558cb3198e2a146828ce1140a372c4c683871a721bbc5804283931a23641808143125e255a131c8cb023e0eac4be806d13de098a0ecc987130605b40ec882712f909ae46588528187148c3e940558dfe0bd425c89830d3612fc17d82fd018617bc19d86ff05ea12e434d80550186279423389fb04d624544c681e113ed09ae37f82f505da12e425f80550d36030c36f875d1a2236844f284671af22eac1e5800b130601142658cbf195627ec67e806f094621dc13586ff05ea12e425f80550d36030c36f898310ee232c4c0815d093e011426e897f049509ae46688cb1a4a102c1ae8981172e0c140a583a506f2057446d824d17e20ab45878d39129a26346e586f7000a0924297826b122e29fc3a88be306aa244c40284210e22200c38c8ccb0a7a338438f8a0502b6347469889c7134e0a0c1388d2d1a3234145428cc719661ac41e68295184517be3a589d3104217bc0228983084627ec38d83a9055a13744bf84148bdf1b7c3ae45d3919e174a251c4670d9e29bc4be449f855a16dc24f440b88ce01bc1f5c35d06b60eac367873081871b7c36a86ff05ea260c21184b90d36015425f80450186136c26e897f07d6260c15d87331302057412543eb8e961052061c2f50dfe12e43ae8055055a1b1c24f82ad0daa12e417e898308461bfc17a869b0d8e293446689fb149226040ae840b13a6001425f80450a5e1d4413581b707d6093444d889d0526263407182fd094617bc04187cb01860d044c345ef8e8a17bc30786308e8b087c49f897c8e6716344ca86bf05511b5607186ff05ea0bb425c8055130612fc17d82fd08ce21bc436872f0e6625f40a583ab055a1b5424f87ab00ee1d1419c85b706b91d164c685b713de0d5c19d87e10f591a6e44b88930eb909364c5815d0499015644688830eb9012e02a804b1011189e17d869b0e950e8e45a8afe850735e46bd874515ca189a078c46b05060e8c078468793161234343462b850218aa413c495104d2ae603b86288f87163c3e1470581421862068c98101a2032c46584d113c114de49d892f0a6d045e46b86a712a2045a20ec41d0e092ac628387a8880b262c24681d302ba01743f2840503ba0a22550c3af14050ca61948326953f01dc54ac10b005a03820c9c193130d2a4e4028a8889d7115450584ea952300640108060933b2be4425497992f2349248dc6df12351e0642a882a87b70f6c3c04715874a1332389c7130e2a26dc665469d931610a434e458184921602096c93b025903fe02183bd01fd25c64c1814112e122ce36388b31389266e5d98a86907701dc1078ab31075174642a85d08dcb01b437146d1892e125421646bb8da21aec37248c1980a306a45fc8bf11822662452ccbf09962a420edc5e503b515ae65588030ad50b9e173898a8ad735e465f84cb19961c644ce43e988ce01dc1ac426b87d209aa173c42905ce0ec21f6c85b02860fb445242a3854615ac514476981c6) (q (ReplayFast.packedGroup 6 0xb5a204c817141610222adc8590f81042653c8c2280ff25fc03f81090ab51be637c8660874310641d086488ccf2fe42d586668b0b2aec496858487eb16ac1fa46f198021bbe2d58a18828b051413846e380ee1ca236bc9130c7d1b564c5842913b108d64c582f5046914ee659853a8da7263453e88608d9b0aa44d686dd13091b0605b83908d77003c3ba81248d6f210447c46b181ee03e448886608ccb32d4332469b86a616da335c8ed13e1102e17683a70cd5051620581448cd7123426640b58d4602d204ec06305ee260204cc09d0131198635f86ee8cbf05cc4c1461385da184a018c98102ba1064018465d931a13ec426465b815a25a232ccabf0ce50cce55d8585136e331a124c98b0e96167202cc24912322eac2c0405180b20144199878b034d193e5d58abe8c9b119c48b845488eb24ec23a88aa8c972154583898c8c831b1c524463d949e18fc339463b84e21d7c696460f89f6275a278ca87124a0b820bbc673124a13c20acc15902ed178e465887c865f260446585e2865b10f43dc4327864e0cbc3054327864e0cb2301c5310cad0b5616a87f30c031fbc156435588ea074c1aa45ef9082276a229c85510b6114a2f5c64b10e1178e26883948bb3232c2cb84d5029e07e22ebc8b50bb218f22e9c9110f6d17464c380690bfe10b22e5cbf90b56300457345a38d820aa2170c2e112322eac55f458b972a2afa1bec4eb0ef60df45ca43778dea0dda2c4c8591345059617f81648b0b338c502457999c6298a2b8cce30e39154648087128a9f2404666454d90061c4a29dc80319990f2e1e58bee8a6b0f2c5f8400b8796002a054c0a917dd14c60548bf08a5f02a400544f98de21962278c6f10cbd13ae3788bec8493092432044d9849214c2170c2e10c8106b60d6898280fb27ec03e43e3802a0f8a061c8430185130e39989e4887729443fc43cd88760f32099c16902650e8e42c83a2883b10744c544af95f6263207fc0ff12fd127e00f8a90893717444c6448f9286260a16bc2d713190fa648a83e88913248c35b444d8f2e25aa224c77f1315033e06786d6876b27444c640bb8c060ed2040c0bb0101111e2d1897e888b13ac4c641dd839e077221ec8371445097605b825c862b236418a442f8df2196a210c083123507165de81c5177d09ce13b848f14f209ca202c7010f2a10f21edc85508890e564c0869112390e2619b817c86ef1bdc549830286572fe42d5870885ff0b8429842df97f216ac46042b98bd2034c2e1858b0769082e4bf8b2302220592100c3cb17c6002c5f786f683f3174c4c041eb8dbe2bd20d4c4730481068e0318a748343126c0d04189967215e459b4081867602020b3c5d71301057e17a8a3e80d301a44be413180261932047c4f9133223543ae407d901e23f2038c3a705da0e4a034c069131601c44a9807d057a02dc574407d80e223dc33086770dbe262c034892f00fa023c3e888990312057c37f874b05ea10f41548131027212fc3b3876109720f94221820082bf01c44a9898b091a02dc4fa408f80e2254c4c5848d108621044bf8aac80fb01c44a9898b091a01f4421884112fe2ab203ec98b00e2254c03480b715d224bc03888f7131623ac4c183df0dbe2264466848d02d225342f5897b11de07e436983af055901c64c58071119a123403e844b100e1daa03ec98b00e2233442a86df091a01a449780b700fa01c40478787119a215436688450c0e277c4bf84051305023e465898080fb0e9419c8a091196260403e8339074a02dc2a5879712fe20ac03b8465051a0a044b1835d015625da03eca1315d20af41ef844302be1e044a684fb027213ca038c855131601a449780b700fa1e1c4848845122a075430486070cba19bc217808f122a1e1c42a86df08be01c43658911074a12cc43d856906722822047c98105021b2c510820a80fb215436f898b091a01a449781a900ee01f42a5854d0a9e1e5c4d888350c66246c4bf882b074a020c23281a30aa20f6c4d084f105be1aec24882b906ae1124220844d06d61fd41b887ed011e0aac4c984c30586025c487886f055a0a1c2e489e702a6173417f816702961d6a0d1c92f0f2e246c041854b12fe26c42a7854d10aa1b7c1bb86fb12ba1ffc3fd84ff13fe16141d4858702860ab425c8983053613542e5842080fb06a403b88551316123403480b713ea2ba41d283390dfe0bb417e82fb057a0f7c1ca8a0908ca077c146835d136a1b3c05580b901821bbc2598353057e277c2db82c512fe01f41ba88ed06e6292452d4071922a1e1c42a86df091a0e9c17681eb07260e4442184410656276c44c84471306068c071807083470bb44c18821110a1eb41c48a0d0f36068c327444792ca20844c1442f958a111a1edc2bd075a17ec0a18983053600ac2e58a03054906a624f898110aa262c03480b70352033c07c82bd15d21e3c4d886fb08ce01dc1d28601005200d419f842107d21d9c25c86cf0f5216220d4c4cb19562e5c4b380a90016262c4c084d9184633f46d085f91af21b7c24680691a2202dc25787a10f2e1e74476896b029213ec69c8ae913be32fc09c83a512fe2c8c588842f141204443ef8165123212fc5f68bf113062eac3b382570dee236c4ad8a890e22240465987190352331c29e8a05150a347468287251a3227040ad89c7134e1d042218a6d0d52) (ReplayFast.packedGroup 6 0x23641d2871d0dbe14dc50681790e3a02144be833900f2049426e84df074a0ce450486df03ce277446c8537141a20a42fa806910aa002445582750f5213ec47b851903ee1d3417c876f0d2616220bcc97f014e0a6c23f839f0f2a0fdc0da8a15045205e4323417b93021a4446585970e5a034419c812511b214dc36f83a506722824348882900d2215413a827309f623dc2de417988de116a092c3dd07be0ff438a408580f225f40228085014e028420a8ae8810b25fc5888085172a260434888cb0b2e2eac2c084d90a5e016429886f70e5a01e469c897d074a0ce467e871d008a04941ee83df0e4a102c23884cd0e9620646e68cab080201b405082e31a2236842d98b21044a1ec4301899d0e2215ac2d881c10b9504964c087251051021602280790e3a136429788db17562ecc54385310dee05742d981b70366212c4be81e718461de469c833919fa344409283dd07be1864205847110320b8c0428cab044a10e42808178824b05742d9897d0ef204920bccda10e090436358810c822f25f405383a507be18641f180eb05c50436443852680f305e4213841f0852236438e81171022254c40686fb067225f402286df075e043408b8951129620340bc871d1022254c50f897d008a01e437d86df0b4a1d9446c8429075e25f43bc817b0dbe1bec4be83a50a6e24ac1ee83df0c320adc40c83e301420b8c2bb86a102fd04364bf80a701420a6c08687791052216c115863904e904364bf8619139e14dc230845d021a04020bfc083088d05ee46c895504e905e608b895312fa01140bd871d022e20444a9880d12fa011403c833912fa05743bc81790b660e2c09281b3036e1864232808482f725fc050829b025a2604348859701a210540bf81710c3220a2096c97d014201140ae87790c3204942d940799302165c46582ef09be28ac26e86df074a0ce4096885b045622cc233864d00f224ec36688990afe0ab2096c3390a6e100c196812c82f325f41d2815d0ef227642d9840707ba0f7c2e0411786721c744be86df0efa1c0411a817911b2107c213811701960abc26f819f065d045e46c86fb106a1b7c1d7877d0e020ce4515817b084e107c46c877d0dbe0ce4022877903ce067c3808a2b0df620d436f85a50ec6236419c854b022e1d340fd828f10b6186423a82bb0c9a09aa147c8d90dbe14dc4aa88aa82f72604465817b13021bec41a86df0b4a1d9446c877d0e020ce42a581170e8a216c1158923123e193415b893b087a0a3a0bdc97f014220a442d83dd07be08ac05f864d006a24ec1ca879904e905e638e8701067225f4022817912fe028414d817b01960abc197861902ba1eac397417b82f225fc14d897d0142011438e87010efa28ac0bd841502fe05c44d98744851f1a84345419f92fe029c050829b0c32273c29b846108ba283408687950d7a067a135cacd055107ee3dd84890a6505fe3a589810d22232c2cb872d0e0228ac36f88350df60ce402283010ae6050c42d83dd0c32156c11580bf0f3626b43268035127607ec44c826a82f71b7c4be804502ba1de44d98537024a1eac0d58a0c82f325f438086df0672011426f84dd0a9628ac1f8817914560fc42d9833912fa1de40d981b7024a0f741ef87c310321194042417993020a3c33e83010286156c4d682a9057614143a587a90ae6216c1f68639045504964be83a50ae619d417d817b02f205fc0928498846b1c0419c842905ea072c4bf84df0a9628ac1f88a3b046901e62828545055a01e456983528b8305ec0bf8498846b0ce40e5897f0a9608d41f885f10be61c1a11ac2350efa0ce40e5897f0a960bd42148045080e15cc42d85ed116628ac2e082f506720f7440c87bd07760edc214841708aa16ca2e0c98104561a442cb828f0e5a16cc18081430ab61b344d685050a8a0ab43d486110b811c7619c898b06a908ae1d289811196165c43980770e3900de49386cb0456207c3c1882d0f8a00da0e5c2f503951de617e87788f9315b42b1465993022e5446e86588f8718643a58778854f21643e14245848a0a9a3e0c98d10aa13ec14a47bf85ea14920d5c045028606aa3dbc2c71a091eae46c8965082a1d2a278cbb309e11cbe2b9830105f60bf439747a38cee16bc3fd4795808a050c40445a591b210a43ae457f916a16941d186390afd1c063ca842e8bdb1c043ca85ec8e5f050c397478f823a048440e46f197f21bc23c0c5a70c611dfe09481248b970bfc30185b111b62e5427585ca892b2b9424a868488ab28540dc846f08a91df62fa895310c918e649d864c8b631dec2e544c782ba1b7c693899d0d521f240db88b51012131c557459185ea1b522c1ccfd157514ae542857883f726042c881fb0a5617340dd8583098a236441242998dbe023c486863905aa16c414c8a3d05591dde4e2846715a511c640c8a1285d30ba43be42718eee09c20ccc471078206623bbc84b1a59161656a85848ed734941b78d26866732cc19944a589be12923a2c33908ca1162378c77b0de11cce3bd8a9c8b13011436f84df09ea13ec2c488d908fa22bc5584275913209d2397c6df141a1dda096c879116a04b42b4472d829e052c2e6472989b6214a199c54f06651c9646583a50b2e245c03b89f10e3b1b3c14647139316274c427437b99fa0dea382cdcd0cae2a242b545958b2a279216bc98d10aa))))) (q (q (q (ReplayFast.packedGroup 6 0x27427a400b90821d6a003c007001626342fa89c88017002c03e805d0fc901f6005807900fa01740ae80a70dbe07a44b284ad01de103c1c788350daa1d4a03ec00b03d20a22005c9810472001e14d80a719fa0e94688800717f201f406680bf11b6057402e80db131a372c13185f5122e21543be8da10f4225ac29f8d390c260e44517809f19560bec42186df0eb6078c40987670ec2308c5d588a90caa194c005884b0a0215ac54488c10a6a2a1c26c8bb2817f029c4c086910b2e034405f81d50bea17cc515898d0f7217b442380a1067227d417e89ce817f26042cb869101a20e9405380df1302232c2cb8691019a0e9405380a10672072c1968a090dbe204c3ad875305de1d8c46b80bf1302232c2cb869102e205cc30c85cf08061c5c4f840bf81d20f741ef8619017e2ba4451803502fe16cc2e685bf08c606ec48f88b1052903a64c08965101e1c9441440df931a098c24d87c10f420e4415e862681b701740ae83a50536028419c861903960cb450486df0ea6204c06f407d81b6017403e808113a501f603e80e9067a098a074c0db02ba04fc2cd407d80fa036e0af833b01b600f44e940db821a04b40af833b066e01dc2118007074a15cc17e84230536029c32187ad04060814250897101d2036a0afc539021a04b44c088cb131a09ac24d8a2f08a603bc4418754825b0e94053817102d212740968627072104b64c687970259043619c8354800f0e942f4815f021a26344ac8933122e06140ae80cd03ee1b7c1318855129e25243d08a09145e0cb43ad83150ece1d8c31a828f02420a6428d868d0d3e13d43188007028629aa09fc13f0c4d0616086898d13021a442cb80d105721f02086c15f074a0a6c050833914120cb406686df09e6204c086815d00ba186406f410d874a0ce450480a1014e260434885970bf603440e0839115d20bf417d83df021a2bca06fc965129a203c0d6874a80fb082c0ae842303320f4c19c80a1014e166c126824900fa0bec20986bb08ba06140c380de82bf0bd41d2815f10922562196c6ff0df611fa047c91f1246023a18ec98d016e150c2a3896b0e8e0ed2188c31d06210cae65988a51a090bc62a586a30f25071e41a86fb038d0bbe3b3872d0eb50b564c084d510650ade29087d0854f1ddc43c41e983d21dfa14ac92b05a90a464bf82910ca214642af428f8f52165425c427382a626aa11ac2e10ef62eac55f400b80160caa115c3df0d7508a66558cbf09962af2112cb110d5d04464bf811116461abc0bb417f929605fa105c417045107d6572844883df169c2eb41e78e4612fa0b6ccbf15aa0892097ccb5198e25b208bc4cb146903ae082811d0ed903364be8079131a17d4066812f0f42262c32f815d02da26043488787022e291407582f911e6075c0f38179942e05e20f3c5550aae1eca0ebc3a5045505e626f86df0a4e1f4c2c385b681d704bc03c898d12fa03344c5815d130205e41d280770cbe1a442cb81690f4225fc053847f145e1d2c46585cf006a238406e80eb03ea1b920bcc797131904be03c8262825b262c4c689170bea254c1f8868308ae217c4d040cd80f226342fa897d008a262c139879f0f3a05e44c086910b2e1fec0668429089a232c24289e1069604bc44a40cd825a05e44c0869100f22634139879d0f3e1fec2cb898b122e17d402284e9019a0a4c567867111e604e4261888f112904b60bc89810d2201e44c682730f3a1e7c3fd8117172a21544be898b046a04b43ce879f074a1e8423f832f09f60af4313412d964204b44bf8a4505ae25244a78b1109b214bc02c85310dee1e1c67e8d391b42344448b85f51b96137c27d85fb0b0e180c35481d7142e21543ce879f0ff61a443d085f50d720f2405b848505e60a4c2ab858883af32ac38886410ad62b0c2e5417980f226341398a4503ce0b5c4a4894f10aa245c2fa84dd09be285c36f84fb0b1e279445787a90a3213d428381d703de05e20f3c04512fa01e44c5877911b626341398787074a33f43d082351a7236846888dcb16221364297897f04160a6c2a4861308fe079c65582fb0a62078c37b8bab049619ec61186af0a021dec12b8a890ad61d7c08e84c684e701e4131426b931601141254263931a215414a4235931a17d424d422b80ee2874277422589962aea0fdc3db131907de4c6893105ad01e603c81d282a3054433141e7899e01620e0c8350bf61b7c49c89ad0fa21484568419f83be0cfc131417f9046122205ac0b512fd05ee3b98a5482a3160433983ea825b2eac55f41259032019208bc14f0296257a04ec84305e101e603c898a810b22044f24079808a01e404e815102961374042897d12fe045c41a8124822f1de408b409d80f205ec022897d025a1de403c809d022e25fc19c897d074a282412786df0d96249c26f8509094a1ee456582bd0b1e0e8c15388c7094e12ac3d4851902fe0f7430c871507c61bfc2ba85ef0a1624d443f8a6082ff14dc3e9417b847226020bcc68d0c29045e4be8aad014e028408b877f15d102760318981013a284c05686190b2104b603c89270d96207c3c187c50f521df43c6897d008a0ce411c82a7130212943bc897f014e04b4050841f084e0d444e741258dbe1b2c40f86fb0e6a1cc42d288cb08922602042c5d9130101e638e897d00f202140bd897d067201e40428125084e) (q (ReplayFast.packedGroup 6 0x8ae00b822a817f2b9421a406d80da2eac2e3837d017e260a0d1c46d03450a461bb81a2817f2a7449280be851f1be4219428b80f61fac23b4289856a0952036c06d130509fe49c824c84e7263413986ac82ab04dc0aa427b931a24bc42a89150f0e0d0213ac169126d09ce525868884ab0cdc1674233878608cc12a426b88521c9a131c45d08de111212ac6e904a905d6553817482ab04ac0aa4257841a0d745408358849b22d452e42498852260a0ccc8410f3a0662123c6090f3e1ab20ebcbe317f216ac0eb4217842e087c10841d783ae293a0dac4df0ab9044e0da827b022509165f18b95017e28642d5423995ca254c1de87be846b212c444412f825e3412113c85504e9045e65f8116841717e40c242058a6a195a101c773109507de114888883df24cc15b41ed9316104436d41e3916222bc0f1856083d30f1415641b3836601620f1c5170f91075e33986d702ed00de1b580368017137c00541cb99fa0f0c47a8d251a4e251c373836b0c7a198a0e3c61f0c421f420e0c6df0d6d06ee2db8a9a836724944cd406d85c2249403641af9082234429341ad827e10da0bfcd7b02fd068e65f84cb0e31066636c88fa831b32ac195418788f61d020c2c9a70e8105fe4d38d8c82eb347c69941739a3a1c820b5c6f50e11059629786f682bf1bd437b41599b9618da09fcdcb0dd904ce6e68636825b373437640258022003441088170eae009208ac66f0f45043617583a08213236420440f781ee174a080c60f131903c6009865a81d30ca419340df866e0ba206dc159130d03662c981ee81a7077c09940bf817e13e2067c41701e102ee06980ba813f2b9404f40cd8b0a05b205fc05909d5023e0da827f051604541224085908216b203ec039020101e618780d8800f001c4c5406d82ca2a1a01bc7f11505001e0038497091a26342fa89170c9614fa003c06d010a01f4036885b00f21b2c49382f50852068c51d88730b1e001c4bf850907ba0f7c40c803700c60b9c4c04037942616ec01b4085931a17d44e4407980da01e44c685f5139101e6003807d07ba0f7c40c80cd00f2021403e885b00da249c36587cf019a001c4bf878314e6071a042c9f5011d01e60368239130101b603e885b000e25fc67e83a5010a0bd421480e9010a10a417a83a500fa216c003897f00f20f741ef833908e220643f1839b01be1df41db83bb00da057417b820b0c321dd422a806505c6020c2af855d052606bc2ed8227000a193451d878f0aea0f8a036c00712fe0e9404282f50672037c03e83dd07be20643f1847100f210a442d89810d22165c0bf84051196033c1d48a2b00da05c40208025006a17344f085b303761e6428280da80db26044bf861900da0aec35389510d1501b64c085970d220f7442d897f0c321dd415d806d05c61fec1538083137a22bc45880be81d3263413185f5122e24bc3be879f0f3a1e84226853f063a0cc455a840f07aa04244a789491a22361c06680e902ba10741d884071476105c123810d03060c5c2d9410d972e0c14655884305b62fe459082ff0a5e1c2428086031512153429e898d122e29b446d877d1a7236846e58d790bf208d46008a19066634744e68d251a4e251c3af836b06de06cc08640e99086216c4c087fb119626042cb869112fe1d5413988af116203a2086c78b0bb503a628c80be81b70b5415640bf8ada157a042c0cd000e2c8417f852f010a236c4bf8bab17662a1c29886f7099602fc6bc86df197e17e41d28cfd00fa02740748da111b22e5c1d88abf19561dec12b87110e3214f40868007010a25fc05f86df013a236403e815d14760e9442d83dd07be0ce406f871502fe19e406d89c50d9e1b8a086c98d1b96098c3be87a11a72241c1c880df18460f543c88a891b0e1bc41148cb3114a0dea05fc085000e01f4066808f92fe210437f85f70dbe216c04e84bf052e235c3b18761021a1bfc25f876312fe17dc17d82fd074a216c1ef880f0c32206417180830abe023c05f897e811f023c147856f07c504364c685f5122e24bc1f2853f0a3205d44a4855f08c60a8c386856c810b02144c0807d000e0334074c97f0dfa232c2cb86df10b60274074897f0dbe232c2cb83a510b60f741ef833901be1c540bf867901b6251415340e9931a1f043aa888106fd036e4bf8841116a0a440b5408580fa001c0668981119625fc42085970dbe1bfc34882ef10b612fc04282fb05fa0e9442d83df0bbe203c30c881905c601b404182a70abe18bc0f687a8810b263413184ef0cc21e7c52b407d80fa164403e815d000e25fc36f80e90dbe036c42a892f122e17d4003897f0dfe1984042800712fe210437f85f70dbe036c42a891700fa057403c809d0e36207428c817509e9021616b8949021a277c33b80cd0b1e0ecc042809c821b25fc42086df125e03344bf85f70012215448b84bf052e1d8c231828f02d606340ba86a1077d03a64b280cd0139037e2a586c081b7263419c846508b102fe2bb83e2813b2104279407d800e25fc4c086910b2e034403e89270a12018c42087b90dbe178c2d18511019a2204279407d874a2604348859701a2232c003897f00fa0e944c085971196100c19c89f10d9e1b8a03ec98d0f82098c48b88550efa29b406980f9057a170c2728a5f0f42075c4f289e1019a054c139888b11021c2c2db85190a52) (ReplayFast.packedGroup 6 0x1e6467e834b074a119403b86cf06ba02ac03782ed05fa0bec17a811f09660a84369876104a2361c0ed83530d520162037c16f131a1e0c1a5846500ee0e941ae80ab0d9e064c0268981080a1e643fd880111961b7c41a86fb091a054c42d83dd07be0d4c40c87bd0172074c28e82630a2a05dc239800703a601dc2328981053e0c2c14e860503da208439d806f043a03ca0bbc11f09660afc25c85b7058a0b041ba837282a72634232845881e703cc0a9416f931a0ce20b1c8990a29053627f898c805f042c017404d809a261c049404d809a260a014c16300520604130411581c621d202dc0a70502016c1d28a9e804f02c401340fd8ea20a040ae80fc820f06dc14084130c2e1e2c120849281fb065c05e40e1814e2a5205ec28102ba18b40c8405b874a2bba026c04d03aa074c24d404d92fa0a0402682fd07060de41c5805b017a001c03b805300422bba05ec06b08c9016665f8cab12ce02a40b285010e320b9402c8805151208a444483251a32191446f831517561602026c04d091a016a026c15d00b616740268007019e25f41d280770e6e0a0413d802106722acc232851d00d606a401480b101c202f43de404d92fa001c1408ab9074a01dc36f8737106a057419c851515661194577823b06ba000c02680ad0162186403589650f2e089a026c02d036e033c1d28077050205743de80e101720134323878b0989016e36f898d09361e5c07386070c122b42010c78d12a6039c2be401f8032007c010805a80d7001c140898d091a01ac4e78619076101ae4c6806b068a02b439d820f043a111207cc9ef01560fa2069c90b131901be232806f026206ec40540c585561834220807580ea0dc41ae406786ba014c033896081372c8407c409392fa0a2a048c733077501064c68b03095d008e4c180070046262a003c00712f9008e4be84290082254c011897f008601dc0498465013601a4048409b81a612342328981050204ac39c815d1552112c34e409392b20102048c5ff0536024c048816f052d01064c58041004625fc2ff893305ea25f407e8a070f4209ca020c02312fe262c11c80a712f9008e4be85ff000e01dc0118953126602642ff86a312a6152c04d8040813321544cf4041847a083c10481cd025605dc4c04023800e01dc35182c312660e9404c8ae513160bd451f8523004618ac4c085fb020e008c003885500ee18ac4c0823d018a0264572898b0a460e9417a8a3f1292253c35182c3126602dc08a87a111d21e743cf833107321fec421825d08a2158c1098ab90cfe239c3c582d30c8201044f24115816e02c4161814d1086103c19c849d03f6119c4c84107872625ac421814d09a6277a020c8b103d1008e04c8ae513160e9417a84290d4617fc499802308ce1194234846b10aa07ec1aa87a1016e0cc455a839905ba06f40228223043e069a011c09915ca262c29184290d46088c11e81cf043e0104572898b074a0bd451f8429000e01dc011801f058624cc05880b7103212740008399108611440a681b111e623a43c3879f13020d643fd88c904ba041a020caa3008205c404840999316215417a800700ee1a8c2ff8933133e14341e282f5000e01dc35185ff1266267c286890704ee01a42a180990502026c4c085470a8612ec08a4099822a02640aa8980878b241c2e882f9085a16bc4ef83e1017509de003807701361e4c04c898102a9026e14382770d09025604a809a877f2afc399409b813608221ddcae70b5506b665f81ac876b2c44532402785fa05c401343b3848a0c543b9811882ef261c4a98176835b32ac38c81ac8597261c4dd893c83130b2c0c48a41117e22f4561434b874a1b8a062c077050a11ac10740078516001c4c340c1818203141a543b183ba12b21cdcabb0c8a0b1c0ba839a87430a2c4c3800713050a9e53b82a6872b03344db8aba864b10fc1ca42a78a560c9415343958e7e2b6c1ca439f8516261c00389828737056c4e3873f072b294c09982db025a0e3e21b8ae507e50dfe53b82f1064a19121bec033021d0d463cb835080e3210c41a8070835b237c26582e5045222240d6437b906215021aac98d0d6a12f41a8c7a110b9098e131898c85170a2c4c1434f9316104420d840c869702e44cb41e98ada07a219fc5f905b50cf626a8adc865f2afc18a40f98b8e03e216ccb21172a2afc32c80f885171e9c4c540c38b6e030a0bdc2d9051503e6590897f0ce605ec07c41618b6e0582196c86710d61732195ccbf15aa0c3a194c63f04f106b64e386450359061e15c8d191112056c1e18adb02fe17e40c341ad9a320f0c1378328830f061c0d643298ee21d0c0ac8437027e17e416d41ad82b20b6c0d6428394320a0c18a4327938e0c7652982da862b1ccc37742999a220a62173c88902ea16641734299853205d468c8480861f132c15b42eb997e29dc17542f18cca1eda177ca4f025f32fc09742eb899614aa174c4cb0c890b9e67e8644858f344416342d98fd201ea0d0c3cd034232d416c40f1801a03c20d9c4d90366260a171c98305fe13c216dcd99069d0b3e65a854e8267368409941599b4205620b9cae102e50b1e2b88172857314f40b942b795c21c7a153c2c70af10a8e1638d0685332a146834297850e09dc340429589c2045a0f1c1e312fd091e123898c82ef0bc44c340f982ee260a07bc0f901ed))) (q (ReplayFast.packedGroup 6 0x5ca062cb97018901e61868078832b26040958194836f22240d3cd79138e10fc6c38d790bf201620c9cd190465061629582e682e70adc0b985990b05056665f82eb14ee0b9a051c185014504ce67e8d110571047e5fc83f48143073c05040c7818e1d7c38140c5957e199a050c74f0c85024e4c1803b0f62069a042c981050204a44d2406b850206dc54540138c8e0d7a006c00d1302004c17e880712fa11940354025847629ea009c97d004a074c009406f82b601ba02cc73f00b100360e9800d12fa0094009c48d12fa03c4246897d067211940078212801b003465580a112fa009469c800703260bf4099801305ea32fc40382fd05f617e46bc84cb0126308c246897d17c612b440c874b05761cec15487b9010617ec2c68bf90b56031408f816b1b0e25fc59085010e322eac171820510722a2450c8a3311be05643658085063609820acccfd051904ce40382fd05f61bfc46586df091a25f435f842f10ae1bac428829d06a60e9403b846500260acc504835d042620642db8a9b0e7501be39f813280b30c74010400d92fa00940c9848d05da0e9c0068339072202c430c8059071a01bc0e940a192fa05644bf82af004a25f40538013014105660c986fd055e26044be81d300d61192099c3270041004e009833908ca12340ef821281470b6c010406780ce0d62010c02102660562014c0a30051014619a8050857f0c644c6409b813625f205ec0bd1301075e00381d68567145425a402f805e25f207cc07701f2263204cc4650132263208fc11f12f906460c885ae845b2b9411642a7854e0baa158c37f025d064e0c9897c81232f8c04842a1853a25f405381c112fd01b6588806c804300841c7429f866e190a14ec34706b50a5e421880d072508065d58983000e080209fcbab1306001c5f183ca825b0e7c4be4021827e0084096406f804201ba011c023131901ae010806a80b3008402c402580420092147c93313190a36010839a85170d444c64133804204ca13bc28f131908e611c898c833306644c641af835e26320f7c1ef1319098e37c898c83d707ac4c642618042111212ec769131909461f4898c817f02fc4c6400980122632073c0e71319093e581898c848327cc4c6423d95ea263205dc0bb131908ae23e898c843b27bc4c6421b8a5a263210ac4d31319084e01089ce841b16e44c6420989ae26320f6c957131907a6179898c83c30f1c4c641d98b4226320e8c5bd131906fe1d6898c8377149c4c641b1925e26320d4c4fb1319069627a898c833f13f44c641978f3a26320c8c863131906063cf898c82ef18244c6416f90aa26320b1c90f131904c642f898c824b245c4c6411592922632084c94f131903f6516898c81e7181c4c640c58042109204bc1c116462eac17083be80fb259c05482df100a07040ec406f931a0ce40378981130626342468025001a0bb41d3861307220e64058861900b2273c227846711961b2c49d8093130e25fc37e8843037e1b7c12782b080df26344c182ed08320574084848d004a003403486df09e601143cd86190d0d01a6420861d00e10086010898a80a301444c1405b824a0a92026c98100620df2016c09318450086246897d00420ce402681d3074a00b43c38a0900b607ac053847f0f5e028437f844301e6260202dc48d009a25f40108339001e00b41d28a090d32020c02d8619153224bc03b846503a624543c3897f038201a446287b50fce0d8c037809712fe25f41d2833908ca01dc0168787125e01a43f3836314121a6428f8093130e245442a807d051d025e4c084431556083440c8115042a086c1598003147101f62c688c880df25f40108339009a00b41d28a090d32147c041805b0126261c57482bd08860a3c4c0405b815a04c2026c39f12f900b6026898112fa0ce41d288551306001c0ae805b1556074c232807706960a044bf825706ba127c3678003003a06dc01680fd0d8a23b447288cd0ed222d42db80698dbe167a026c983091a25f4010833906961b3c49783a510aa1b7c504804d12fa0e9419c8a0906961b3c049807708ca0d744c380690df201bc0a982f280df002436f885511961bf40d7858d037e21dc476890f115e25bc57a404d92fe029c309847f01421bfc11588cb0966038c3b483530cd615a2007c00f00220bf438a40218f2e24bc0e9804d1302024c4c3895312fa215403486df0042039c41a83a50672119403b828d06ba02ac24884ff0f260a4c03e806f12fa01dc23283a506720d7414680ab0d9e1b7c0e9804d130210f421d87fb02c6161c14b806111e218ca03ec97f014e143c31981c71306138c254807d0189019e04b806682c718ac04b85fd1301054e2e185c5035d047e1a281d081430284574406f874225f2006c97d001a004c05681e080b326340cf8828804b1bec0b7898d091a01344c0883500b2009440f80f303a5009602c898d009a260446586fb02de12341a583a508ca01dc367835d004a2634232848d05fa0e2c40389cf0a2a108439d4025823e280c184830b0f4a20640e9851500de246c3b38083004a06944e7411f9302232c37d898d096601bc0e940f38d96232c36f816301e6117c45a859310b617aa079c8cb09720cf4364406f931a20a428a885b0d3618ca02cc5f9000e26340268981119635e468886fb099605bc0498c23091a2f8c5ca88010f06) (q (ReplayFast.packedGroup 6 0x17e41d2898713160adc611828f108220c45048b2305a60a8428682e303f62b9408a8291100a034c0e9806913322a240e7824f195624a45ca809700dd0016002897d130605bc1d2898713160adc1478141051a20c4504829b010200f416983370a1a274c0fd8821022a1f643d680d304d2260407189990bc21a3c0b34005849a07b41568143000a040e4be8843130604b40b783a513160adc1478841141225fc169833706760a84286829b03f62084572810308ce25cc0e982ab039e2642093c0e712fa05bc1d28297130e262c15b828f0dbe0bac4be86df130604b40b78297130e262c2118141024e04741678055075e051c2fd80bb1302038c0ae8281042e2b8c180414792fa039c4c183a5130e262c15b828f02922b94078828d007a0b5423f412792fa260c0a084230dbe05bc1d2828f0f5224142d486230b4e038415685b7000a049c12f86df038221044fc81a9028e0962093c97f010200f445c89d30376282419b849d10421eb409382ca8377097c36f81bb04b2051c3ae42eb951a29a411585a90c460a3407080a705d628243e3850d03f62b94105886710d2074c03486ff0966073c127898085d725f41d283af096e027c0a4428d833225fa0a4c28d029210b216ac98b08460adc14783370a1a12744108ae5126d0b3e4be898302de0e944c582b7051e2104504897f066e0cec286803d10420a9412582bd13da011409e8980859725cc155429985660a62162c97d17c60eca15dc8d907a10a6614b8987056e0a3c162429792fa262c3d38982851734e4073c98b12fa039c4c387a7130509fe0b7883a82ff33f4322829902fd09864be846700ee0abc1ab4253831a05d211fc97d15ca09844b5420b95ca210c14b82a1073107be1148cbf09961c64129899d1432063419241839a22212c0c340eb938e34641674071830207ba00bc97d130e039c0538239025a2f8c61182ff01522eac1718291130601dc65f8109022a2b9468883a51a7235e413d8cfd00e209d46558229099604f400b828311be060a038c97d130e029c13d8cfd02de17e411c812d17c6308c17f80a905c60a4436f8077197e2b9468883a504fe08fc082800301d601bc65584b905da01c410541838c8a061a09ec97d020a04740738ae5130609d421180a704721b7c08483a5119612e414586ff00aa1d6425988311412074c46a82d302d20f5c09e81fb0cea263c069886f03061a3c16a428b92fa1b7c57283a5052e082a13ac97d08460bb40158275156d082e25f828b03de2442037cd871af234444c380e71a72308c519820b157601bc0d388df1112128c50c428382de1b7c1478d251a4e1aa43f687f5116a169c06c88d3115907e64be89830846039c05386df15ca004426d814f029606a415481fb057607bc41080690e92074c42883d7027a21bc33a898f030607e211fc12d17c6308c17f80a905c60a444c380e71a72005c354832b065d074e4be83a514121aac37940e192fa1f543e982d31411005e4be82e3184628641418253157e2e5414080e0802325f4008801705f625a20ccc8410a4606640dd84df03a506164be82f50512230c39589d282e707d4165401f92fa01dc11f89d5003d01be6888173030a01ba167c3c300410916000814d036209ca073c319080a039c0a6402d805a0912046c97d011a10aa0fbc1f7034d09f616782eb04fa0e52195c2e5065609f60318cfc8387193c333411b824e1f32012c97d04fa070c08d8024865f05b40db42e985d20b3c1ca8174864f08cc0ad43259af2061a006c00d0969061e006818682a700340a9898c84bb003412e4023801a008a07cc00d01f101060068040851f003414741ad801a06b2145c00d05150afe00682be84ef003413b4227801a089c4c64273801a09ca13dc00d04f508e60068238833300340cc4247801a091a0d7c00d035d07be00681ee83f700340fd4179801a263426e892f02f10b5e00682d684c70034131431d801a1972080c00d020107ae00681ea863700342574319801a126a128c00d04a102fe00680be861b003442a898c8013003400440e7801a039a185c00d1099093e006824e832300340c84241801a0902179c00d0a7d0bc60068340847b003411e40bb801a02ea173c00d09ee263216ec00d125e2632115c00d04550876006821c8437003410d42db801a27f210ac00d04290b4e006835a841b00341064209801a08220f6c00d03d90b1600686c283d300340f441e1801a07820ecc00d03b1074600681d0837f00340df41bb801a06ea0d8c00d036106a600681a8834b00340d2414d801a05320cfc00d033d065e0068196830300340c042b7801a13b20bbc00d02ed0ace00689c281a70034069416f801a05ba0b1c00d02c504c60068130855f00344e54125801a0492151c00d0d690a7600686b2851b00343564115801a0452084c00d021103f600680fc84c30034523898c81e7003407941cb8b16072a119c54d0a7605ca109cd1104250896112897c828b198c0a2421389960b9a0c9c2a30325082e17282b910960ccc3fe8a18840b32fc65584cb11be061205ec9810ea202f20bfc145004305fc105833f0041077e655866505e20a8c67e80630cc50036006898a81bb2eac1718981172e037204dc5ab17f2293c588809a83a725fc4ef879081bb260c5d588db065d00360068982806b00d406e41739a22) (ReplayFast.packedGroup 6 0x25f44c1800713161e9c5d580611642019c4be8c2317c62e5455f82e1001e047c18a802311ba2954016406780c2003c033897d1316260c3d38c2300c22c845ca82e105fe14c40038be3100a2a242d58bab17f201cc13e8a4f16220b62039c28b12fa2fe44c589830f4e308c0308b21172a0b8417f8531000e2f8c4028a8906ee154400785ab175633f468882b9034e22241098d251a4e251c1b587f10c7e2a0c58881a080e325f44c1800716422e54170898b0f4e308c5f1811f17f20bfc2988805151216ac5d5827d149e2c4416c402d962200b2033c5fb0331005e4be898b0f4e005a030c0e712fa003c053898b00c2039c4be881505ea0ef4053825b0aa501864c08239154a0b4c16e816f04e6091c0798276805325f4073825b154a0cec19b82d30c8600a2021c1770cd90106688830e807f03cc0bb8276805325f40058564801f003c0038982801f039c4be898b12fe029c0068aa505a60cdc040823905ea0ef44c1881500860a6c07f84291042154c180803f0432088413f400b808225f2002c0e712fa0e9414b898713160adc147816f000a0bd4005897f002e02dc1508ab5001e0a5c4c3898b000a00a44c0828f056e05bc00585fb0519003e14e82d70d0a1e4c233807701f20874189898102522064000897d1316033c1d2800f06d2019a014c0e712fa0e9414b89871316001417a820b051e0adc0b7800b002e02dc57280b50f5225fc29185630052279403086c7055a081c3c0406193160bd40b7826b130500a64be82a105ea0e94233812504a227a4367825d0252092457b822c802f261c009823f13160a3c15b816f001607044bf401381ce25f44c3898b074a079414782b702de002c4bf829d05b6091c16b819108ce01dc41e8a4301f2087424383b7001e26042fd87fb0f09003e4be898713160adc4f480e3001e25f414080230cbe260c2da8429055601841b6821f04461752007c0bb0f09002e073897d05ea029c50382390a190016073897d02de0a641d28cfd052e261c4c582b718460a3c0968be300ee001400780a701021b7c00b82810016039c4be83a5014e0a0403b8a951316033c0b782b7051e2b9424580bf053a0b6c4f4839d01f20874576812b0556088c4c1811306da004a005c011005201cc03882bd039e27b4215824f049a02640fd84b901ba0b4c0d48b23013e002a039c0e712fa0a2c1d280a7025a0a0403b8a95131634440408be3002201c45cb89670152057c01489ed010a18946c38cab1096132c182850100e5005e4c3898b0cbe04b45f18c23051e26045ca85fb0b8a289c18e8983175608040d48ae5022a04240fd81c100fa034c5918a8900d22afc0d1801708ee0dec03d4017862a1ccc03580170506025c0a5814f0659025e4c1829b130e042408a85fb13161b7c0b78d27050605ec08e87330ebe005c09b804513c6092c453400f852e261c007828c80e72a4c0d6402981ce25f40538011074a1d2c15280290a4901c64be898b0bf617144c181a900ba07ec1528643049d01ae68882e502da0a2c0738d111af222240c381a704ea0632034cbab05c5003e4be829912fe00ac096816f074a0a5c4c3898b056e0a3c2fd89831302003c572848b017e0a744f480f902560154033400f852e308c590812d17c6261c2fd80dd053233f417f80a9060a2014544816d052225fc015800f052e261c00285a912fe002415b828f0132045433b806912fa039c14b8987000a0adc14780990cee045423381f112fe00240b783a50746279425c8883111a078c4fc86ff041501a60f081ed145213742b3400f81ce25f4145812d052e261c2fd8981053227a40958d7902660a0400285a91306262c32f807719fa0adc147800f00d2108c0a08449031a23fc6888243030e083c425821f009d01a64be828b025a01dc1d28cfd03da069c001817504ae02840c64067851e1b7c29180e080ab25f41d2807706ba2604067807506de0da405e8107055500ae16981c0800b25f4145812d17c605bc6bc829919fa0a5c4c3898b056e308c1478983027e049c46c8005057a17ec05d8981060a038c0ae828100d20a4440289e9042e01ac5448467017e22a411481fb05a6050c59080dd031a060a002c127146e23640b7829919fa0a5c4c5828f000a025c038802b12fa025c04080a7024e23644c183a51316050401e89d300e6025c14b8987131600f40408005024e28dc46a88d71306019c367813912fa05bc1d2898b02c6094413082d305aa08f402a80d912dd04e60b782b705e6262c13188cb0d8e0afc0fc813c80cf025c14b898b007a049c4418a37000a0a640388983025a05bc4ca8467027225f40738081014e01dc1d2898713160adc176827501420b545728a0100cd04e613188cb12220aa41a984b309a2214a039c98102ba27b43ec898f0e9612741668072805709340a3814912fa039c4c18297130e262c01582ed056e098c48884b9055212fc0228139082a1b4455b414984c6232c48884b9055212fc2688728828f25f414580a71a22260c14d813f025a01dc5f183a518462604182815d05022a5403488a9052220144258a8905ca07da0a1c97d01ce0e94313847e812f0a5c146898680d325f44c382b702e5001609388d511ae236414c816f052e261c14780050e7a335446a88d7027e2eac4c18cfd130e0b3c4be8003023a04b45f18cbf02de)))) (q (q (ReplayFast.packedGroup 6 0x212c1a48990800725f4073828b00162e544c587a7130e01845908bab157e2604031802d003235e4611800717c6259c05482e1100a2a241bb83a519fa003c17a8d11001a05bc00980e712fa009c00e816f001a002c5ca898b0f4e261c0308b2117562afc4c08063074a00640f280031af20b840038077001e308c6888be31a4a349c50d899d10960dac2f28023062a004457280bf048e0b6c1ac87fb05f20a1c00d401380262b9408a8109047e03c44dc818505e232ac06980170a9a047c199818703be199c0bd81ea8027039c4be8027003a05bc0068bab1316002c4c087a7130e018c1d2801903ca000c6bc8b9500c22c84170800700ee003c6118d1117c6091c00982db01320bcc3fd811f14860d6407c82f9076e0a1c00dcb1115da006c39580a08023039c4be80031096262c00589810f4e261c031876b1436349401683a500320794003807705ea03c4008839111860d241eb801f037a0a1404a402792fa262c3d3800b130e260401f800e803f262c214882111760a9200ec6dd032e05bc07b401992fa262c00589810f4e261c031802d12fa039c00c80ad000635e40058b9513161e9c4c3806116420b844c08063001e308c17a8d11000e09b41ea818511860cdc12a83310bba2eac55f8b11058a006c351802305560b04002401b92fa0a2c3d38c23000e2f8c4b380a905c2201454483771956153467e83330266056c55f8077074a261c2d58bf903ae006c0ef866506ba05d468c89c700420f0c0c98d27128e0054194401b92fa0a2c3d38c23130e001c5f1846b08d20d346928889138e00841e18d1903be0714333401992fa0a2c4c587a71846001c5f1800b172a259c054898700c22c84170880515120ddc00780b713022b94106811f0aa22fe41c28d7900c633f417a8d110b562eac0168abf07aa006415e8131037e03cc2e1858d03a201c440c82f304ca07a4588869502661774144825501a61a9c0ad81d71956077c3678483119619940ba887702fe271c0fe818904f200843b980c68033006c4be898b0f4e261c0058981001e2b9400e86fd003100764be898b0f4e001c0058987001e26045728063050e0e1400680b100060e943218aed007e026200dc97d13161e9c4c3800b1302018c01683d50282003c5728385016202b41d2801b0c861eb4152882101c604d4006816f048e00744be800b13161e9c0688986803b0aa408081d908ce03e403a8042803725f44c587a70016261c00789810dfa00660d48244800725f44c5800b13021e9c4c3806308520bd401d801b0006171451385c3005a0eac149801f016e0f5400c88910002007200fc97d1316006c00184290076197c2d98077074a1ec200ec14d0929006e00588cb1301000e073897d003e25f4145800b172a262c3d3898700c22c841708c23160a001c5f18bab157e0c544c08063005a006c00e81190996000c6bc896701522014544837719fa3444144802919561aa411983331112056c4e38021018e19945888a64803f007c005898b0f4e261c4c08063005a0504013803b00ee0e94007842905ea1ec402980930b660a1c1498169104212744b4855309622b944218083001a0854104401f92fa002c4c587a7130e2604031802d003e0af409881bf0b1a206412a86cf111e21da00fc97d13161e9c4c380b70006003c17a8019066e00a40d8801f019606040bb85030a3e09145728a710fae139c289401992fa262c3d3898700162604031802d07aa02b40a0801d0036006417a882111862b94021402992fa002c4c0898b0f4e261c031802d04aa1b3c0b78352803f25f44c587a70016261c0338980802b00dc4be400b931605bc4be80e705ea0e940058ae505ee03c4214800701b62764006801505e20b4c55a80cf066209ec0ae8a3b158e11a40dc87370f16103c18b84c4802b25f41d28467011a127415280a504a1002e073897d000e057421482f500ee0e9417b828100160bcc23382af13d204a4095849d156a03e410e82510b6a095c155864300e601f41b380a50c2e19d2005c28b12fa1e9c611801f1956001c0148b2105fe2f8c05481650a020574214807701b60bdc14081d5056e090416f8a890a9a16d4425800b002a09ec67e8bab05c6047c0208333034e3444444401592fa0cdc00a82f50502274c12a82cd0d4a1b3c40d857b08ce2882020c53b008100ce0ba827b19fa0ac2005c0e712fa001c14080db05ee075455c80cf02ba10a417a83a5006625f406d82f70b6a0a040ea807704820e940cb800b093a0a9440c8065055603e418d4033829a00cc4be80e7000e036c17b85b50502075455c80cf08520bd403b83a5001e04a40ee800b0af6084416982b3156a02bc074805b076e0cc41b283f905921bf4521897d0192055a02dc23b086100ce24e8ab5072e0edc0dc83170b65007e4be83a505ee007c0ea81cf0c86127415a8251131610a40fa830d05e5007e4be800700ee18ac00f898b12fa039c00382811572033c1d282f505ee0c8c18f832100fa24fc4cb8129093a2ad200fc97d00660bdc140805b131625f400380770c5625f41d282f5006610641888007061a0a043c486cf003e16d4155405b931605740868789010a00c4087849d00b501f64be808e80e725f403b83a503160a7c3144067801e000437e82a8808725f44c589830f4e10a400782ab009e0a4c0218276805b) (q (ReplayFast.packedGroup 6 0x5bc12387fa803b25f403b8388802b005c009800312fa00640538b2105fe02a44bf80b3184633f400e86a30d421a9c5d582df05c62a24148811f019a04cc00f80250026005c001828b003225f40598c23014e2c8417f80a912fe00745d582e3052233f435182df1512047c0668133130635e40ad82931316050421180231956132c46f8015160a013c0ae8b95157e199c331817e802b000c00c801712fa004c145802319fa02cc61180a716420bfc054897f003a1a8c16f8a8917560b8c08f80cd031a05d44e38291026635e40ad8029002625f41458003002e006400f833713160bec1ea82cd19fa02cc61180a716420bfc054897f003a1a8c16f8a8917560b8c08f80cd004606340ba89c71306050414881331af2056c1498d111a3200b4009897d002e0064001828b014e25fc42086a30166308c5908bab05c6047c65588df09960bfc054829119fa0b7c54480cd026635e40ad808300be0aac36f82c3034a005404d866302fd00b6117802d00260a2c00185ab003225f400b80b30046029c4bf801d13061a8c6118b2117560b8c08f8cab11be132c17f80a9052233f416f8a89019a04cc6bc815b17f205fc33183e7149e055458882d8805b212c1e180208053349401083c31a223462012c0130516000c00c897d02de0cdc0008cfd019a01dc1d281a702ea2104006818d056a05f412882f10302009400c800301e6053448884c109be079a012c099022a34444448979115e23541154023803225f4001801f066e262c17d83d5059a029c4bf801d130605043518293016202b403b83a5056a05f406f836108d211ac3708841004600a44be80e70032008c053897f003e262c03b833702fa11ac23483a5056a0d8400e89830846050417d86a30526012c02b804f004a0144324841107f6103c060823703fe0352014c60b147208dc041805f010e11e40d282ab01120da402481bd008e2022011c97d003e262c1d2833700ee05f400e89830846050414981f30046012c02b80d48047004c00c897d0516000c00b80a712fe00744c1898b003e0cdc26583a5056a0d8468883d501be0bec1668423028233f40598c2316420bfc05486a305be2a245d582e3023e033456a8941172a2afc01189c7004e0562011c013051600644be8003002e029c4bf8bab16422afc0598c2305fe02a4171829119fa1a8c16f8a89023e03340998d7902b60a4c01080231a3204bc33383870c7e028c04582d114a5009e44482030ccd008e4be828b0b56005c0018019014e25fc3518bf917562c840598c2319fa0f0c47a8d27128e1b9c00a863f1622045a00fcb11003e007400c897d002e16ac00980030516029c4bf8983103204ec4c580ad104202c432180b318462c8417f80a917560b8c1488cfd0d460b7c544811f019a04cc6bc815b17f20a4c01189ed0846046c16c804f149e29dc174812f138e008442583c31a223462011c0130b56005c001897d00320af4053897f0166308c59082ff01522eac17182910d460b7c544811f15aa2fe4007816f149e2894006824704ed007e00985ab002e000c4be801910320af40588643014e25fc00e80b318462c8417f80a917560b8c14886a305be2a2408f8ad517f22b9407e8b11003e003c0b78a4f144a0b640068026803f00644be80170b56004c001828b131602b4053897f1306208440c80b318462c8417f80a917560b8c1488cfd0d460b7c544811f019a04cc6bc815b17f200a200ecb1112fa005c2d5801300060a2c4c5801d130602b400f8d790166308c0538b2105fe02a45d582e3052233f44028a890046047c066813302b62fe4410881915ca00a400985ab002e000c4be80190166308c0538b2105fe02a400e8bab05c60a444028a890046047c56a8bf9003e206415e80b10c8603f44bf800f02de293c51282d9001a009a014c9ed079e0b646558a4f0996237c331817e804f093c151818104ed008e00c897d003e206415e80a70519007e4be80b3003a02dc0cf80e712fa000c00b80130516006457281150212262c4c18d1105f60cdc20788430166308c0538b2105fe02a45d582e3100a2a2414880b719fa1b7c006816f14b200142b0811f019a04cc00f80230032039c4be8ae513160bec19b840f074a045408480fd1306344405b8843014e003436f8a59000a007c15a8361017205bc12882a300ee05f423584690ac225fc1ea81410846213c1a780df045a26043c583ef10f2163411781a9010606d2011c1a70456222446c88d512f207d44d4401f802625f400185ab002e0a2c6bc80b31846029c59082ff0152262c5d582e3052233f44028a89023e0334099815b15aa2fe417d898315ca08140c689c7034e346401083d9039500764be80a712fe25f4547801901e605dc00e800312fa004c00b80190166308c0538b2105fe02a415b82df15122eac171811f15aa260c0b281a301e605dc05880ad1316236c6bc801f05da1c4c0078667157e09dc5cb401f92fa0064009828b0006005c0538b2105fe02a40b282b705be02cc6118a89034633f4171811f019a04cc0ad8bf901e605dc65584cb04ee237c5cb815102fd007613b89808037006414782b704e500664be8987039a260c133898a802f04b45f14013800632fa008c2d3093a0a7c12782f0801f0a2c1538a77058e00cc0d340038006260a005c0e704160c2a003c97d1a4a) (ReplayFast.packedGroup 6 0x16ac00c8013002e2c8c5ca8c23000a002c5448ad517f205ac0d181c3001d004600980170b5625f4001800912fe0a6c0028bf902d6262c3d38c2300162a240d18cfd019a04cc02e801b003225f40b7800d0021006e073897d0516344400083a51316290c07780450cf6092c42581b6802b25f40048b23000a262c3d38c2300162a244c0828111b605746bc84cb17560052004c97d13161e9c611800500162a24004400b827e0b7a004c013002e16ac14580e712fa262c3d38c23000a2fe40b583030aa233f40668133000201dc1d284cb1756002414088db02ba35e400d85ab12fa0a2c0098003002e00244c587a7184600145fc816b0606154467e80cd02662b5468880010016069c49e8204803700545908081152a017400d81a713da092c3a580fb0aa5006e009800319fa033456a8d11040a22240ca884a802b004c2d5897d002e000c145898b0f4e308c0028bf902d60c0c2a88cfd019a04cc0ad8ad51a222e5c55f8667025e05640148d19138e065401882710041002e4be80030032098c37e814d02a606bc10d898b02ba1b7c0008077074a108c44e809d01ae06aa004c01912fa000c00b85ab00260a2c5d584cb13161e9c611800517f205ac181855119fa03340998ad51a2226045ca86fd1af2232c0b7826302b606bc0a681530b1a161c1d48ac316221604004897d0b560a2c00c80130006005c37e8263029a054c0d7821b057a05bc0028bf902d60c0c2a88cfd019a04cc56a8d1100020e94005897d01ce000c4c580810e96003436f800100ee0e9401e889d12d2127404e80bf06ba15640bc400b834e003c10288890cce00bc101400996420b645278a77025e05640bf8d19138e0a5401087730c7500164be898b000a308c3d38982800b002400288db1305001600c80091302002c08a810912fa262c14783a5000a2efc5de85e10bce23742f285070c0205ea002c0050dbe0382005c01b05a623742f2897d00320adc1478077074a262c36f8005013203842db835c8013002400b8013000633f40058023004a0c5409f880505222a240668133003e004c1458cfd14ee0ba44e3826f1af2000c009828b19fa29dc17489c7130604bc4c580290e1e01646c3814108460a2c00c80e712fa00740108983000201dc1d2898b1a2234641e18d251a4e0dac36f85fb051a040c00a808114860d6441080e5060d007e00b8025027e0ddc005800119fa26046bc893d003d00260158b9717560024112402b97561602012cbab0365008e00c80e700160adc1478001131633f42338d79013207ec57282d3175604fc10083c91956140400f82e3060a0024591401f802e0a2c2658cab100a0c5454483270051001630f851b0009002e0b780230016007c4be8003002e04b4009828102de17e4147800100ee0e944c58cfd13062eac09f87a702ba00244bf8b23152a0a6c171834301ae132c40282910e6602446558269049a01ba00fcb97003e039c4be801700060e944c580010dbe005452183c1050201dc54a8b9712ce02a41478983060a057414d880506ee0a4418a87331512009400c897d00060a2c4c5815d1a221b7c00a8281056e0a3c03b83a519fa0414160851b034a1fdc1ae8361017e01340f74025800a187c30d81a5057622a442580250032000c15b828f131633f405f806a804b0d741ac80ab00a9008e0968b9513022eac00484c8803f25f400c812d12fe2c843518bab000a048c1da401585a60052005c01912fa05bc14783a513162824169833b00160bc417e874b053e093a00ac28f1132071c002400992fa039c00c85fb0dbe0a3c0008077074a262c351802b000a290c09081050186087413b818103f500064be8017003201dc1d2898b0166029c05b8c2312fe2c8400a865f003e0f5442089831756108c00486df001a05bc0008981172a170c2e28025157e19d40d488cd05e2058c069821d01f209443678353004600b40ed854100f500b633380b502c1008e0018017003225f4009828b074a00544c5801f07aa260c2118001130200940b7800d0b8617140d482f104a2197c33a8d790166308c0538b2105fe02a4034829119fa20145448023019a04cc0ad830900510006009800312fa0a2c00c80171316005400f89831af202cc61180a716420bfc0548069052233f44028a89016e008c066813302b605bc006842302822eac1ea80b1015a27b446d87d90e9600041ec89af15ca00a4123802d003225fc42082b70d461e440028231033a0b9a016c7fb018900a60098003051629dc09782e9138e0514010402587020e145754023802e00644bf811f0d46008a00fc97d0026005c00c828b000600940598c23014e2c8417f80a9002a01a44028a89052233f40068983175605bc13182470ff626045cb80dd11b62afc56a80cd001e199c09982b7034e007c1294025802e004c1458003003225f4053897f001202cc6118b2105fe02a400a8069100a2a2414880b701620e944c58cfd022a19a44c18023019a04cc0b781a702ea210413186df001a0634012828b002e004c001897d0032262c05380b318462c8400a80690cd2008c67e82ff0152201454480cd052204cc0d38175031a098c4bf81530109009640c849d056a09440a98a59031e158407189e4804716ac4be80171642047c50c8005024601b200fc97d0032003400a898b0322026400e8819010a))) (q (ReplayFast.packedGroup 4 0xe940038b050072092c00d82811529001e009897d0006005c2d5828b001225fc14d800517f205ac4c587a71846002c54481a319fa03340998d11001a236400780130516005c4be80030b5600345d588d9000a2fe40b5898b0f4e308c0058a89034633f406681331af2056c004897f053602045918d11007a092c13489d30cea28440038773109622244e3802107862c4468c811105dd001e4be8013000616ac145801701ce2eac55f800517f205ac611800b1512068c67e80cd026635e40ad84cb15aa00041d2898b000e199c521802901da01e2007c1a71112212c3b988a900350036009897d0006005c2d5828b003200145fc816b13161e9c611800b1512068c67e80cd026635e40ad801502de132c0048b2312fe003436f8ad500222e5400782d305e2058c069801f12fa000c00b85ab05160a6c0028bf902d6262c3d38c2300162a240d181331a22008c41f88310b9216fc4ce8269036d008e001898b09e601140a7824b044d007e5df80070035003e00185ab01ce25f414580190026005c0088b9500122c8c4bf800517f205ac4c587a71846002c54481a319fa03340998ad51a2200041d28a4301de01145d5824b157e069c013800e800f005c096800305163444002898b19fa2eac01e8abf093a0a7c3338007025e0564075401b8006) (q (ReplayFast.packedGroup 3 0x2eac55f865f000a2fe40b587a71846002c54481a319fa03340998d7902b6232c03b83a5160a042c01c801b0cce00d424780290d2e0722006c00d034e006c3b98234801b004c00185ab051625f4073801700122c8c4c5815d172a2eac55f897f010205a43a5800102e2154c1dc896907fe122c243849d104200145fc816b0f4e308c0058a89034633f4066813302b60a6c0a082cd001a066c07a8bbd045e199c1f780df0051003600980030b560a2c4be8017000a2fe40b5898b0f4e308c0058a89034633f4066813302b625fc14d800100fe123c155863f037a199c234801d0051001e4be800912fe262c3d3800100ee) (ReplayFast.packedGroup 2 0x413d80188003260c00b897d000a262c3d38c230002047c5d581b28003004c00180170b5625f41458009000a2fe40b5898b0f4e308c0058a89034633f406681331a2235e4003815d001a004c00185ab0516005c4be801900122c8c4c5800702ba2e5400a800112fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00080a0000000400010000000000000100860000000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00080a0000000400010000000000000100860000000a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00080a0000000400010000000000000100860000000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 85, 86, 91, 100, 156, 174, 205, 207, 215, 229, 231, 234] 0x4a00080a0000000400010000000000000100860000000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
