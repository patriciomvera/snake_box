import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c6584b)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x10e18d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc53837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c48851)) (.fork (leaf 0xde1a433863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1762dc59893)) (.fork (leaf 0xee1642b847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c71863)) (.fork (leaf 0xf61d439833) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1a432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e43b869) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21842c855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f478881)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce19431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0xea19431845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x10616f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219431825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f81f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xe21b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439833) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc35863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722d454839)) (.fork (leaf 0x1b21e42c855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xd619431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x10d1a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1161ed)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc31833) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1a432863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e2444788b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2981b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc39857) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1d1)) (.fork (leaf 0xee1bc34867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x10817b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1c619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15226444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6785f)) (.fork (leaf 0x1da1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021c434851) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11018f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b635469853)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c678cb)) (.fork (leaf 0xd619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0x10a16f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6384f)) (.fork (leaf 0xda19431845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xda1ac3284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c17827)) (.fork (leaf 0x15629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18c7112ae)) (leaf 0x1e62ec59893)) (.fork (leaf 0xee15c29847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc39833) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea19422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101bf)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61bc3582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xe619431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b817) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x106a0b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744681d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2bf)) (leaf 0x16e2cc53897)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x128820))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6704e)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1642a845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x107163) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1141f5)) (.fork (leaf 0x10f18d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ce1a433863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c23817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a228448889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x2023f470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xce19431823) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c437831) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xea19431825) (leaf 0x12681c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10d18f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4781f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635469893)) (.fork (leaf 0xee1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722844c889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10c15f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x12622c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4758e5)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61dc39863) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d42a835) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x85)) (.fork (leaf 0x17a2744681d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0xee1d439833) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bd)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d633c6584b)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xd219431845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0xf616c2581b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21e434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f81f) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x10e1c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x10914b) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1101c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xca18c22825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11318f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2b9)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239462865)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1ec3585b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d84b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021fc3b86f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1151dd)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xc217c2d857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439863) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1a432845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e43b875) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1be2844f897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x20046c740eb9d1603ac5bf83211d11080e0c28215041d0806671819119c907fe27482fb0a7d07f647b814483f7298452740a5814a02ca0fcc04b008209aa0fbc64f170107d65c08b13142a2b620f9c31b0ac907c65068a0f016102b65b9879b015a07be3d380b483db1ddc5b841dd976609ba0edc1b503b305d410a81e683af0a540ba827083ab23cc47c80b083a7173c274853483a315dc2bc80b2839f13fc27e80ae81032df41db818116e501fe002808100fe0cea056cb730f3602b43cc41cd8cc6139c32a41cb852e02ca0e4cfb714b63ee2072c1c909be13940728b80839329f450d8b7e838f09ac5d6826e838b17845bd415f87b2057a09fc967027d070e5bc87f3105621da0d6cb791142208c43d41ab912221da0d4c99b132e02d20d3c673081d06961d88b7c8347371c6ee41a19c260a6c70a419f93c626ea0cecc1b0f410536584814c8337292461c8a4c833317fc1d941978fb21f4a061cfe701863fa20cacf2d089e3cba0c9c3d90c9906463a78b72831b3c0c78a40c19eea03047bb4187a012061a0c4c4e70c95054e0a99012830f054c808418193e2131c5be416d8ca62f64324416994962dfa0b2cb750ab2155c10641638eaa1e720b0c7570f39057e331864c82bb2df42fc83b282b7199c119864e82b3199c32741579f6e15ec7dc41559ffa19d47ff4153a01a0314807414992c605220a8cb730ebe1e720a7cb3116b905365888b8c82971fe4542414992c202c20a3c21116e905164f189b281d303a45bf414392ce20a439441418ad62fb42b6413f92ca02c209ec3b516f904ee4118b80827319345c0413786860cf4057412d869e04b209ac44d089202ca099c77516e104be4c6812e82630fd41fb80ae825f263c05a412d868e02ba095c949129a02c2094c3f307e202ba093c92b16f904961f383e5015d048e1dd83c101650486817903e81cf039c73b411f81ce39d208ec0e71ce5046e0738e708233039c73740cb8196362a08bc0cb1b1104560658d868227032c6c241118196360a06bc0d71af9043e06b8d7a821b035c6bc410b81ae35da084c0d71ae9036606c8d5e820f03646ae410581b2356a081c0d91ab1040606c8d5681fb002c6a740e381c633f207dc0e319f503e60718cf881ef038c67b40d581aa337206dc0db199903d606d8cca81bb037465f40d181ba32f2066ccaf019a034465040f3819a3272078c9b1187a26d2077c31b075903b63da87b7171903ae7448e8b01d3238c18e8b7c81cf39ac0008e6c81cb2cf453e40df99aa026466b40d99aa602ec6aa40d79ae235cc069cb7503261f945bf40cf9ac22f1c6b140cb9afe02fc6c040c99a7e34f46898bbf1a29002e0058d391a51002e07280e701c633fc0708cf101be338406d8cd301b2032c06780d301ae0324005903d2076318a005c00b18e103260648c7e81af035c64440d381a6325a067c0cf194d032e0658cb681b3036466240e79a023442072c0e301c203546928d271a2634546808d0d19fa33bc66e8cd51762335a066c0cd191602dc64640cd819a323a071ccf3017a33d2070c0d501be337a06ac0e101c6035406880cd196232cc6558c9f1942326c64780a71919038e06e8cc081c3036c66740df81be037406c8cc281bf036c66840dd9972000c65d40db998e02e466440d98196035465a40cb819e032c65240cf81a6033c64a40d381ae034c64340d781ae036481d903918c103660058c6e81af032463e40d58196034465140cb819e032c64940cf81a6033c64240d381a6035481c903718bd03560058c6c81a7032463d40d18196033464840cb819e032c64140cf819e034481b903518b903460058c6a819f032463c40cd8196320406680cf206640c462c40cf8016319a066c0c918e9032e06580cd206a40cc62d40cd801631a2065cc7701932db4639400b96d23192004c009182e002a063c009182a002a062c0091826002a061c0091822002a060c0091806002a003c00917c2002a002c005173a001a05fc0051736001a05ec0051732001a001c005172e001a000c001172a000a05dc0011726000a05cc0011722000a05bc001171e000a05acb6f16d62e22059cb6d16d22e1a058cb6b16de2e12057cb6916da2e0a056c751000d02ae38d800681531c6400340a78dd6000a051c0070dd20012050c0070dce001204fc0070dca001204ec0070dc6001204dc0070dc2001204bc0030dba0002048c0030db60002045c0030db20002043c0030dae0002042c0030daa0002041c0030da60002040c6a9001101fe353800880fb1a94004407b8d42002203cc615001101de309800880eb1364004407386720012037c337000901b619a800480d70cc40024069865e0012033c32d00090196195800480c70c9c0024061835a001202fc1ab000901760d4800480b3069c0024057834a0012029c1a3000901460d08004809b067c002404b818a0012023c0c10009010605f8004807702f400240378176001201ac0b9000900ce05b8004806302cc002402f80fe0002016c07b000100ae0378004805301b4002402780d20012012c0670009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4046d942019b3e36ca085c0f505ba3c7a07ac0f505b63c2a07ac0eb05b23bf2075c007048a3b9a003c00704223b42003c0eb01ea042c0038e8081d703ac75d40f5840203d416b8e468403055416a8e3082ab04841698e1a8243045c11e8e04822f045c1098dee822f04441038dde822304241028dc8821304040888db4820304240808da0819b033408b40df819a34bc06f82011a8904260668109024234c2061c0c302a90b7e16f815485c7030c171432d85be0b8a195cfb31f890ca67da8fc2864f3ecc7e143259f223e8a191cf911f410c7e7a9811e863b3cac79f43139e523cfa186cf031e2d0c2e76d8ef0860b3b7477842f59dba3bca179c1151d89039e71d80e685df38f407342ed9c223892175ce111c4d0ba66f28df88017002c6ea42e78016374a08bcd2f0211033608b80cd1a0d045e6818d1a81c7405c071410fa02a038a083d017203503ce80a901a81b7036c6de40dd81b636ea005c0db001636fa06dc0f3020e045c08780dd01b635b2079c0f31b4d0b960798da481c740640714153a016054a0aacffb02a90b8e7fc815484b33fdc12c42e19fea0962061cfd101850b7e7e780c283f73f340fd42099f9607ea0eecfc903b9047e7b2811e823b3d8c08e40c19ec203041048f6e818303047be42dd9e0e0b6e77c82d99dc60916766821181d63ada08ace870229044e7428112821b3a0c086420b9cfe042a075c0070416084473e80eb1d1908461088e9a8417082c75440e79c9a039a081ce4b020503de72480f68233391407a400785ae04640038e43048a394a003c0071cc10b5e71682d59c2e0b4e700823d9bd6084e6ed82079b8a08166d8811182023672084cd4301bd04061008205022204246b28d41020108161028d90840334b4090cd031a2d034664d80d081f7326406840e38242038c07d902481c7038c81641218242080407d90228403038c81540c381863f941038fda8187030c7f741fb83f63f8c1038fd883f7030c7f641dd83ba3f841038fd683bb030c7f5411f823e08247b9411f81823e0208ec11d04123dc208ec0c11efd046e08d82091ed9046e0608f7a822b045408d80eb1d29046e1088ea2822b082c7584113822604540758e92822b0844750411384163aba086c10d022603ac748411384223a7a086c20b1d59042e085810d01d63a3a086c2111d39042e1058eaa81cf039c08582451cb5042e0038e688207047c08182451cb1040e0038e6681ef047407b82451cad03de0038e6481eb046c07a82451ca903d60038e6281e703cc08a80dd1ad20432079c2051b29037e06f81130216040c6b340df840a364a068c0f70402037c07a80d101e6084a0c0c18116e5075e5bf88d503f5065e5bf86890479057e14a817503ba075a0a7c15f170102ee05d8196801300240a740b981721ca20b1c16316e505860b08b72828702e40a142d183c62f0c0f242cf97021944600864c859b19445c042cb8c922e02164c65317010b1e2b28b7e857b000445c42bb949e2dfa062c0c516510ade00288ee855b29145bf42a7949a2dfa152c92516f9031e06386ca85471dc45b842a190f62de214fc87716f10a7600082ee853724bc5be41678176059a07fc0ff16e10a661bf8b7a841b08345ba429186fa2dea0d7c0bf035d01c60018070851f02ec3e9428d870e2dea145c38516f50a261c08b7a850f0edc5be4285875a2df2141cae117010a060048b5c84ff2b645c0427d95be2e0213dcadb170109e63258b8084ef1e745b9427581721ca2139c7a116e509c63cc8b7284cb1e7c5b9426390fe2de2130c79b16e5041643c8b7881f321d45bc40dd820a03e46a38d49019234a46978d191a02037207cc0f904c2098c07c8d0101ba346c68180f70402037c07a80d1042603cc64c8ba31935098e07c8d151a32340406e42619a26346468080dc83533cb40d48f2e83872de444881c284bf270c078425d86aa0d6c057425b89d602ba109c213195905560aa900284b3055480040f981f234d206fc0df19b108061008ce684af2a6c542425596f6010c015838084a709b45e4827084a33f745528fde849f05e4030826e849b3b7c1e18ee08497384c42f8e148493277c5b9424796f60dfc0348380848b39441128e4e848738847098e1517bd09061c18b7a847b0c6c2b7423b96f60e1c5d08382846b0c0c207422f8e162dca116c3d5092a105a107c20f16e908ae18186730a69089e2fc81b50b8508965bc88a716e508863a6879882db05b45c0421f87662df207ec7fd0ffe02c2070c4e70b9a14d206cc5ff03e5035e05b86f481ab254c4a780b0819f112c2238b8a819726cc62189ae8017033c10f80cb01ae036c6b780d90016340406a8d0901fa032468e400b81fa03240708d211a6e002c6a8421f840a3662067cdab1b52087c0678d9a843f036c6b5810f022e041e1028d9681b7041c10f80f91a6e036c0708d22843f353407c8d331a5103e606d8d1f1a0203760668d0481b7033406a8d0a819b03e410f822101b6037410980cc8443037c66d421f840233a2109c21316e632a43858caa84272df45ba8cab00b632a2003ce5d000e397a108ce97000a3a62105cea512023a9a104cb731ece06047b442079fa607147ea40fba03e031c81040e3a04e002481440e181aa343c071820101c233b206ac0fb040e037c06a4207840233aa102cd8d16f2) (ReplayFast.packedGroup 6 0xe321b8c1b106e10bde27b82f686330d1c27983188007166c00143b393d20eca1bec37d16f1081e0aa820682871d2c0a14499938626d224bc8ff11fa02c213ecb1704f9124e0e7829c89233d3c08e431786a20c5a246ca151701122e27684ef015d07760ee832289133ad475e448783922dfa02dc05b16e900c6018803304d9121647f88fd08ed0d865018aa306c1120e79b848187fe3d2c060447f912211c223ec34116f511ee020804b04d900de01b804704d911e65b88133183207b2206c331138610341818b7a88ef208440f80b088eb23d44f189ae88e72de41618471820a30c414f446f91ea26ba0f8c1f1057b22fc15e42db9dbe2fe4770411b85b6046a236cb7911fa23fc23580b1103e0a7a235c8fd01f90b365c0827917fe0b32234cb4d16f1119e5b989e304e111963fe8a1914f911864f189c3137507a60f48ba503cd01b603680b288bf09a401d826e88b737f41258e071c390e4610483fd0721080e1018b74807f00fc10c81ea83970a540e5445996e2011415f80fe88af199c32a445592b6257c058445391fa256c4d8445192be1d2c13a42f787ca0bdc19e83168487388c1218dfd1c0d07361ec868f0399112e5be821f17d20692223c951088b270c4d844038662100a014cb7b04822f8c1444027804e00a407f42358662270c11a8b7a800715ec2cc8b7f016629840014255848e0954059444187fa3e7221bc2fd016510d65f184128863162452d8b7e885f208c58b8ae4885b10fc5f4843c8857228442444258baa1092213c823162a2b92212c04503c1062e0c582c68007000c05a442382de108615f826885332dec2538298883f104c20b808d05ee02ba20ec1f90126104a20dcec91dd63ad416941ef962a09fa0f1c7a503dd014e0f0805303c509965b98261183e0992205c26900ae09b2204cb7b05fa0a3218cc3d706320d7216fc073016508be47a82de83132e04331818880b7016c1178b7c880f011c01b8266880b0324694440396f60a445f9828a863f0c7c20643db812a0fd4339831f97f6103a172c3d90cce103a16fc9e3135d09465ba8185042a083207dc0fb05bd07761ed831e823709441ed811a82fb03ec0ee40c187b603020aac17d05c904661838118821b0c1c08640d182fa03440aa8e3482270c1c08942f3860e0bca080c0d102fa040206dc17d01b503d6068830702fa03d478e400782fa0c1c0688006822f05f40688116824305f4068812082170344183817d021503ae068817d060e03ac77d420581a205f4102440181a205f40aa8e2e821305f40688108819305f406880c885d3002c174432d81f60cb2061c0fb01850b8e07d82e283f703ec0fd420981f60822192c25106490c8e1288322823b0f6c08e411f87b63d5408f43ff84a23e321fec2511f1d00960f0802503cd0fee5458a8f17190c865bf80b506ca23540b440e9864203a21fcc045057e077a1fbce13056a38521fac0950ce610321f9cb8110462c5c13f43f19a7e1eb469e40df9e0a065406f43ef96f2208c5bc81ad1142309c43a411181a205f46d7811087db0ef41df8b8a87d3276c4dd43df82460c44143438d82f60e321d6c67307590e3602285df03d50b9e52d858b16fd03760c089e30509002e0be82e7001608746d6400b81ba002a128cf8306ea3e120becd6102fa358a07dc25116fe0e345ba40d196f603ec02480d087b73d641db8f5687a700e42e783d182f6078206cc0d916fd06665be831b03310f3e0c089df08850f3618d84b708850f2e59e8a0b15c9029e0538270815709dc055827087931ea43d58b8c815b2dcc05a870701590f1e5b987a50e8209da1e2c5f10b8502e63a380b880132c4400443c391c2294218bc31705390ede2548b7a876b1ec43d78b8c87672c3c00443b19f7e3f040ab8fa51f550ebe45d82bc875b02541cd43a99f563eea114cdc10452370a0a0cb7f030a15e40a040df9e1a03367908f368193033406480de874b3ba41d1cebd1da508766e0821d1b850e86796845b1e5d0e7e7cc8faa873b37a46f8439b82f609a2004caa700110e663008b74860f39e41838e7a872f0bec057439591a6262a1c9cf251e750e467ce8faf1f7d0e3e23280b2871b3f743008fde871737c4703438796e61e943a18276870b173c11343838e9209d21c0ca9d15162a1a14ccb7b0baa011414c437f8fc221421bec0f9184e0a821bdc5d502f60dec0dd81e086f717540bd82f9037207821bcc2c3054106e60dc80ae8337066c5bf43778fee1fcc0584375944e2e041b9c4fb14362dfa1b8c16f0316059a05dc7f301750dae5b887390f4a04ca1b3c7f911010d9652b8a5901690d8e10c804305a10d863fc8a911511096e274825a86bf05ec2ef830304563014299435d85ee0a721adc667011a103a0adc15b17010d665bd803d06750d5610a821902690d4e0db80f886a313e427b80ae83bf177c0bd81df17a207821a6c1e90697085410c80b2868b0254207433b96f60c0c2ef829886730b0c0d64337808608640f243359422284c058433391b20af2198c4a916f50cbe0ca8f3a85bb3e547d4411b9f123d7408d42db9e663d1a16ccf091e450b5e7848f1c85ab3b9477d42d39d723b3a105ceb91da9046608c820a848b3864717423d9c3238d208bc1171c05084e6f68e02842337b4704411182223772080c1011b71081e6cf8db8840b))) (q (ReplayFast.packedGroup 6 0x12f625e89b68ad7235c46182b6819b033408e451f9dd6147a2adc8a10ab5127624e83888117022c2224569913e098a2b3c21900e1098e13182a08acb222c2ad82639856098a25ac4b50161109e59f842685972e041f582ca848b091408c412791aa049a190c03d04810286051809d01420c8218bcb4911ea0c5a2b1c8a110e9158608a8fae8547012415142458426091216aceb516f62df4765824d05a90996383826488372dd46d7821d02410b6e28f82db0835157e7698552887f10fc0d08e1c89e70114279455d9c6e040a2adc80b11160a8224dc6af0936031a2acc0fd0aaf11dc45080f883a3137c0e8851489a705ec269406d805601b22aacdcb0a350c5e5408c4f14f9064e3338192825304a418b80ae8aa73ba428f4551811e048a076c0ed06c9153e11b8239015d00ce019804b085915360228b7a8a972a0c6158a868a8315047dc45239046130a136c26b178609b212cc1a31be5084e0d1821283371f84531819a830f1d04291417d82fa09640c345019d7e3b4a139c19104e5116e774851f1e19110e01e82d0887f37cc6fe845b1c0e1402052c443087e0c3c05245499c6603da08bcd1316e22dcc69483f1022d0a2e1458b7a818f0b0406343a5874a147a145c28d174a0a2a2a3c66502f6177c24585348a8b0dd450185438bbe0fa22a0c5990b3602ca29ecb8109160bb2256cf0f1e42065479b40d781621c2406b42c5858a12b40634539897203e2297c24d1d650b5616982d4824f24dc093451183aa1442296cb7313d61d3413b452b800a078a294cb3d092e111a1d7c8d1075d0d9e41183668a4f026c29344e39042138a14fcb7916921fe414f40ad984a02b2293c0ad013d0e967658b7d16f63ad412683a489c71d2c25a4333917e0cca140c9ed05010e1e4a38386815b027405084e2813f0f1c056409b8136027c27140b98e6602e2292c2c311221412291c0a1013e078c1398c1b078d0ac670982b11c29148624b84eb93be26ea271cb7f06ca0aec0cd88d50fc202d2230cb3d053723d4230412796fa049c60d829a85c30b840c344c1893231044e1894713be26da24cc94713be126224fc2c3053d04462718d0102210b5624f82d481a3340427180d0861b127c186418d893e0632080cd01020103d624f8d0109c6130407a41179a02138c08b41219a02138c090410b893e138c68084c10215081668082048803340427184008213340408440c99a0203220d1c4e303450ba627182e88017138c0058de51bf5054e2758152830f13ac0c3451f893e3bfa28ec4e31bc5146e2718de08a33127c78045178572085c0f3438791ea0e1a28ac17b0cca14fa289cb731142078c0cec19d04ed14465be89eb0e120a92287cb7f163e280c47082ba8a1b270c5a489b087d305ec3328534870f270c5a483e881d72dcc4f583870159001e271849f1a02001c16a84ed01d5141e0d08dfc8a0b05d40f4850380ba09ba280ce1f1bd2084a27eca910ff229fa27dc9e309ef23d44d9423d847a03da27ac1c514fd0a465f7829089e7177c0f044ef96f6177c14844ed9d920b6c76544eb89d62dfc8028b21200d13ae8028697200d090e7068242856b2e0459f8a1505050ac615a82b1016513960db8b7489c7375c6ec84b996f2209221ec43d05d90b2e5c084b90595138602183c100510e4679d839089b711047d741bb91e223dc058414f9702139c5c0868f029d038618180e0837306ec0dc44d9848a046226bc3030cc614f226ac3030519046e16b811a883304d41ec841889a7199413743db894e0f6a268c34b03cb05dc0f244059a021012267c0d5136113361ff8ed6872312441c8415b8d1e0f643338139181a056a25ccc0903ed11e627382ec887b20945bc441d82460aac1f642a787b2199c049841d089a2f8c208418b96fe0d4418d818a851f1ff4147416982d230ec15343db86060f6a0f6c1ed026611e402482c303c110ee07b8e1d1c65103e21c8bfb0875011e02380b281bf037c240417182e214d203ac075082d01062078041082d03de26080f68233130408c41038982040a177c4c105dd039e26080e6800f130400340eb898203aa067c3d5087210f425c80ce89972b9c1e44145866223d459e8144891f2a8c54342c784b617342e1402f96fe0c6c0cb8051058d00b6016802f087100d62218035087110c624a83d5091d0e76710824304960e72173c43105ce02ca063c661018d000e7db8fb914c6000a264c29504dd131e137826b05860264151405980b214f20aecb7d02460572262cb43084d130e5bc8b3f01f1130672082c31c7d036e06d8daf1b6d127e77b83dd1de9000e7db80031f710e6624f839916fa2a8c5bf44bf8e9a02aa25ecc41136912ee10d8217171512d6399827489632a1c6148a7c888b035422244af96360a02156cb210d120ab2255c8a104ed0d9e59f88a106cd105659f80fd114222021fec09301650dce4ae89df135d0c9670982b11c290c8e20a8bb3082d0bb65c08665059903665bf868906e60362175c2ed05d6384c70a8e0b17be37f2183c4690209047e08f8306821b047c19140f781ee043206dc0db1ba10c1e1fe8324822b0ff47cf40c181823ccc7a6411382260c1c08a8ec68953044c76143ff82263b02060c0c107fd04767a8811c893f18145ba4317802a0c5a0f8c09103e111b6620846c868b19cc1a2438d857e) (q (ReplayFast.packedGroup 6 0x2dc402282bf034602cc01b808f04da11641f782af0556128c16880771715011e5b980310b5616b45bd85d50532188c32083310812091c144850716e600c435c8b7b0baa140c5be85ad0c7e188c234843516ea2de441180468a0f2dc401382bf011e068c05944098a062df45b980310b5a1ae45bd863f0c4611a40228b71086a10dc20483ee8a072dcc01885f916e9102614c86230c8211a4282833880632de435c82990c7e188c317864108d200c45bc8409105a20ac24b440988d229ec2b1403190462dec2ea850306e62dec2ea834116ea06d420483ef06720d8c28280b3006211ec216450396fa278c06589b316ea06d4023836307dd011e5bc8437008e228221bc331026a0e7420b8093086d10265bd83bb061e10244f18080881326cc198840889d7112418783ce85330a641818b7a845f08bc267c7fd0ffe04fa23ec363016510d64a8825e82e3173c0b842998b7a2dcc234829916e2156a023c37d06f20762013cb71057e102c1368459004e011a210c2b904dd074e0bd81d287a7314c53f43c9892e133a1cec43508210d9e025843500750d966f88e0d073900ee025803b0821035e0ea80d6806b12dc18d803484772dcc1e484aa81db2dcc1b280ed0e0e0982114c0890475088e6e08dc316ea08a411141ef9702208c0f741e1858605ec0f0427f904609fa19acb81167a25740fa423d857e0f4a0f2c13506aa07920d1c1750a0607aa068c40502aa36dc2aa820103460d9c6f4812101a2141c11e42c589720df2159c2b303f509e60dc85d50b850136026834116f501360268b72838f2e0457981c6809b01345c08b4907dd08ee0bd8420838f0cd413d404d809a2dc44488b490ff211c2026c3d90476202c11d8b49009a071c3fc8472838f2dec16286650b9a12e427381c70d66208c13c4253928e13aa02cc0590a6908ee5b98b4906fa22820e3cb7b04760aa40e3825302f215421d4c055015d0c1e1dd830681e725440794377831a0c4a162c6ad05890aa61dd83c105510dc6450882106f90aa615782a8860f0c3c143404d8ff22dcc183804d1702208c2b1436191222202183c04d167e2e0213ecb81104609f2111c2230165069602781a485db02cc091804f07710ace5bf8fa702ae0ea2026c04d16e50abe15982af0165037611b8370805f2dfc344802e80d32d2406e404d8b0201345b883d90cca139c448806908d21ae4450830706fa1fdc3f9847711fa1112034c279114201a2138c74d025e235c58f898a83e32d2424b89ba80d312e4131406380c601a410f404d89ce013206ec8f506c1013602686b90b022d2413840618d0a2e2a026c4e70b0201340f885bd05d9013606e8b49129e254c1bb804d0196158c40f8496809b17e44d189e30ad6158c239880b08ee02dc5bd8583009a0182138c56b05d903b65298a5501d9037627380dc84bb016c13840dd88fa1fe406e41f1846e08e412e40dd969203740658563103e208424b40dd969222842c08539114214c44f181810bf2037407481a5060e158c239856b1112207c4108b7b0782125c2c2804d03e2161a29cc53905d9161e05b84768b0b2dec1e080608a631fe4298456b897222841be45318a6212e45a485628a63160417688a100aa013c234830708e622245bd8061009b199429882f905fe071c22f856b016602bc02681bd02cd01865bd866517ca0bfc03080b302f6117a113c5d5044d0b162e882c484432284110406182f2071c030853a80272dfc34480128b07013c1e0844a8b032dcc5a183ee8aff3874081442b963e10aa050cb7f14060282072c94f12a62d2407e80e4814f2dcc45080a68afb03f418b457b96e6228404f42b59702208c58a82b48af33bb418640ab81562dca08bcd1316e22dcc694811707e2092e26c824b0231157e5c084df0d1204e2212c2bf08490c865bd834306410f465be8ecb049a157a083c2bf07a1038e08380e2815727ac05545778e8e09c224ec0450939047679b811c8a3312b408e4133910e04ca207c4a91dad0e4679c811c821f064420740f395e60e42029c0530165026e5b98b7f162a0284450809b013d02b6079810e81432dfc05680a082b30f640ac44c596e6277c05540a796e61d344f580a701ad10fe605827886672834199441d9dda1472147ca0f103e1f543ef828e8723281426243679bd237c4108843e85e73c9c79d41199bd2048426c850702310aa620e82a907d9062e79383908027004c007818a830f061c5b942ef91220d9a045c0830115044e177811281cf039c089415385de0bca083c153020d03ce0a980f2861b146418645758a323c4a28ec5191e21036e06d851c820738e4081451b9b9a146a2b9c69716fe2c822abc55716f114e63fc8538824f049c5be45638ac62de20c9c19317010f1e1e38b7888c32544230433392920cca270c4e116f5056e0ad8b808ae3277c5b944ab89562dca0f8c08703e1156e2ad8b788937178c24d426384c62de205dc81f14121f8c05d442b8fc610aa2b5c239011209a22b2c2bf073510ae3a6842a880306cc0d880ae8233100408c45418a823eda288cb4911ea29f207bc12f06ca15ac05a40d181a203da1e3c80b0ac90aee4ef84bc82d32df4470851081572dcc3a68b7f163e0f1c13b80ab06ca05a415d87e111ae078a237c9db08dd0e6e332839a8adf122c1f4456d83460842290c9c30a41) (ReplayFast.packedGroup 6 0xd2a29bc7f907f22dd21f6c67d0d0e0fb228fc56d08760e0c28ec1a1071d135e5b98d2907e20812254c093082107de1ec86890a9e07da124c24904b9064e5c086890325119e02d846688f30804109425f81aa097a1e8c9db12be262a1c7cdfd04250ba629d8be50a6d0b7e5bc882301f109f626b805905bd09be1e88258820b0ba4137410181f2041413e84b905860e3a064c0c90201109e777851c88473bbc2ba430d9dde0c32202ceed0ae90bd625482f487ff12a476c43df87fe0bd21ebc3ff1db1040e70f81028707387c2a440db81b637d2108c0db1bed002e06d800a8223044410842f9822237ca103c405040d0556202815483e70f7c5be41bd89ba0e0a0b3c1bd02cd07360f98b7e829f07340a7419b83362dfa140ca15084d071e23c8b80812302440e341ef83de2e020cec19d16e502e64ac80b88023004417c401796720a02007c00f002d05a6042816887ab277c22a89ba833f03540cf426f85d609bc07340c98192055218ac5df08f907be59f8a1503dd092e1eb831484532de445083c68243048412540bd817a15020bfc0950cce08dc2114015802a00342a7822882d70f54191416782d605fc27f816680a70bf42ea805283e71a240f943d1843a2dd216dc3d105b6154a0e6c01d039907de33381f7003a13c432a42d38aa6147c27682d28557129c155457b970219942af42f9802a0be22bbc2390a9e0be617c854688c72de43fc8344817320a405c41a7811a069a22ec46308ba12ea297cb7908ee128a23fc3490d72170a1a2c47f16f103be1cc805b124603ba12bc88704ae0d1222bc3d908ad148e1db849509f513e67658b7d05ea0c2c29783fe891f0bfc05943e791ea123a077cb7d096e03ba137c3650ab907de0fb8c0d0271020e04380830a45015e0ba805704dd0d9e09a836701650d6e3ff8444868b221c44b8b8c835306a41a2430587ce0d6a06ec4f901b90bd617a830509da3b5a100c405040115ae3a689eb0f45156e5a484fa869b12e423482a0847f384c1fb823f069909566db855481632dcc2bb80b081b329fc12a80d889ef2df4010802309ed15465b881e30ee5098e5bc88a104c5004e5bf85ff0025153628389b512be125a29ccb43088d14d646a857a89fb0f64333839c89ef12dc1434485969213da142c05b12020c6c25b85ff12260a121b0c4fd090a0d82068cdaf16ea366c068453195ce2b92259c4b3171514ae55188f50a95052e548814a88af1a2422b452580e60bb218ac31506b90dce4a980b880bb2d0c1b9405780ae01740f3446f969211ba27ac3750b4213d2188cb7d024617fc0d283de843f048c188821e8a4703f42814521838a2a441b1425787f6095a288cb730f56275c13b45079366311c4d8428196322294550828084f709ec5c040d1843a0342264c1790991140e5518510850f2df419f828686c31fe41b044f382f613ca1e2cb4911ea0f12271c099073911ee09a839c878b08bc23d43838b9a0f1215dc9630705051e5bd84a7008a0cea02fc95d0575014602f8051028d08b6181822c86ff218c1bf44d58a5602ca0f6c1ed16f50f263fe83c885132d2447a828883572de43fc81aa82e7175410a82d0802f05cc00b854f0cca117a107cb7313d608820a3cb75041e2eac0a344cb8ff22d2412a44b196e61d344ef88a104ed128e5bc8b490ac509ee505827a8293052421741c79702255c0e3427b95ea09ea249c5e90bee2e2a23ec21502ee07aa1efc3df016511ee50a8471954629f222cc3d503f910fe24081951e6d0cce4798332831f2e0421f81f681a7034c0c7884880d701ac0398532886b016c128404980922dea1accb7b069e0d621d6c2bf0759041e3fc84e50b9e153408344158d662e2a030c67b00c1029634780a483eb2e040a481f484d719cc13542af91160aba15ec46b0579104e4a385208813208c20a40d781fa035a1f9c88b0a4904ce0998b7082d3020c0b4422f967e08ba0f0c89103c10c1e1838b7c86e30dc45bc422184422dca113c341044d0a0e2c18b7c82b305645c0427b97020a0c624827a87a711c45bc43a1929a138a1a2c3451e590e3e23d836781260e72111c023003e088a053c0a701610af63ff80fd0ffa035415e432385fa112419141338f5204ca115c17b0bbe08aa13fc27f170106a605f81a8852b2bb42654287824604f65be813d17560a1a0e9c67305f6074a134c4e7070908c6046823104d106be14a8215035d09863ac8260868b3cbc1d0838e855f2244292847c85570c0c1a242a98a462de2135c09304d505a65be8aa302d10a665518a03096100ae50a802a8513278c065427d820a30b407c425587a62a020fec093089a104a0e1cb811686257413e8c5107e5068e1ee8951064503c624980ae81372dec2e684d4808f048c1548037812609b2018c95f08dd00ae59e8027954623d4258401d803a30342e783e906062dea00ecb7b0baa0a64311864116e600c42d58037003a010c013803700322dec021801b16e600c42d585ad0d721754234802b0662095416883ee80572dec02185d509c200a45be802b03fa03c416881c3027d009e5b88029094e0254013403788d21ae435986ad0c82188c14c8b7b0baa2dcc01885ad0b56011c01b81a307322de45b989e301e22b4c5ba85f10135068e5be85f916e901de049836704d900de5bd8b71008a00dc2538246806f)))) (q (q (ReplayFast.packedGroup 6 0x2dea0c5c7e3078502f618180bc830f1e9c132410d9142061a070cb810cca0f642af400380060b8c5bd40c391420aa2052cb7d043e02ca04cc36d060901265bc83ef0672208c450804186a607a2001cb7b00062e0459e8b7316fe08ac1ba801996f22e0458a827f099e122a001c1dd1e322dc45ba8b7316f61994052817b16fa177c0708003095a062c1f584b7049a3b2c68981551bd2036c04c8d9b040e38a4082830b06ca157475a84cd0af2069c19f8df1008208741f88f93138636bc100851f074a3af4202832f021a030c6fe80190396134c2638473009206dc12040c39bd2081c6f8821d0402147c1d284ad05623ad45be82691f8e09347658f930426136416a8f0f0a323c840618f9901ea34a20eecb7116e602940208b790742270c12988ff11fa11ac2ab418b96f222840d688230672120422f82ae81c32de445085df097215dc1318353007a0782001cb7b16f22dd45b98b7103f22dc45bf8b73014a2df45ba8b7b0082062c0708fc70132069c1268ecb02aa37a406d8d9b040e38a4082830b06ca157475a84cd0af2126478c8f431be208747d28f93045606541898daf03ba080428f83a51d7a0cbc24884db01860cac7cc857d08fe038c16a855504123efc2a0800307ee09120c5cb79114214e416f80b908d503865bd817b0cca038204cc0a516e22de419b40419f262dd45be8b7b07b22dc405281e500823d0c782824d1d9605546f480db1c52366c1038105061606340ca83650aba3e9404c8eb5099a107418e81dd1be20c0c332841102f603847e3821d034e15046d78327040215f428f80e3074a062a0f2cb79066d02665bd8b73014a2df45bf8b7116ea177c332817b060614cc5bc822b0c8619141bf83390916228458a8823034e134c1cd824f046206dc21b809903d901062ef8665067e1254020822d06be06cc01e81e486ff2de419b41f98aee00f42ef8577089a06cc0f040a596922de200cc2330032007c0fc80a485270a4c21041ed86fe117c5b88057004a13540f6448b9046158a0fac7ff03e9113625c826288230f64049844d082103d607a819501810cde44887f907a5069e2ef817b00860cdc0ef81b708e501060208303092a069c245441787b20d9a035c06b0602105a243c54f03f105e62478179049e0ba222bc0db0015079e161889103cd0d7e1e0835e817b12540d34003817a000a105ceb504150d7e021850e84632dec11984c902f6117c091830304620c842a342eb9a26135c5b842e38ce60d7a12fc4690d72097a14bc57f0a3a040a135c1c91f75000e7db80030a120a5c13542b39f360aca170c82103a90ace7d3832b1f563f0417180e305660b8208ac11505d5001e75a800687c713c422b431f82ae121a0b8c31f011a05c20d3c3e3034d0cb61968b78895f089412e409f93c6027a138c9df128e09c213bc8a913ce12ba076ca5514a603b43a0827689133f1c104447191ea11c20fdcfbf03f5109e2b485868137122404d43b18912109a061cf9301850cb65bd83f9169222243fc83d2865317fc12842eb865a0ca2061c2eb076208242aa80c301c5062e786818b0aa9095610e82548b1b155407145878aaa02b2228c451092d032610e80c88187030c220c32b0882055c7d245819f320baa1efceb507bd0ca60718fbf04120b82060cf3701810b7616e8fbc822b0454194444188820ca2175c4411f61002e00582ea865b3fc419642e39fe20b8a170cff105c115f67f9832c8ad33fcc17145559fe60b8213ac09904e9095e5018256820304045bc41f5985607d2256c4ad16f90a8e2b48b7882b7056c5c0424b85462de2088c2f90221024619e824a810f021c04842f9840e0be227bc8a109ed032606485548ad7063418e450f8bbe1602268c8a106f90ece45183b284832dec2ef824109a113de38387a70ad5134626880b28987202c2618889053d09166fe82448987130c1fc8b7a89872dc4445880b04c62dca197cf19065d108e0c084b701950cbe197809b1e49101678c81950625026e202809b084512b618784f68163228405842db9d7e3b4c16d4481836e130a227ceb50b1509ee5c0881704f50e76227839c88ff12b4240445d90de26ea08dcf05032a046a216c3d9026a10b20a3cb7b008a129c181814717de13ba209c5f109e20ed21e3cb7f1546143a1dac1b508fd09de1da827687132d24209435781aa0a6a169c2d31e1909ee59f827a84fb161c1e3426986ae1ae41344059892a1172020c6630bbe0c0c24a843b00820cfc02c812304fa010c1c441f58ffa07d2237c553084500c6237803112b615f2020c3030cc601022c5cebd04b5117618186630876010422e425984b215b212dc3ff04b51626551846482e32dec181835902e1161e4508b728b0b2e0434484f1059110ee1818663082d056e119815a847b199c1b341b9815e06e411e41a1834210ea2c1cde90a3d160618183888aeb0b6c5bd43d79d7a0f5a2b4cb430359152675f820a82cf08dc0b380b2837b04b40de43e98b9e0fa225fcb7313be228425f44af966e2a8425741c183822dd229dc5cf004913b60da85d506c511fe2ea847e895b3c6425644278af2026c18642a3910e15a201bc297006d096e20e8427013713b4769402996f6173404d802906620a8a0b8c0af04b605c2120cb7b07760bfc120451b860e02ca103c2070a3636bc100445d88ba) (q (ReplayFast.packedGroup 6 0x8a400388a110460bbc1318003067e2dd416186670bfe1204016874d162e0024069804f0282191403b8505014a048c0f983a7010209720a0cb1716fe17fc5b9874d01a60732016cb75067e00b45bf402f96e62dc411480030146021c5bf8b7b16f2001c0c6833f16ea00b601784b70c7600b4218412f832a15aa077cb791692277c13184a30ebe1ff42a6405796f22d2423140258bbe19940bd8057004a117c0a080b2805f0fac01740a796e61d3445085110742130419989eb033a061c10787a9050a03bc48d8909014e152c14783fb0a2604bc4618a65056d028e5bf80a3010e1a240cb84df02d907c64a38b7313be270c25883a103e20a3c0f141ed87ae162c2378f050746270c27d8eca83cb22841b041e18722025a051c08716fe0f642bd8b7f01462dc45b9808708d22de406188a116f60bdc25c854f06f22dd401e81de83bb270c5bc84b90a9e128c1b980b7079100b62ff84b7067e0c6c1ec868905ee0f3401a802d08920d4420082ed00aa02c20dfcb751b5e06fa04bc561065604fc0718555063e063a042cb7907420e2404280970ffa14ba0dfc21d0231065e1ec8086805f2dfc2ff84b706361a240cb802f0bfe0cfc1e680350a49028e0518b7f010e001c33383d90b09028e5b98b7d000e2de44508b7501462dfc043866708d213c45b98b7b06320f640c981f7069a0b141a781bf058613b42ea803d03b2148c123836681472df45b880d6813b0274051827083ab2de45a1848a835f055412a8b74835b3f0424441a79f7e15a20c7cfbf091105f67cd8faa82c73afc1ff414d9f8e05f209fcfc70af903ee7e380fa824315e41894115861a0c4a086c2f9048503b62a98f0e81c303b45b9409f813e2dca061c33716f102c61948b74813713445bc406b821a2dca003cb7116e608a40038b7880132dcc10787090766228459f88230e9a27ac50580c3035a1ff40b180b1057607541c0400796e22dcc003800316fa228459f88231416030c0d6824b0ffa1ffc44b89e311ea04fc22e8009070226fc5c6814d0a61002e0648daf040a09bc5ba821d0ad9001e5be88f516e6278c5b88d1302aa34a41f880c9042236bc102826f04862dd47e38ec90016021c5bf8b7b16f238a41148b4907b2228408a855d1bd2000c19b840f02260f7c6cd83b1043a048416d809b01ae3c14291866701c23c340a4806b1d92344c0aa8d2916e22dcc1f880c9042236bc102826f048638a42ae8229022a103c5be8b7b16f22d2419b8d9b1bd22dd410e812105b6026c06b8f051e1a0524005811307be0ec407085230006228404383d911ea278c7e3818f0972001c1a6418f810e0f642bd8b7e80d7063c25c8263000f0de41a980070e9a05440354007810e08cc6fe86671e0a2dd410e8d9b1b5e2dc45b983f11a523e9c5bf8b7b1a263c640668195064607f4790811f034e06bc060804305ae08fc00340d796e62de44508b4913c60a6c4a9894f01fa15641e980850e12098406b41bb88aa276c0dd89ae835f0c0c2ef81d08347130c5ba418d92a2282c5798b3f085d04ae09584b482830bfc0e840878282000c5bc8087038505ae0858195018105160b583668283021c5bc827b16fe0b8c5bd41159bd22dd40aa8daf04aa37c417581ae81bf2dd42ff8251095e080a064c0c916e9021e5bc8b81167e2dd45bc84c316e22dcc00180df1702208c05c80c3010e03f206fcb7917022cfc0ca8f0516e22de45b983f11b5e0bac6948d1302aa2dd412a8211098637a41b28df100063c647d38b7f17022dec71481050aba06bc17a818d0626037c5b98b8107dd037e6cd821d02323afc12d81cb03463d0c0ee80df0922158408a811f1f8e0acc2f884dd09da046c0a08144834705ec339822d06aa01220a2c2d5026a2dec23a84fb028a0f740d18be7086d0776105857483af1f8458f8a591546280c1e1418396ea36bc0c1411d832a04720bcc17916f1072e78c81950725069e2b0832b034e15f4104842708d216320d7c21d0b05069e18f8fbe8307087423c411b9e32046a035cb4909461ff40354115863e045205ec18301790456248811f1702158459e8114830f061c5b940cd9e320654066417989862dd2072c0e516f105c616c843e8293065417940e587421562070c195063902f60ba81ae81632dcc4508149052a14b2055c0b116e501ae3ff83d480b32dfc5018aa30155013e5ba8219009e0832001cb7116ea2dec0b88b810bbe00445b98b79000612e411c8577080200f40f082628007072c5b88b7500062dec0b88b8116e601ac0728b7901c20f640f686b5034e05e45bf8aa30d7202f402c419b903e0b820bccb7f154622845c0817b0cca0b3c17481790ae611cc1bc87ff08ee285c46d81d703360ab40f1883d033903960f68b7116ea000c5bd817103962dcc5c08b7901c22dfc55183d900d619940e382cd05961a1402c80bd91ea039414d4059893600442ef80bd03ba01640f241ed96922de2035cb790022177c0bd86650512156c1db83d906060a9c182806b069615bc0f2c401088505e60bd866508be05e42a141dd8bbe02f4181856e83972dc45bc8b49066d05c60b882e316f505c60018b7116e6118459e867302e22dcc5bd8b75045a05ec1aa804882e32dc40b88b7308c2000a0b8cb7316fe000c0ee8b7b060619cc0e58b73000613a40a2817083bb0f145bc41cb8456) (ReplayFast.packedGroup 6 0x1401980bf16e2015c00380d30006280c0ba801f00462dd41a58b73002e00c44508b4916f6270c22280d5057a0ebc211836b01d215440f1813d016a0ef41df80a900c209cc067405f9e0a116c0668f21023e021c06082d505ad012620081b7011a11cc205403596f200145b98b75002e0f642bd4033817e2dc402b800701a6000c5018175003e008c5ba834b16e6005c01888a11546140c4f1809f09ca028405880df06361a241d5810e80632dcc4508b711692001c069800314062dec5be8aa311ea140c4f1809f09ca14d405081e9054a0de402d84b902ca064a010cb7311422dc400380d30006280c551820f00b200842ff84e50869005e011801f16f605d41a58016804329f40cd80f8802f2cfc024400984b206841c78382800b00cc002801716f100165b88b73006600247d28b7b006a277c0358667000a2de4258803104421eb45ba805b015a17fc0528021082d00160358b7b092a00d4002866700123e9425b845900bd01ae0198b7316e2034c0038003013a07c45bc405f86222dd2002c03316e22dd45b989eb000e034c00181d70e9a2dec1f58b791142083c27b806b0956144c12e89090f5a001407b80ad047900d65be803316ea00d403883d901a6199c003800314062dec5bc84950a56017c281407180622de202fc14509ca148201acb7d014e0392019c03300ae2dc2019c03301a6000c0038a0316e62e0459e801880672dc45b980d300123e945bd8689006a017c18d8b750bfe01c41418b7911422d2433383d905ee10b409a8191079e09740cc80a50776024c019836703ba09b2038c035025e017e5b88b73000e034c0018a0316f62df45ba8b7901ae156c28183d90bbe0cc427283630cce02f201ac0091f4a1a245b98b7b07d6017c18d84b7006a048c21c819116ea2de42ff82871142119c1dc405f87d6001c069800314062dec5b88b7d16ea2a8c47a8b790a960c5c272852101ae199c24a8144801300245b980d316e2001c0018a03022a2de2004c00900be2de400bcb8116e61d340698003000e2dc4450801703de0ad459f88230a22258c4b08ae703ea095c204405f8012344c5b88b7307e234a40698de91b3604440aa80db01920d94001845716f601c45bc8b491d6a054c02f803116fa3b2c126830b01a2106c1d1810303da003471481be80632d240698003000e2a8c018405f96e622844ef874d00ba017c47e815102c2050c204407180122de40388b7d16e62dc40428b7316e222841f08b7b092a199c3a6814513be12c45ba825d0f5a02b2038c00907c2034c3338b7116e61d34003800303ae27ac5ba80e116f2228410780eb0956016c3d68005000e2a8c5bd849508b205141a58043015a01c447a812681c32dc41c38b78814f03845b88b73000e034c0018a0316ea2de46158b391142029c02c40e196e22dcc3a68007163e034c0018a0316fa05a455189eb06662de459c8b2f114211dc09580e1031503965b88b73000e034c0018b7d02d20ccc072400996e6034c0048b81000e000c5018b3d003100265b88057032a2dec085824d1e32344c0aa80d31bd2036c6948b7116e60fc40648365000e115c6cd812f1d962de45a480f31e0a38a42ae80e701a204340df84f9089e116c1bb81cb1e42033408f800901e6042c5bd83d90cce12541af814480133d0c241856105aa0022079cb791692042c0978ecb16e22dcc6898d9b032a2dec1268f1902aa034c6f480db1a520fc40648365000e000c22b80f3027e3d0c75a8153061638a42ae80d1021a06fc20781ed0242072c017c491023e00ba09fc10b025e199c5bd849516ea12b4181835f07fa1062097c3d901a6199c5b980070006280c5b88aa311ea2de45a4808308ca0d5c00380d30006280c5bd852307ce071419184e106cd04365b88d131b36034c6948b7307e20344086411596920792086c1bf0a01042e5b8805702162d245bc410b81a62dd45be8b73000e000c5018b7b16e20f9c23883d9038a13941b180d70213199c29180bd86460d9a027cf19032a013c1268120806f126c19f84950cce08cc01b830302f60a2c149812307da02f428582ce81f736bc17540ef9b5e06ba069cb7916e209f205cc3030bbe0a4419d405182ee014429f40ad8782010c2b34097823e021a027cec9022a3ad41d14009832a120c08d804f02fa3e4c1358008810f025c04340a38a920b4a043cf930b02110409f80e30aaa063c0d681571f4a0e7a040cb7b16e2240419f8446809f0654241839f1e323c1408d844f05ae0b740e5839109b6002619581ad001100be7a18491012e120c79082d501d900b6085816b03c100367a184c11d6a0b5478282d302e204bc0a48491023e025a003cb7516fe2dec04380a3000e00742f8831909e207dc006834f04f100960e081d48013053407d80e2800f00240518b3d1e86344c0aa8b7116e60fc469480c904223e9c5bd8b791c52001c0ea80570452208c117824d0ffa366c0688de9000606fc5ba8ecb043a04240868111052e041428082d506163ad40f680ed029212440168f05025e05c401780a316f22dcc5b8805704522dec5ba8b3d010e2284411835305460b0c5bf8641004900be08f8561065600bc08d80ef096100be0be81ad01f602b40a6831f1f7500b605c852880132dec004808716fe104c5ba4009805e021c1f080a316e62dfc5bd8b7116f2))) (q (ReplayFast.packedGroup 6 0x8dc0158020805f25445bc8823005e0f2a027c233029d01260068018806f2de45ba80368083174c063403780822e0435c803709ce10f45b98107094501064118b73005600dc15f81b509e62dea01bc0090006006c5bc81c280371ae400d403596922de2019c00d003100c616182a0805f2dec58a800718662dd41fc802b16e500b62538b7a80572de45a1809a80030004055402183a606e200ac6650029000e00c8002803f001c0048b1f11c22dec4af88210e9609d41ce83d080372dd400d800508262dea00dcb75003600145be8b7b09ce089a00dcb710012006c1c38b78803700640018b790cce0f845bd8495000a0d240048b7116e6228402c8b7d0bf2006c1da84ff16f600142ea801909da000c5b8800916f22dcc45080590e9a001c5018b4913be13141248a6f14da0f4c23984a3020205440ed881f07aa02cc0ae80b700ca107a00dc05716e100665b8822916e5005e15f804506f500361968b7480170114029400996f2001c0048b81168605e40018a0500322dca004cb71001211a4061800b16ea00140048c0d16f606d400b8b7d0122007c11b854f0036003200fc00500120074606800b03263e940038b7916ea130c00181c90d723d0c0ca8f191e0a005c7658e2902aa37a406d8d9b040e0d942ae815b1bfa0e2c5be846916f6060c1c1844f0726124408284f906ee047c1938daf049a087408b850108b63c842418561034e038c2aa81fb1f7605f416a811a802f00245ba8b790986000c0058016803700f40b94017800e2a8c00281b516f61754276801d07b2199c5b88b790d7230345b988a10ab610dc05f821502ea027c0f380a1069a064a005c00500122de45ba84c3000611a40038b71001601341a280bb16fa1fdc12f400b800a00245bc86b908d2006c00584b909462dca005c00500122de423486b916ea2dec00b8b7d003611cc2fc8341036a175426186ad0d6619940bd85170016134c0f482ff060e0eec187807f043612ca00dc00516e21ff453d835a802f2dc406b400b82f62de423983d308be00145bd8b7105860fcc29d80b2801300145bd84e700122df41a0838516e900260048b7100ad00265bd800509ce19940038b75036a2a8c0048239046e06f45bc81a307b2000c501800a80132dd400284e7038e0022005cb7116e600244f182c90ae6002a006c3d90cce2dec0028b7d068217e4141841708f60eec18782fd011a112c02a80f080172dcc29388a116f100260028b7b044e2df45b9800516f617542768b71167a11841ec833903b60422002c0d300122e0459e8003000a24040038a0316f207bc15a896712ca03f451d8a7e8013002c00b800d16f62df459e8b4b000a0d0c19e854f0012056421484fd011a14f200bcb7b000a00345be833f16e600244ef8b711202141c4d7895f12b62de425880fd0ebe0f4a006c00d16922de2006c0070012034c00181d716e6277c3a68b1f16e209dc002890114060f9c1c08a8f16f216240418513047611544ca839480172dcc0048b71010900260068f191a2605540698de901b62dc45b983f11a5203241b28005000e000c501845716f606541ec8b75043a005c5be8ecb049a0cfc1a1833d0a9e006c7828b791692079407d80d10016366c14b811309f2113c1bb81cb1c5204340df80090af63e9200dc0d316f6001400b8b7d06860cf42a7833f16e22dcc00382771202000c50189c316f22d2428680cb0116253c4b6896912de275407e813308e629fc1fd8b0b14aa031443384d2802f2dd41ec80d30cce2dcc00380031406005c5bc8b490066140c272800701a6000c5018b7b07ce148c29080bc802f2dcc0028901000e034c0018a0316e2270c5bc8b490b12020c0cf400d81a62cf40028b7116e600345be80810cce2dec1a1833d0a9e0cfc48083d9000e000c501833900ee2de40f2882311422dd42408017003604dc0b781e90696007c2528322803f199c10d8219042e0d2c21b83231366128403084ea8037199c046847b06c60da404c400d96e22cf41ec800701a6000c5018b7b005611841f38471038a13945ba83390cce148c29081d9017900160698003000a2e0459e8007140600645b940099e8600ba002c005003e008c5bc8b7116ea015c1a5817516922dec5b988a1001212e41bc80408013001405f8b7916e2015c0698175003e008c5ba834b16e6005c0188b490cce2dec01a89df0e9a00247d282f70092037a004cd1302aa034c6f480db169203bc1b28e290aba088c0018b711b5e015c6cd820100122dcc75a80851e0a162c1f88d290232028c0a484bf003606a408282f50ad602fc0ba801f00462dd41a580170062008476582d505b2047408f810d16f60934192800d005a00dc6fe403596f6001405f8b7916e2015c0698175003e008c5ba834b16e6005c018824d1a2605546f480db169203bc1b28e290aba088c6d78d9b040200241f88d290232058c08282f5064a3c6402780331d96043423781cb006a3e9402f81b708e63ad416a815f01da37f40668f2101ea025a02fc0351f4a344c0aa80d31bd2036c5bc8b4901de0d940028e290aba088c5b88daf00ae366c100800916e60fc4694811902c62dec05f8175003e008c5ba834b002e00c412680331d96043423781cb032a041417a804f1e32228433381e907e60b0415c847306f21ffc410847700be2de43fe84970ffe) (q (ReplayFast.packedGroup 5 0x144ed848516f100465be8b4908a6141c47f8a7b028e11dc24f8b710356077a005c3db0011000600080050012251c5b889c3097a15c2000cb73001600045bc400b800a002c5be828916f1002e5bc8b75009a0fe45bd400380220124001800b002a139c00b8b7a802300045bc400b96f22d2400884b90016309c2b18b72802301241d680028017002c02483ad0005002e25c829e800b2de401b8001804200045a48041000a0124005801516fe0afc0bd866516ea2dec1fc80450022177c200847d007e02cc17f856f004a14cc013806f06422df2000cb7b16ea017c548804f00962df40108001120204dc26580dd16fd00065b9802100962df402b805f0082000402c801300462dfc0c28a910ff22d24018881f092e0362018c7f90945008e5a4837116e5004e020805f00020d2c5a4805316e6208400288a106a60e32000c05700962df4010804100460eec018806116e6228412e800100261d1c02940018046012c5be83bb0082015c018806100aa1fe4027802100ba016c00080bb02522dfa030c0570096112a02fc3f90009016e09b8b49001a001405b88ff015e032c184849d026213d414e400180b6015400080ae80bb2df417883a900c5016614180b280630604018851a80af2dd41cc804b16fa2d242ff8b7f1406052c1fc800480a72a4405d84970995013e0108049000a022411c82bf0735012e025800507f22dd2025c8f500422d2414c800b16fd0106002804116e62d242b1853716f50106010800509720124047856480172dec002800b09722de45a485370ac62dca005c3d9001500ce5bc83450fe61fdc0dd403196fa0f040d2402f82fe00541cb402d8076099a006c005005a00bc00682bf012a2dec253804502f60c0c1c684ef0ce6099c1fa804b00d900be5ba802d000a0afc5bd8045062900b65ba8b79036606c40028b7b00420494155402196f604ec0168b7507f200845b9402d800e0cd40044017802e0fa200ccb7b036a173c0bd85170cce07fc17d81cf16f20d1c1ae842509da019c00489db005600642ca807d095202ca00cc0190662121200cc5cf036a0064146849300f21054163402b894201d4146402980520012012c545091900663568040801b003400c402180562e02005c00b0af500760058188803704e4005cb7316f2002c5bd800516ea0fe43fc81d480172dcc0278b791046002c5b880070012006c215805d168625744ef84b1136a1d5c228400b96ea025400e866716e62de44508823004a2d0c018802d07b207f41728b7b06fa13b4005401d80660074579800300420eb200ec95116f20074017802107c60a045bf402180062de44118b730472) (ReplayFast.packedGroup 4 0x5bc8021000e000c1ec8000800700f45bd400196f600240038001001a173c2738b750606010c28a8003000200141558b71001a139c2e783030a2a001c0218b79001600240bd8b75036a199425c8239046e153c096835d006a019c1a580b303ce0a84112805116fa003c00c40038006000400684e70cca006c005834708660d72001c00306de0c1421d80af00e6059a001c001001a139c2e783030a2a0024001800700860b9c0e8800b0022000400684e70b9e012418185150cca006c03d801d0d661ab41558b71000e010c5bc800902f62dd40da802b0976079c009824f0b1e0ae45c540138166011c03984e3005100465be83c6801f007c0194009800e00140bd8665012600445b88b7b00120c0c01e800f05860f6411a8571006a12f4283895f08d9003e00080490126199400781250059004600080490126001c0bd8665057e05fc01c8267024a004a003c04902f619940088331000e024c00a80490022001c049833102f600040068665046a10341ac83e5090d00565b882bf080e03fa003c0070022000400685cf09ce0c0428a806f0805001e0088331000200342e7817b16ea06d4001834b05a207ac15f8b79000e005405c8b7a802b01a45be401180222dea009c02f00750046000800d16ea00145bc800b0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8000800100000804000040000000000002000a000000420200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000800100000804000040000000000002000a000000420200040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800100000804000040000000000002000a000000420200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 53, 58, 85, 87, 101, 154, 174, 183, 204, 219, 235] 0x8000800100000804000040000000000002000a000000420200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
