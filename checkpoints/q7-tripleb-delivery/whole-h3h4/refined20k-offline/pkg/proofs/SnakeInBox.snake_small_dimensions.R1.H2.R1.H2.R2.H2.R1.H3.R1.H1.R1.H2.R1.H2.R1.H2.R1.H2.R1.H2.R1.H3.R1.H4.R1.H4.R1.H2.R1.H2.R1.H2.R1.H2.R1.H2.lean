import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x79072)) (.fork (leaf 0x16228448889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xc658523e)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e6354698c3)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e434839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe25bd24e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xc21742d81d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644b889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3a473867)) (.fork (leaf 0x1021c428831) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd55a3246)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb5d64234)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xee5d5254)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0xf21642a849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xba1340e80d)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1bc35867) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xcdd94242)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xda1a432845) (leaf 0x1378be))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x2022043e879) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe75c7250)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1c234467851)) (.fork (leaf 0xc217c2b84f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0xfa1d432835) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xdc5b124a)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1d21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11d88a)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023e460881)) (.fork (leaf 0x15e2444788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x10d1cb)) (.fork (leaf 0x1b21842c857) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12620c09803)) (.fork (leaf 0x16626c49883) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b43584d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc9d8c240)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c69893)) (.fork (leaf 0xea1a432863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x17a2ec568ab)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43d875) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe45c1380)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17627c4d893) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee39c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xd8daa248)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1ce1dc37867) (leaf 0x125643484))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb9d6c236)) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1962ac45883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf1ddc256)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be344678cb)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd1d9c244)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ca1d436865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb1d5c2b6)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb215c2a853)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdf5b724c)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21a432829) (leaf 0x12d653278))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4f01e)) (.fork (leaf 0x15e27c4780f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x12e82c)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 101, 111] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b63346588b)) (.fork (leaf 0xb215c2a819) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x640a813024043084)) (.fork (leaf 0x12e25449883) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b435865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc7d8830e)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69893)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x17e2ec4f89b)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3bc738af)) (.fork (leaf 0xf61cc3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1b22644a889) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1e61dc39863) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x124818)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x13a844))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb7d68236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13623445883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12b8a6)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 6 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b61742d853) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7a0d40e815)) (.fork (leaf 0x16e2644b893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc3582f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x122814)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca1d434865) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x2022043c841) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x129822)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c234466851)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ea1d432835) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b324a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a433829) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x85)) (.fork (leaf 0x15e27c4788b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xf7de825a)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3346584d)) (.fork (leaf 0x1b21e42c857) (leaf 0x130830))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2644a893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcbd9031e)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ca1d432863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021fc3783f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xe65c5250)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432855) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x12589a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xe21a433865) (leaf 0x13b846))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10ea1b)) (.fork (leaf 0x19a2344580d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf3de0258)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19e32c6384f)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x106605262))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021c437851) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x123816)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x11a804)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18628c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12a8a4)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021842c851) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e440879)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021e43b869) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe05b9370)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61b43582b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc4581300)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x6604c)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x19e3346584b)) (.fork (leaf 0xb215c2a849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de33c5788f)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148689288))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be33c4784f)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x15a29416825)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61ec3a873) (leaf 0x141852))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4346)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb6d66234)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1922a444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xeedd63aa)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1b617c2e85b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x117195) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce394718a3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xced96242)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1b434865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x2022043c871) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1a233c48851)) (.fork (leaf 0xbe16c2b84f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4d88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c72869)) (.fork (leaf 0xea1942a835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbfd782ee)) (leaf 0x17a2b45282d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x20238460881)) (.fork (leaf 0x19e27c4888f) (leaf 0x14b866))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12d8aa)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba344668cb)) (.fork (leaf 0x1b21642b849) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xcad8e240)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xd219431825) (leaf 0x11762726c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1458da))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622bc1882f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ea1d439865) (leaf 0x142854))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xd9dac248)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ce19c23827) (leaf 0x126645274))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbbd702de)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x12c828)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3446784f)) (.fork (leaf 0xf616c2981b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10a16f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xba14426845) (leaf 0xd259d338)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ca1b432845) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb2d5e2ba)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xeb5cf252)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac32863)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdfdb824c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a432849) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x5702e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfadee25c)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c6588b)) (.fork (leaf 0xc21642b849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16625c49883) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x120810)) (leaf 0x3b85f0b015e2a85308e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e635c69893)) (.fork (leaf 0xd619c31843) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c578a7)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe3dc037e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b22844c889) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31833) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xd7da8248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23646a859)) (.fork (leaf 0x1ce1bc34867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15623c45883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf0dda256)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b617c2d853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x16e27c4c897) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd0d9a244)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1ca1a432845) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb0d5a2b2)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x20220438841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e234466851)) (.fork (leaf 0xfe17c2d81f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf21dc2b837) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12689c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x12c651278))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x87)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xf8dea25a)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a23346288d)) (.fork (leaf 0xc21642a849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x19222424809)) (.fork (leaf 0x1aa25449815) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3584f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121892)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea35462895)) (.fork (leaf 0x1ca19431845) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba354668c5)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2022043f871) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe6dc6250)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c66851)) (.fork (leaf 0xc217c2d84f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xdbdb024a)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be36c4d85b)) (.fork (leaf 0xd219c32849) (leaf 0x128649276))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbdd742e6)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x107607262))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf616c1d81b)) (.fork (leaf 0x10d197) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c434851) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd45a1246)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca19422825) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xb4d62234)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x15224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xed5d3254)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b635469893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023fc4087f)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1021e43a859) (leaf 0x146685508))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12781e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x10e1dd)) (.fork (leaf 0xf61bc3582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11f80e)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x6a054)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e3346588b)) (.fork (leaf 0xc21642b855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1a228448889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xe21b435865) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635469893)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1be33c4f88f)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23bc738af)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe2dbe24e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x19e31c4784f)) (.fork (leaf 0xba16c2a84d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda19416825)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c638a7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd5da4246)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9611421803) (leaf 0xb6565234)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee5d53a8)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a23344684d)) (.fork (leaf 0xf21642a819) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x10e195) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xce595242)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xda1a432825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1a233c668cb)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2022043e841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe75c738c)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1e234467851)) (.fork (leaf 0xc217c2b81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xde19c27847)) (.fork (leaf 0x13e26c4b88f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239c728a9)) (.fork (leaf 0xfa1d42a835) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xe21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbf57723a)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2023c460881)) (.fork (leaf 0x15e27c4888f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12d82a)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21642b849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14620c11803)) (.fork (leaf 0x1a626c49883) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1b43582d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xca58d240)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b2354698c5)) (.fork (leaf 0xd219431845) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec578ab)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3d877) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x128820)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xba1542681d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1622b41882d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ee39c53867)) (.fork (leaf 0xea1cc32835) (leaf 0x13f677282))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd95ab248)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1181d9)) (.fork (leaf 0x1ce1bc33827) (leaf 0x125e44274))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba56d236)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xf25dd256)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x1b617c2d81b) (leaf 0x105603262))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1de3a4738e3)) (.fork (leaf 0x108a0f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd1d9c336)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee35c63857)) (.fork (leaf 0xda19422825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x18622c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xeadce252)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d239c64869)) (.fork (leaf 0xee19c2b837) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b736c)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1d21e434865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5602c)) (.fork (leaf 0x19e27c4780f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12e8ac)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b633c658c3)) (.fork (leaf 0x1b21642b855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13625c49883) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc8589310)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1c61ac32863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1da394568a5)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de39c678af)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe3dc024e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ba1742d84d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x620bc1682b)) (.fork (leaf 0x1722844c889) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39853) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x124898)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23646a899)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb8569236)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf05d9256)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2644b893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x122894)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd219422825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4798d5)) (.fork (leaf 0x20220438861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1298a2)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466891)) (.fork (leaf 0xbe16c2781f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xde1ac2784b)) (.fork (leaf 0x1be27c4b88f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc33837) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xdd5b3364)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21a432829) (leaf 0x12be50278))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7)) (.fork (leaf 0x19e27c4788b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf85e925a)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1b21642b819) (leaf 0x1308b0))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15222414809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0xe21bc35867) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd613425843) (leaf 0x121812)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3746a895)) (.fork (leaf 0xca18c22825) (leaf 0x11862926c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e634c59873)) (.fork (leaf 0x2022043f879) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe65c5388)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1a233c66891)) (.fork (leaf 0xc217c2d857) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x14167b284))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdb5af24a)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21a433865) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbd5732e4)) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44888d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xf45e1258)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be33c6584f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3a473867)) (.fork (leaf 0x1021c437831) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x123896)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432825) (leaf 0x139842))) (.fork (.fork (leaf 0x10813f) (leaf 0xb4561234)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xecdd2254)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10218428821) (leaf 0x13583a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023f44087d)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x146685286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe0dba24c)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0xf61bc35863) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc4d82302)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x6704e)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfbdf025c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 1 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21642b855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b43582d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xc758730c)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1742d84d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xea1941a825)) (.fork (leaf 0x1722644a889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c71867)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd65a5348)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12363f272))) (.fork (.fork (leaf 0xc611421803) (leaf 0x11b806)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x11e23445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b826)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf61742d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2644b893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xcf597242)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1a432845) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2022043c861) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe7dc838e)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1a233464851)) (.fork (leaf 0xfe17c2d857) (leaf 0x134838))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xda1ac2684b)) (.fork (leaf 0x13e26c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xdcdb2362)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21a433849) (leaf 0x13c848))) (.fork (.fork (leaf 0x103145) (leaf 0xc05792f0)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xf75e725a)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21642b819) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x12222408809)) (.fork (leaf 0x16a2644a893) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43282d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xcb58f240)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea19431845) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1021fc3785f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x104151) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1b627c4d88b) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12581a)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18a19422843) (leaf 0xbc5712e0)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12c8a8)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a233c4784f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021c437869) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xd2d9e33a)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ca1b432825) (leaf 0x11f637270))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xb355f2bc)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x12a824)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x10aa13) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43b875) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe05b924c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a432829) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xc3d802fe)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x5d03a)) (.fork (leaf 0x14224447889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xc21642b819) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1a625c49883) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b435865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x120890)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619c31823) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1622bc568ab)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x104a07) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c124e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b22e44c889) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd85a9248)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23544c859)) (.fork (leaf 0x1ce1a433847) (leaf 0x125643274))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb956b236)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf15db256)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf617c2d81b) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239452865)) (.fork (leaf 0xde19c2782f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd159b244)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xea1b432845) (leaf 0x1388c0))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb155b2b4)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe9dcc252)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233448851)) (.fork (leaf 0xbe15c2781f) (leaf 0x110619430))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1be27c4781f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xdedb624c)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21a432849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x4e01c)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf95eb25a)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3446688d)) (.fork (leaf 0xc21642a819) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21bc3582f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xcd593242)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3544a855)) (.fork (leaf 0xea1b434865) (leaf 0x13783e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be35c678c7)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2022043f841) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe6dc638a)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1a233c64851)) (.fork (leaf 0xc217c2d81f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432855) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xdbdb035e)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b634c6585b)) (.fork (leaf 0xd219c32829) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11d80a)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2444788b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e32c4784f)) (.fork (leaf 0xc21742d84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x14227c1081f)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021c434831) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd4da2246)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb5563234)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x19224444809) (leaf 0x148860))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xeddd4254)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635469853)) (.fork (leaf 0xd619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3345688d)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e434859) (leaf 0x144858))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61ac3182b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11f88e)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7506a)) (.fork (leaf 0x1a224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfc5f13e0)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d6126825300ea0e1612f819a86ff0234075437d9be225946f9437b9192233c0ce436d8e3e2832111c2231452089a1b5c50f13fd016e02d85f513f50b6644882d886cb201c0cc4031806227ba1b0ce390aea38ea181ce311c660c0c4dc89fc86af1c24540870686ab27dc3d387450f0d0d3e1b089fa869b307c61a434b98ce098c634434993ee1afc3c543438ab6089a19ec4f314150cee36283398d2a1a3a19bce1d0386387a19ac69503310c7e6bf840b1b010c6e6f88df312e625d40ce41138562044a086ca2f02190c5e6a98d66862336fc0e08dc0861f38f418741c7838e391a187c1c71c890c1e18389fc85971af435482ca861b27143d889dc8617255c555895a86131ce43474307878e297c1e443059be213846f943039c62159c719430193f2209c5518824838f39040e38e4285ff1d343a5819882e305c40cc42fd8e022a3c38142fb90ae216450642f9898a297c26342f193f62124551884685df0e6421e42e78da61b7c10a42e58f561e1216cc88f03310b5e1b289fa85a31d1450042cd838e160a146c28d13ed0b2e0d9873f0d261a3a163c15704ad0b16354870085871024202819a85831af415b42bd93de023414880ee857724ac49681988573216c42a819c856f1aa4496868e85471c2c5468704853f045c08c819a853b21344fd42939cc239c20f1c1e3198d0a260f18cc4850f078c661428583c63302141c1e3197d040e0818be084fb040c5ef427382062f72137c10317b509b60818bd8839f073c5e9426b839e2f42134c1cf179d099e0e78bcc8497073c5e541d183a22ed2123c1d1176509060e88bb0847b07445d7423b83a22eb211cc20b16a508c61058b50845f082c5a7422d84162d3210ec161166107ae0f58b20843707ac58f4205840a2c4a106c2051621074e581820d03a62bd210cc20d15e1085e04e846f021108563858a850e11084e1d8819684231a8c384420f93f6148c17b835c8413336466d81e98fd60be44fd41e39976000465e40278212009c087403d93f20cfc01e834683bf0e6c20282eb07f907465d481b31755073e5e38bc90d5d07365db8a451771072e5f18be5030b06144f986c282072f540de8bd681f303e45bf400b80162e3c5bf81cb001607841058b8f02062d0c5a98b6500162e445b68b7683972d5c51d8b5882072dfc59c8a331675002e107810304162d540f08b4704122cdc0f58b27039e07340e881df03c6072c0058e6f1cda2ada005c00b1589072e0e58ad283c7078c56e41df83be2baa0e8c1d115f507360e68b0a839f07a458c4103841607840b081eb040a2da45b58b5716b22d4c5a18b4516722ccc5908b130206074c0e78af315ea2bbc571816315c1040e5818afd0205083e5b68b7a841b083456f819f15c108360e78ae284172d240db8b4a83c305841048b3482c3082c10681e103a6073c5828b0715fe2bcc57a8aef15c60584570420d840a2c52105c1eb16450826104820503d22c5a104c1eb164908165868003161d07ae58d81af163907a60e681e1161107360e881cd15f107460ef81d115d1077e0f181df15b5078e0f181e91cda39ac55a41e980162b0a0f1c1cb15a107860e681d315ed07360e881cd15cd07460ef81d115b1077e0ef81e11cd639a455941e180162b020efc1cb159d074e0e681cf15c907360e881cd15ad07460e881d31cd2399c55841d380162afa0e8c1cb1599073e0e68ad5039e07447328e63155907460058aba839f072c56441cd839a073c7338e65155d073e0058abc839b2b2c0e5c9eb158d002e4f38ab88013002453e800a8393002453d800a838f002453c800a8387002453b800a83830024539800a800f002452d800a800b001450e8006837b001450d8006836f001450c80068007001450b80068003000450a8002836700045098002835f00045088002833f00045078002833b27b44f48a08833727ac4f38a06833327a44f68a04832f279c4f58a0283271fcc003418f8fe2001a0c6c7c3000505d635c800682e71ac400341718c26000a0b7c60b000505b6302800682d717ec00341698bf2001a0b3c5cf000505962e5800282c7172400141618b8e000a0a0c0070b8a001209dc0070b86001209cc0070b82001209bc0070b7e001209ac0070b7a0012099c0070b760012098c0030b720002097c0030b660002096c0030b5e0002091c0090b5a002a083c0090b52002a080c0090b4e002a07fc0090b4a002a074c0090b46002a06fc0090b42002a06dc0090b3e002a06bc0090b36002a06ac581001103462bf8008817315ec00440b18a6e0022057c479001102b6183800481570c1400240a986060012053c2ff0009029617e800481470bec00240a1858e000204cc2c1000101f60b9800480f705c4002407982da001203bc16b000901d60b3800480e70594002407182760002037c139000101b6058800480d702bc0024069815a0012033c0ab00090196053800480c7029400240618146001202fc0a10009017603c800480b301d4002403d80e6001201bc071000900b60378004805701b4002402980d60012013c069000900960158000804700a40004021804e000200fc025000100760028023000d006e0028021000d0066002801f000d005e002801d000d0056002801b000d004e0028019000d004600080170005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x8e67248238848f392472640bd817a3052106c0bd1825002e05e800b182d07ae1068bfa817b1254123827d04d602f40f58bc2892b08345ff4493841a2ff211cce4b0471071e71f81c6860738b418143f59c520fd219bce07066d0f7670283368513380c14442879b620a1a142cdaf05090c466d6831107ba36e2188c3111b8912466c184859ada120e6ac847d9a9211ee69983e39a3a0f861048d0684df335c137426999aa09a2133ccd304cd0f7e667823c84130a0c1ef83e1199a082466e43e187c233aa1efc3df19f1078e64e81e2845b326c116421b9932086a1b1cc9504310a0e23c828307c6324c1b18ca287c70f8c658447998fa11de635847198aa0f9662083db98660f6660e826d9812092e0c48bf484772e640e5418987560624136824b17762e5c11d418983122f9a1d5cb81072b2d6c5b7409f95de027a149caed013d08e6149823907b2395a11cc2391cbd0a4e149839507b239521cac2391cb90cde19b8e1b07b6384219bc3371c490a261448e1907b6383a144c3371c450a1e14383dd1b790a1e1888dc8850b0a141ee8dba850b0c446e3427384e60f746db42738622370a137c26f04e60824672427387c233ca137c3df1a0109a6134826f0412338a137c3e119e109a61ef8cfe84cf099c134820919c109a61f08cee84cf0f7c67e423d847a099c1048cde84cf0f84676423d87be33ea0f1c1e3047a0d8c655423d87c632e2116c289045a0d8c654422d87c632da10dc28704360d8c653421b87c632d210cc28504320d8c652421987c632ca106c20d04e602f45df8268841b06245f541cb839609bc133823d1779072e0c48be8813f08b404f81cb0436083410c83e4868f01044f742c99c26074470a40a59b52112c6d3403d800227e41a3803d014a0b220e7c565039d025e0d78097072904f60d9818b02b604f210ecd7f1b020eac10e43cf8e1e0f3a0f0c9f70f5607821e8c00107a101fe0d780b5012e01fa19cc1b3067111b60d78394801300244ee430d80120c3215bc1b3056d0b060d982c0834f0fec53283fc834b27cc0d28a41034d04360868110859724b416544678f0a27da059c1b701650f0e1e189fc81df03bc4f744618f0e27da22fc78313ed117600082c888b320b44fc4455909227ea228c1b302790f061e089fc878f0f1c4fe43cb879627f20e0c1c108f90f261e489fc888f06bc03f40f381e627ba075c0eb13dd03b607689ee81e303c44f7433f867e27e2017c19f005d05de0de8176887f070c2a141ab835627ca21dc1a513e506860d089f2886f069c4f941a9835227ca219c50113fd0afe0d9868e800f001c15f435f86be27ea1a2c34513f10d061a089f88863209c4fc442f8392276a216c82b13f10d9e1b389fa86bb0d744fd4241934a2802117c78913ed08163c289f680871e044fb4041808601044fc85dd13e502f612080bd173a2e545c989ef023d02f611789ef16da2dc41028b57017a2d62215c9f70f062a4c3c341a3834627ca214c327065e065a212ca0113921d141d240c78192031c0cb442385620144084441f98321c5c60d440b87320b0c1e644038912065a108c70f042110064ff8a6d0a010f961f28b0086070c0c71b43f5860638d2117c22f1711072e0e58b2c813f027c59e43f38302061c10943f1905227e21f7c225148e08a21b9cd2f06e634c21f6cc670ed231a21f5cd7f117e36021c1c72303f60674002819a86c732840e68c9e855f31cc63a8c6718d2316c52c8c52846334bc42e8d30843b2314506420b8f561e020f0c6590f010746296898d13f5073e43a89fc839b1ebc15789f682c31ab4380410386c627ea07cc19f0ba503de20384031415033669783831a61002e0e683eb0206073c0f58bc503a208c410e800b02c207841058ba517262e9c5ab8b6d01ee2d5c5c98b29019a27ba07bcb31168a03e45ab8b93167203da07ccb5316822d445b38b7701f22e2a10ec21d16c22db45ba423196da08c45bb8b8d00162e9a1f5c18917dd07366018c0107d62fc40e68bf287d707ac5e0826b04fa091e0c48bec83d7091c1f5822f171a07ac1188b7887d72e8c1178b8716fe2e845ca8a3f172508be0f58b6d16e908160e98b5c83d7074c10e8b6283a708bc1f583ed03d608141f281d287db072c59743eb813e2cfa1f2cafd00b62bfa1f1ccad000e32ba1f0cce7000a33a21efccf507be33d41908cf687bf27e41ef8cf5065a33da1efc9fb100a33da1eecdb508ea36ca1edce0906d6382a181c3031c6615547184303860628021ecce510392394a11cce590012396a118c21d16ce08e404f81e11685087611883d9039608721ecc09f1681072e59489ef011e2caa0c4cbe303122f8c0e589f70d922f920c4c9f317ca06244ff409f9672027c59d43d79a5234f469f8d2f1a62348c5378d1887ab06dc0cd43d185e60c9c16443cf8d461c1a1e2c00106320b4c16443bd9be213b46f94391872221744fc43bb93fa2a941dbc8a113f90e4e0fe8a0a82e71c040b9870487130e4c1c4819a876b01d404a819a875735fc6c0831f119a27f21d3c1fb03410e965008aa51349084e1d68212814f0fdc05383fa830b061436489f6874308041018196814b02940cd439d93e605fc4f9814b03aa06a21cbc25d029608a21cac20300fd0e3e286848709810e3626e84df03350e2e283851314150e1e433886f0339)) (q (ReplayFast.packedGroup 6 0x59c0c681708ba334644fd8d391a7608c4682847c8b9f045c049810e8b9b03ac03280ec83f7306460d81f303f6066a2e5c46f0b9302741fb443b93f20b7c285833e80ef068c03b843a8b8f088403c82248237046c08e8a0a8a7f1eac29f423b8476047a2e2c6550d8e17ac23643c193fa17141e045b793fa02342db85650b8b29c41e142e58cb20b922acc1bd0339133653682ee814b029426642738ab202941394311814a0c42249c55709250d8e2aa83628413155c2aa809f04123492133c55504cd0eae2ab809f07563212134c55504d1128e2aa84a2841b155c10641eb8aae07aa0c4c09f0aae062205ec557017908662ab8555013e086223bc557013e11da1cac557013e0e5211ec09f0aae155411e8d4a87c3027c2ab83e087b3155c04f83d887bb027c2ab83ab18fd09b62ab809f04d9092e2ab809f049508ee2ab809f0475072e2ab809f03950e0e2ab809f0706317213ec00b04f90b2616483dc86070b24181428985920a22268c55909a1133e2ac84ce850b02941424287814a369414345c38ab23742171c5591ba50b8617082e313f905760ae84508b83065c10982f507ed00de0d180370351110e4fe82df08860e641e1420b841627da146c9f7147a0a322dfc34b18e503c60788a1f01dd16f64408883033116ee05d810e8b7302ac0cd430793fa0e641618306882f27e401a8340881f103c20b8a0a8b6f27f40468565078116d64fe8445060d0d564fb874513ee0d543d38a910f0116ce04f855704960d3420f45b193de03b451480f08b5f021c12f822886ff27bc01f845306fd15de2b285768b5b27dc102822f0caa0bfa2d5cd1b13f634f469f85a986e6348c6818d0c85df111417745a7838e0fd418785a28b431ffc401819884d702344f7400b8aae09ac2d38c050b4a168400545a7841a002a2d2c57f17e115664ff8dcb091637322abcbb702a62ee2164c2c913fd027e04f89ee8aab15542ac89fc814b27bc052855713f1168e72782388b4307ac05e459f883e2fca2cec9f3006614341dbc151034501264fe861f119e0eda018c049006200ba2cdc5810a76066a08fcb95023e2e4a0c7c18f12b916660298597806600ba023c031008e00ba0c9c3f1032610c20c7c18f12a9165603e819a8b271c3c350821486f30de40cd45918a06282a2c7c70f033915de0468576852735cc6c441cb96da072a04fc2930082027a2c5cd0d1a45160e60c8727183500b6077802d01d516064fe808908120c1a2bfcc1903ba306a2becd7f083636020bac6a312ba05d4384457b9bb2379a2a7c1610d5a153a2bccc3f188d15de0a882208ad70444053829e86f735fc1bd8d808acf0544263456386560c940cb455f812202ca2aecc190e3a306a2acccc905c6332a2abcda708ae36a22aaccc905c2332a2a8c7d71261153e0b487088a9b00e40cd454b857e06620b6cd771b1905ae0b6816b0e15144602a8510816302c4505454982ee066a2a3cc4718b510b61f88a9d08590ab62eb819881f3175407c40cb81960ab4084454590c6218450643498f260d2205fc0bf0182065a2a1c9f90a2a00fc19f4541833214cc07c453f8f261afc3c6453d93e610ec52181aa8a7727f416e8405079511860218a9108c114e64c581608a6f27cc28a81510a6e061c0d1453793e614540a882d30a62068a29ac25d02ae0952299c6cd0d960662298c181032d14be36386c5033111b62eb80f8868b0ec405f846c86830d0452e834484a3097c04a82508a5b1b1419c4521832e0e8409e425792c2258c0ce425584aa28d412b451b863a03042764403890e100a1bfc9ef05360dfa159c2a50566282a289c7a10f22119a288c033018205f4017450f85ea1172283c2d508b9056e0ad84508a0b07540ec819a8a0302341e144f993f20b7c28c833e88db026c040846c89db00d40c8802e88af115c47c89fc89d30cc4199819689cf249c494819885c30b843ec89f889cb36346c7831f1ae635546af44e393ee1afc3c9822e89c327dc366865d008503ce4f780f3145603b2139cdcf1b5609ca26fcd851b2d12466ad8d74890b356c6b744839a6a352a23ecd091a3d0f7e6848d2486c70d8c1ef447b98da31fa23ccc6d190911de1c18c5688e3310c62b43e598863172136c26d186906260c48c1087c72fdc60843e18312302a1edcbf718150a0e14184911b310a0e14184851b0d0a0e14184831ae10a0e141847d1ab90a0e11e847b1a9908f610c83e31a6d086610483e11a4108261048219047a0a0c66842098412342a10cc3d9043211e464b43d9875611dc64043ab872a11c4637439587060f9462c438387060f6c622438384da0f6461b426d849609b4610424b8312092c6064189847606245fc433b8e3a07cc1c1433793ee1b343d586550f010c26365892503661aa434b830883a706cc494874b067507263cd81c911ee25fc4df89da8397074c5c181cb07562e6a11dc1d304760e545c24303866e0c0a1eec3dd060513766f68dfc89b737bc6fd44d39bda37ea268cdd51bc5133e6ea8de0899b368c14344cb9afa364a261cd7b1b2512fe6be8d90897735ec6c844b79aa635a2258cd2b1a8112a66968d40894b34b46a144a384de34520f1cc8b03c5127e64681e2893b319463b449998c631da24acc6518f109f661e8c4e8017002c616426b801630aa0e9c26b03a62d7a135cb5b16e5) (ReplayFast.packedGroup 6 0x55409f46758e3a1c8c0ce415d828a057213bcc6704ee31a2228c14508a119ae0db819c8c9305640bb46119afe10446c045b392e606722d1c85f03390fd620783fa861f0fd4187436186c2168a030c66b0c92018204fc6110c9219ac04f44838cd619242d942e38c22120a104c66b0c920b8c10443ab8c9219ac1d544b78c2212da18bc611062d0626324818888ef19243358476872b1924335839487c319241f043d98c9219ac1ec43dd8c9219ac1ee426d8c9219ac136424b8c92092a0e5c64903950d36335834c870719ac324838284fb19ac13e400b8cd6002c61e8c50838f0d840e3430f86c20c3a339c6111a9d19c63358c3a8a8719ac61c44c58c2235420a3c14708a102461538121012102e60aa84508163131405884c10172131211ec9f90892150a10cc66b0c22192410c8483055e08f22d3c3610606169a337c6410691177e4d9808d13f903e62ef80f888f311e410d42218292088209fc13f08a119b6500887a855f34641c88d1a84f73184157427784f609dc0cd415b828e056a335cc2f040e30c22dfcc5318be16fa264c4c9148e1312334c05903351996224864e8cc71eac2d646618bd637a2298c1870a61197e23d83628cbb17b414e465b8fbe0a721ffc3fd146a0ffa32bcc3f0696311c2af45af82a20a6c2d7465394da10f231fc4530c7d193e235864d817610f2325c64916fe047c125413d829204f211dc23b0c932d5c0628b588c8f312462d85e08c8b140469345678a1a159a321c1510c1d190639c873b033118fe4fe82df0b6d156620a88c90ab118f64f9803900520682079c9ef023203ca2e4c5730b9118ee17b85730b950e2669783891a6118e604e86348c6f086c6388c828c0f34bc3038d3087370e6c0cb463587ee29c41fc4347868e1162146c1ff0519086e171821a813f0b8c04f436385c60d8a116c2e30459127e171849e83c70b8c0f1421985c6086211ec2e3047915662ac819a85d70bac22e40c98192014401740f393de00e407941e193ee1b2c0f0463393fe11fc318c50d086518be0af84d680c70ffc03183f687af34a41eb462d940221ea315ca01110d168e6af8d790996029426982c9038e168c18783f5051237dc6f485eb0bf63634272862787d635aa2bccc73055e0fb42bc42218aca0882245c48b13fd133e2f384ce8c4b30643978c1a82e717bc3d581728c4734bc4328d308bc30d2c63843799be237cc4ba85e0819b34bc69880cd06f11886385870900b607441ae461f8bce1c4c382453f8e7a14fa30ec52309ad0fc604383f0867324a419c461b84c2096c505410393f60d9c51281028c331e3c3cf822e8c2f34bc1c38d308c2b027423483f685c732441508c8e817b0b8c05e8613181d02f605e8c268c27306460d8a55180918461d98d448bc337c42f08df28a97139c2a5448f8ad226cc1e3415d8402123c0ae460f811a0a6c306c2210c17295c10f460993e6010414d81aa8b33061c2cc45c38ca219540cc406583b6075c505405f80ca019c02f80b2804f11a4013455797e60f8c4f98c23184a15fc60283da8897112c4fc455580da0f2e6c48d8b07d635ac24243c993fa0f2451683ca89a31e9c021449d8b1a27fa24ac49d092a319c6348c5f14b2314a188c00f0022084c179846507ed0a1e062845e850734bc698837310da27e2133c2870505086e10d8266841b083461342e3817a30a2141c2e309a109ce1718dde84df0c446c28d9c813f09cc2aa809f0aae0a0a134c2690aaa09bc68b450784d2344a280c2691a210c4618885c2850b368414242a1854227ba082c429032e100c28340fb93fa1594280401f820a007c07d80f28b3302dc2cc451388ca0c4c21e4349869227da276c51313ed0c8e19184ec82fb01440be460790be0e2443285588bc313dc2f04605890e0e6c16a83d0885b10b44fc448189020eb417a83c488c311844fb46038e721a4c36282be86830d044fc43e389260f8a048c091021d18064d98a008bff1f5c4fc45fd940221d22fdcd9f050917e62f787008bef21d4500418f831e0672267c7130e0d031606289ee844b043c5118110814b0294267417d816e05f42cb4061849609b41a6857f1809017e02f8061044907b66c4806d8b86366c1884069983207b460d406780ce01b4112406580ca01a4112458f8e26163a1f8c01b0032004c1c283f08b5734bc1c08d308b2327ec11889f8872334bc5378d3087030e441c089fa89bf137c139436593ee1afc3d2822e865b20241b240f181e227ba190c32d064227ec40289f88abf316c638450f8aca0234115423b93de2db411d43d787ae16aa0ecc03903b206b21f8c29f0abd0e1612e8384832714242c8416b87e2064c0b5819c869f27ec0818a61069d141e179839b0a0d1236246850e8beb0a8414882e585ca27da19ecdf11be60ef419e45f388320b322f8c1f503f2282a05ac0b5016e065a2f0c4f5033625cc2f045eb85c637720d1c9f30302068a2f2c79512f210ba085c109146e042a096c9f70cba04b2097c717054504b6097812d0bca27da026c04d0219023e04789ee834727cc28a81a28bcb1e4c297845e8007000c20a819a834700fc0d145e1800606722eec29b044110ee4fc803b08a610ea2ecc9f70e7a1e4c21545d3839a1e942e945cf8b9e27da2e9c09d0499173e3d284e2831b197416c41718b9e009c053819a82cf))) (q (q (ReplayFast.packedGroup 6 0x65a057c797085d02862c7870c809f08ec3884031865200c402780a10153015c24480c70d3d00c601889ee80c7119402b809d0562031c08a4031809e126c24b848908ca02842c48a010a5616341a280bf0806062c02a8031005e02a41c2887b110622041d9852f087a1c14073819280bf0e1402f819a809f013c38589ee809f013c09e82d301ba27ba027c9ef13f2162450080630e9616f423d819f076621d439e813d040e0ee4232852b068a161c0cb8099059e0d741b383ff009e02bc1c281b9095e14220dcc433037606e412a406380c61afa0f2c2370486089a09ec201027906c604380b28327039410f4063893a162450080630b7a0cda047c197074204f2031c1b300c60b4c06e89ee80c716344fc8589140224b41d289c1138a15d40d980631bae21ec1d988750772314c713852b18f60a2c38282a10f2e1e444f78283068a16142c38dff057e2fc40478433031602642e540dd868a146c0cb408f88ca14b46b585cb01320bdc05f8de5087a116c2278d551a060d2c61f823b092602f46258c5f18e6156428087110cae1a1468683d70c4209f424c824709520c5c6bb84cb13f23654170836b0942140c25984af1be2186c10f8361011e037435083bb1a4617cc68d819305660c0400385db03ca0a22031c58914020ecc552887508ca0b8429584b5095a12e425e8921074a15d44f7834500c612d44be89f908660b4c0c5406384f216f40cf852101320f14167806313f211ec1ae8433009e06c40dc83850a9109e613c8695127e24c21dcca01084a24b4495849d0b860d52144c6071b2a029426982c9038e0c3c1448df71bd217ac2fd8d8d1aee18846aa83b9077e193a217c8f7085d18ce036868b1b1118c60bf86328a5b0ee41df82d5017e10f2217c9af085d0afe0bf8630831706440c54279857e14b40a984c684eb09e413a819a887f13ac21f471b8b4a1a92385c05705621c2a0e0c11d03811c666ff828880bf021c02f4715854203aa320c7930c82117a2afcc470abe1a12388c3e30d4a107a054c0a301520da2383c25d0e0d1c2e23786808317062c0cb4707829e088a28dc0550a35142628485030966186c11147058e7a1e4c145470381760ac404e846902e10a2e22f8a89045d0a1e14582868dfb28044908424845b31c411646ab8a021aaa37dc05b05e11be601f844901d91b4e6b98d0f0da5116e220845b0ca507460e889fe8def27bc5b6864a8deb34f425b46f39aaa12121f6c65f07da127a2ffc2311a0910c62ff84308de323840214325864a0f62377c9fb1a3208c433d41b7819a06dc30b46ed82660dea375c4490a251ba61bd8d888dcf27ec68d83730d611b8e23484cc88b3168422c43b785360eda36bc399088a1b5623480bb0ca51b4e69186888da327cc33b85f10072068211cc795045d071e0e382388223024c088445580b6115235bcc7b0431086e23c86b704350aae0f487e90c290a166c48284851b27dc155828c8d771eac35d46c98a0e349a0d2c03903491b160c0845082bb06040ae45ed8a6606642f687a502c108f64fc831d04791a8e35189568d871c6438d8a0c8d83072c1ed46ab9a4e1a0e69e86208aab12442aa44e58ce2139233fcc3f188e0f9435544c59af23632112c469013a0892211c0c7084507de60c81f71835127e61f83950696197a134c49f04d1078e0f182688947127c251424783c6128a0e3c1c7048d12de26284b68ce313146b24621898a358a106c20d0ce102f605e8670845b32241164543984a150a205c4450815171610a862089a313444fb453f8cb214fa23dc8030b890d8e23d83628c8f13bc278829e81970424065867e8b77046c2dd404d8232013203fc08100fd0ba6174845c87bb0f741b143ab8d0637c214ec29d0c8d0a3e35785d284370eac10d428d93ee0a3c14646bd869a0f9223dc477069611ea35dc5e90e010a4e1498284886f06a450f84368aaf155c2a146739a7619ca14ec6b718e105e604e868100b627ec1fb817103d206f415c829c82b705e40ad44d18b86134235cc9b714011ade1f68c528c47188c1b146b59be237cc18d84f709ea0f52326c4690c99042e04e82b102151ace1398de88c4711c423d45d19a0a27e44fd8d1b06e619ea2d1cd2f1a62188c2d143918ce60e442e846b19a461a82061c0c50186010a355c34b18e11066062828b008510466bf8d810822106450546a783e6066a2accc870459106e20d85588d4b308c2a146a19a7219ca34fc2b1042d102e046840a8d330a9400345f19afe360433b8419082217c234bca57049d1a0e3418df28d270d346244691814e0e12238c34d08e10a0e6978d31050621a4506468f80da3624303cd7f1b0215f42ac42e388fa181c171468d9a1e348a2acc8cf0ab11a2e6b986899a7219cc6af454f8a9e05d233acc19183607ec0db86748d0f35cc0f646859906086a2d3c34d1892316a272cd770996139405285fb09a617ac6f48df70512169a2b0c56114150f66179845c831f0f641b1417582ea063a341c4f509ee066a2c9c7a50b25174e0e687a50ba6295c04e824e8647024c11240b780a202dc1914681813a042a33fc1cd008500d601a802e8cfb0dcc681467b88fa0b8a19fc9f908920cfa33cc29f021914d64fb874506c90ed629a83b480eb029c03a46778afa066c20acd7f082a3602001cd7f1b0215f4001837a827f) (ReplayFast.packedGroup 6 0x124a312cc4d189209ea23bcc53069611da30ccc5300160d2c24c46038016313424a45f196fe047c0c443ed8a5e0afc4f941ef8be207bc0f88410872b248412043258b1227fa141c6cb05050c36365820a85071eac18641dd872a07720bac28313f105a64c582c50d521c240b4817483a71aa40e941dd87da0c9207ac14b03360a7c07a415382a605fc0ee86db0a1a0c022f0c9f3088e08dc0cb41a98bc206a21e5c491079517b64c585ec828f14c40a341138096044a2f9c8810331178e17680ab07f10ebe1d787028bc302b426045dd806227f209bc4650999028609b81330f4a1ab4050450f8a1a05fc20044e5829e0e14287446d9aae27f4248846c896727ec4fc82311a32340c2808d271a7a12dc6b58d0d1a461a8427243918dce0e4435043778d9e10021b3c9fb06ee0d9a23ec6a10ce60abc23e445393fa114c25945db85360e5a2ebc2bb14011736234810e8b8311a405d83228b3b280443a45999a3627ec11f84b10cfa1402254c2db033507f60fe840e86bb046407ac03901e90c9e4fd82f3064e0d72252cc05083e163a166c4370ab109162b682cc847f129425482af1a4d042611f824502110f6e11d83da8a2b27fc28a84328b2b1784342458f981e1a922bbc5650e0d13e64da8921048112d619489fe81ff1634021406381fe186c0314479854e16ea03bc0ed0b9a01da23bcc5f18e5117e4fd8d1904621ac2050c6bf01411146312857687f70e6425a43c3987e0d2c0c743218ad2177c1e142418aea15bc12041e588a205140f242eb88ee0d2c23c42c784ba0b1a174c9f908a600fc27c42cf93fa0e6429d4217859e0ba20a1c2cf05d504160468221020902e60a180b8825b223c44889f70a5e04b202ac05513ed058e2b985c0815311d4488865280f718fc4fe406b8f56073410b402793fe21d444083b311061a7449085890b1a27dc39e87930a5e109414383610516117c1178575039a009c04e8469037201ec08783fb04aa01ac0cd825d049e1abc301854b02ce058c4f7844901510c562eb80a884e30c8418a827113f1160e2f18713054515e64ba86a28aef160c33581fa8ae3191c08d430793fa11141834557940222020bec33302f914a628f85291415051e0cb8403028d154e0ea814d03590e3e16a838e8a8324ec6f244ef93fa0e64045424d8d2e0932236c31f1b110ff6103873d07f909c6363846c824309c4090430d8bde262c162428185420a0423342d9930e0c320f0c1e105b10c3648d830c8907098427782cc87fb0a6c2bb435993e605340ea8300855328042de420f8552083a030c48300c227ca178c2f707f9073e2a981cf14010a760cc85e90a81086e23a835905e108361068c19017a07ac5f98bf114a6306a063c21b018d09b6136829c892f09b424b4223844627fa045c08b13f901ee4e3807a87bb0f744ff41b9876606e22a4c5250c610afe15f89fe8a231c144fb449d8df227ba11cc23913ed102620489f688631b2c24e4089811210c2057c97f015d04f6244813c86570cac288428b851627da03fc20300fd0cbe19785988a5b005c00981fa880b007400c81fa87fb15cc1fc40a393fa10141e480a307f9096634882588a5715bc33645218ae215b403244b585860ffa0d4c4c7096a06a228dc61913ed00ae1b3802b06b9009e04e80268a1315a41e144e38cc627da223c56505aa111a265c25d03aa05da25ec73d136a090225ac0370b2912ce4fe82df01f50aa619489fa82430aa409080068813081454a80428117022c20483c6895f1114327412d93ee1cf40968640841f27ec232820e895b1a9420f85568307060c36789f6893f0474231810e893b1d2c15b449b93ee1cf42714497853a1a12227cd8b00d9112e02e8278834b06940cd40dd88520372088c11702210f7629582be844714ac1ee405f85360e1402f814b0445111e0a8838e886f311c2df8c610af109fe150820704fe117a218c4090126045c059442f80b617bc10743dd80620afc4f943d793e614340a8850502fe0c021e2c8f908950efe1c6838383360e14324429d8476124c60786a518920e0c14e80c6877315cc1a2815d0b810ede17a85c886d70ecc05d844903710d862c483a486bf0d140ae84e8869b0d14047421b872a086a191c11706450c9662983dc860310dc4f942d796fe047c1f042898ca21182047c403011d0a0e68186ee84f327ec1af8a6b05ad095622789ee810b021422341fb83f627cc20f407b8aea027405340778a7a01dc334407380e601ec1274243876e27ca11bc9f3053616720dcc87b08d2194a064cb6d13de2dfc08f849e818f08ec2498c0f0d4a0f6c1a6867f187e0e541a5847880630ca401840a993f225f421840558a5e1c12018c05500ae00c405481930d3e04f406340a9890e02a202ac05513dd018e2ad82cc80ab162450080631332163402a84610f55018e2c48063091628041d2874b068a100c0cf85bc80c7162409e8a010062018c3a58193068a065c0cf85bc80c7163402a84610f55015602a85890912121c50089ef068a018c201818b019203840dc41bb82a2177202ac0c500aa015c34f4055837619644f780c5006204f40c98345032e01540178465076610f40708062837727bc0188193068a062a06ac1490445034627880d501a213bc14f81b1033506e61d9887b0c9d064e1d6832481cf0c5c25d40dd8b32)) (q (ReplayFast.packedGroup 6 0x4a63488518823308ec175411583ae0a64152812904c9044e0c486a482170c5c25f409784aa112418a407993f2340c32d406f9a1a117c6af40518b1212f2025c04b0b1a27fa025c04b13fa01e44ff86c713de11141cc86d50259012e03c89ef0d8e025c037809d0562057c2b9810b076611a40258051076e096203cc9f30db601be03c86c700de144435f40e3836a06b205ac00b0c7d025e4408055110501e603c89ff13de025c4fe8399088a1b5204bc6c700de025c441888113fe27bc4f9873d016a2a242e1898b0bde14cc15b86a902a502d6363873d00de220c44085330415025e4ff89ef13f60ca430b8223090e0d3203cc9ff13de27cc03c817f06b207644fe808d060d012e04e8119009602ec234811480f31624316406f8d8e27bc4ff8079017611a426689fd06d61b1c03c89ef017627fc23484cd13fa01bc04b8dd7004d025e4ff89ef0d8e01e404e82b1017617344fc870b13f611a426689fd0b12389c0898323075637fc11889b70216365468c8b7f0c62047c6f2873d18f60ecc36a80e301c22db425685f109620a3404b86c700de1e4c29a409798a619ac2ac84b30626184c0df81c506e21bdc5f8850d0a1e154c245824102e101e6363812d00df01bc04b89ef017627fc23484cd13fa027415885cd0d8e26d44f9817f0e7a0e5419283b302e21b540ab81d501c6038412780790355025e4ff809713fa162430140978d8e01bc39e83a909f227bc4ff89f302fe0d64381406f93fe27cc28689ef02fe0d6403789ff13de025a037c9fd016a042c0be839b0762084c201815b00de10040da830087370ac404e80bb093e17344f9817f06b21b54381844d01c60384290853c816b27bc316852b075d025e4f9817f046e04f404684470bc20e6c05a8096825b238409646ab9a0627e44fd8d1904621aaa0a9c1530e191b1e4ff858914011a765b682d688a3114432f465b9a1a117a189c1cb181e1b1c1f083130d390ae615c89fa88470274234842280db1ba403642b98572196c0ce433f8892193218cc319067d106e6bf8d810dde04cc20d45199a3227ec36486e6867f00fc28c82d3067d09661d0825885df119417743919a1e348c1c8426398d2098c6334141803a006c0664133826604d41c4413b827605041c446ef8026005406646e78d0617fc34046db93fe149423f850e8d9f28044e484bc8d8f1c6c11d46bd82ea121235dc45b00c9099613280068d631af417246a388fa357a34fcc0f05190e7e39e8a0086e3314c1cf431385d61694349403b93f20c4c1b8803a8cc71a4c331469d98b60b9234bc6a10a0d1a46364862e8d033434340439f8d260e7a345c6930d791a06324868a8ce328042de42bb8576109225eca01124212f2089c017002a0a7c05d81128cbb27cc0cb8531046d195e1c684c8864b0c9437e45cf980a11c41f085ce8c830c941d2462398a60d2c311462f8d0616a4310455f8696157a1cfcc5b05cb0d2c31b4195987e19c2012c39f00d900860ca81830042009417289ef045e0734011826b88d21a02012c19f140206544fb82ff111d008601080250c5e27bc13584450e2918be50089fd10f5164e1f58d6b1ae5094e0e687a504a50d664f9850d06b107f660c8c1b03ee07f40fd446d9a1a190202bc05b00ad076614d81510a1a05fc0ec40fb81f627f21efc6bf0b250f2e68783de869327dc39e8348873f0f2c236439b873e0e6a30bc031065627ca21fc1f1087d168e4fd898b0cb90616292862e830706144f981828b2327cc28680368713185c2d189f906e627ea066c0cd07121642252c23b094a2fca01dc449007518e617b857308de18e2238cc050cad114622884708d171a0c31082af1a45026e235804c810b026c1cf80848d0b056426b43a793e614341d3427f84fe087a33fc345032d173e349859f05d515862ad8560899311fc26445b389160f722bcc9570af216ca11dc23b0d4a150c30983da86831ccc2e741558e2e05540bb403b80760d02339c65f03f611c2338c6bd069618da07dc44501f50a3635285a501ad05ee0bd828c8cdf1594307459b93fa0e642cd455192fa154202bc0570e010c5618a89f88cdb1b3435d420593ee1afc10286e10e1119ae1f285be8cd30f6c23843439416186c1a1466398a60d2c62d822c81af035c35285430c261b0232bc631181e150c2528bf30d81193e175869317e6107a166c27d0599191e1f183e5092a16fc32341898c620622310cd3f0c41141e69f8670896f34fc25b423f8a0e08fa324c5071a511406280823e8c831404694420d841a312a249c20d1899002e106800a817b02f462543e5817a31321f1c0bd0015018603083e485d70184624423b84760f8a0e5c23b0925035e0e583e280c7035c031426d84da0baa312c66f13ed0a762e1829c818f09b4063430d861a27da287c50f13fd18662c689f6897b12f4500432193660c82241c55b090517964de85e48c0721ec5004281818a0a0210dc1d1043515262a489fe895b31ec11d8493017a2dfc2f8811f095a180c30c81e30e66156431280610b9e2fca30cc6030c81042e234810a86ff19244fb873d06fe1afc11d8493017a31ec5b685110b9e17c430c84ad0c810dfe4ff80bb13e60dfc4fe836a8c9316344ff42cd892a0b32320c1e30c821562323c55903c50b3616681e28c8331342df463f98a60d2c24c46318396) (ReplayFast.packedGroup 6 0x11e060804683c31eac27081e0845308a41cb814505860fec0cb80990791069614d817f073a0692156cc3f08a1044e5bf811f0225019e4f9806500cd049e0928126849f27e44fd82311a32340c6b58645094a093c18f831284870ab414e8041048509d62c689fe8157123c055832083cf0b7415b83cc8127221c5004069983630640f38069080a14b40fd829f064611cc04940b3860e27f2049c0870646103c0498463016609d4505413b987e04ea033c38b060100b61e3802d00ce16e2156c2ad053904ee344813b0a291076345841c855f1a0c31082af09590a9e21b82a680fb27cc286814d060201f417c404b809627ba0ffc0d7180a107c0ff40718aba07b2011c0710046084a1e0c9fd088a0f0207dc9fd05aa03ea198c44f0a0e1bca0c8c3310919011e1998191008d0b960188c0484c701044f9829b0a86182208bcd031a3235ac6aa86ab062e029426981bf038e06ac25b86610bf6098c17240ef810e045c077424393e614341214497823e192c5bf81d5092e012c60244219ad607b422784210d79012e1c9804b13ed12ee2c489fe807f27cc14d803f0a6d0e4625b8391097511f6346847c8abb14546b9454582520abc341447d8d2e19f423e449f894a16a424f4543949a0682229c453076514f609282e48a57162436744db837e136a229c9ff13f2114c2c48a0106d5136e26d81c685cb162c6b582e48a43057403f865c8a2f0e4c24d445388a627e228ac68d0a270ed433e86888a130ecc43d8512898b0a442fd412f835a016c097441582a206821c9c58d13fd0b961488135024d080e6b5816d040615f420a8d7303f60e4a15ecc53098a0b92093cd6b1aaa27f40b68203024e181a148cd550d02162c099cd5513fa05b4101813306f507fe3608276835314340a881a90acd062614881ff057a062414f43758b960bcc06e41c186ea0702283cd6b063e1a1a262c471180a27cc5f8841f0d82169a12ac4c50b260952275c4030a6202e2261cd550985139e302808e88a3108409d86328413220c44085ec82831a0418b80a509a606fc0e381ab096e0824330413b828204ec126845089cb1a1c266c6b309ba06fc26681c689b712dc0d544cd835612fe25b84bb097e15ea171cd5500f235cc17144cb8bf6131e33084b6898705b410184210da512fe1be8dd68017083400543838926002a163c4bd092500660a78019002a0e341c142778d160b92126c1410dde09da0abc157058e0934103839485c7355417142098bf605b41018421041112b62ff858a876b0f2c3514393876a1a2213dc27b0c4e12b2171c39302720b8a03ccd1900f10e4e6aa89fd03da1bb4171cd1905c627ea1c8c3051bca15ea108c3cf15020842104c3cb0d4635ca0eec3910bfe0e4a0eacc3f03a9031e06381dd1a1e08221c1c01500320e0a15dc1cb05760d0225ec4710c621a7a25dcdf90e3106d66fb81b4896f37dc38c44b39a1e19220dfcdff037d093e37a824e895b12dc1274317862e093a252c6f50975127e25b84ba84f712dc25f4119823209ea24cc69304f511f623e8506872711f46b043918d42358219ec9b70a110c66366849883ab0cf41c84061867a01820c4c01d031104060ab81d480c704040314171863227e2006c00d02e10cf6089864e853309a414c42a78ab20b3414c42958a6214520fbcc19183607dc1c941958b9e0a52089c1130681058e0b88469013a058a092cd6b063e05b2048c33d01220a9c092810e80c306542bf806089331b2c338425182ae094224aca0110e906de202855d036d120e1a98432876b0dc42c542939ad60c7c149429598b6165212ec31f098909460a584ca8027004c00d825114920ed2056c5170982131c05684eb033507560a881d504b904860eb829502410e0e00e871707051206285865680c330fc5f880610901098e131863689030d2c31b408b93fa0e642b2808b059e066a093cd730dde1a22092cdf11be60ef41d584f3024a049a12ec4f704b9117e0e884008827104c241444d890e113222ac3b310ea18ea226c2d3032510fe3d6879f043910f61d7831088471a0c31781410dde09dc31b4127824e282a1f1cc0507c5108661f857d082a098c339441d869608b21f1c9f317e2107c334407980f2357a1d8c481032d0ebe2ba856f07490b164c582c50be50bf64c586ad05f90ea6273864084bb09740bb439b8c220cf213ecddb04f90e4617286b10b3e0182171c1ed089e15f4171848486b31ab44c585ef0f6a0bf21a0c1cb09490c9624985be862b158c232843c86273554355430f8e6e2724320430785ba16da181c54508a90bae5bf811f00c101e61c88078859310440e1821c85770b2411d42b7883a1084505409b8176026a025c2bb056e012c44342c98b4a163a099cd7302661a22089c0d70b4a044a15dca010b1227fa15bc2b7009616744fe89ff0dad0ade2c489fe854b137413283051bc909666ec8258853334644fd84b10bfe1402037c9f91a0601ba137cd8904dd0a36607854284e709cc26d427d84e637aa132c5eb09b509662f58dea84ab35e46c7424f9aee130a101cd771b1d079613e8498838b0f8c24a400b801612520dfce27059106d671383028357389c1874189802a13920bdc20103c9037e15d8a0080c7037c0314171801e108a0adc17b13ed054e28b843e810b080c042412d868227da030c11900c1)))) (q (q (q (ReplayFast.packedGroup 6 0xc1c2c489fe86bb27fc06289ef0dc62382074c26501d10d5e6ab89fd063e042a1aacbf107b50d3e629855e8347151c0d140fb93fa0e8c07d42758d5a153a053c09d08d2029a0d1c63704ea31ea0a2c9f3053605140d140b393fa1114059421f84be087a19fcde5067d0d2612d8698868f3464681824f0a7a062605284d303110cfe26381be855f1a5c157858b1aae00c468c4189899606fa074c4b7037d036e0c489ee80e703a406d8072836b12ec31541ab897618b2077c1ab01de06d20dfc1ab01de06fa19ec8cf1192067439088c5119a0db20bcc17913dd03f607e89fc86730ee44f743338ad627ba0d2c1a513e50a5614a89fe865b145c500407593ee01d4500406180c2071a191c3930c49061e199818683230eb40c842bd80960af2161c39305850c862f282de86270e4c28d430d8726126c500430b872614445004239872608e2183c3930bb2280217fc51300f10be628a8078825b0e4c09641c983920b7a11ec9ef06fe280201fc9f913e600fc11e42e98dc20852050c5e7014107fe61f841c83ab2fc40ff41c7980a0f840ea41ab8356071a16fc45313dd06ae07781aa805300a450040fd81fa2802038c071140100ee01d8a00805700ac500401f803e2802021c04314010b761d48a0085b3272450042cb8a122802104c20914010b1622a8a0085870d2450041d383a62802013c02714010b0616c8a008543138c500428788622802142c36b140106e60dc8a00815f02bc500427991022802138c535140109862a58a0084a70ce4500418d831a2802114c5bd140108961aa8a00842316b4500420b877628020fcc30b140107d61658a0083e3270450041e1910628020efc9c51401072e3a68a00835f220450041a990f628020d0c921140105364968a0082971d2c500413b839619ac23b8341017a012c61f41239402220a083c4910aaa095414284cd04b23794152830509b500a64ff80310f561afc28a83b51a3634142f78028820b253c217870081fb016401d80718d7e138c10580fd0b8500ee35f87ab0b0608441bd89ff00b2072c1a08c0518f603bc4f782070e7a1d143a582ff187e138c62983250c8e170c0cf85e90cda0d2c15085470ab209c415186370dc21b6411f8bf107c6197c25981071bae21d443d8d6b1b2a0d140828d550a8a0c5c0b680a50bf6048c4ff80ef060a1ad46f2803b099a346c038412384ca06fc0e381ab096e19846f28454820f27bc35f82110f56160c02c8c7b0e8a1cf41a58c3f0682314c2a38637180a0c942ac84b307b6072c323823f06f60ecc43d810700560cfa083c0ef092a1d144f7873d10f60d146ca83b31ad626cc4908c53040e27fc02c8c7b1a3611f4346849f02da17ec133810713de0cfa083c9f90aa204144a28d551bca04ec27240fd85821aa436c835681eb080405c40f38a460bdc1c6868481e31b6438640b7863a112405b80ed8426193202ec56505be15dc20540598b1a27fa01dc03b00621afc3d5828308f6220417f85c301fd00ee01d89ee80570a0c4fc847b0b7900a623d82c4803f27fc1a2815108ca0a6c01089ff08ca12d40a8829b0a1a007c01c802908ca14c417984fd005500a60d6802903f2017402c81f5030e0d3c13c852705e6065c232858d01da1afc39e87930a220a1c08640ed81e2109c21a80ec81e3161405d845b1416156c13080828043143401c80210b220bcc29840ef8b1227fa075c0ef0a9903560f683eb084100b64fe808d0bea171c01640cb93de27cc14d81a88157013c6028c7b07b609da021c9f70e8a1e94021408b801a0d1420180ca808f02ac43d80d5040e012c1a289fd088a0e642b280fb011e1c1c023808a81ab02ac43d89fd073216344fb807713e62384230834501f6023c00687aa819704f400680ad0426050c1a640ad81760a7c11240ab8b122802051c2ff140102261d681428107080406a407d8b1604ea03bc01f0b1a27da03ac74b061901ce091810708f100860d0863d0895007e04e801f08d227bc05d858914020a6c2c6802100e627f422283990b0a02342c3835d00ee223c443889111c2078429980a308561bc41c281cd0f4a02240cd814b00ea15b412083950aca16ec24580ac80eb02ec14d8445011a0d742348399013a01d41d080330e2901de4fe83fd140101ce500887a8043280443d8021075a27bc1a2858d0536027423480bb140227f4222808d088e0d744fe800f0002221c44888e103be14cc1c282290e7a13e4129840880430eb4008800113de0d142c6809d08d202ec50082070042280443d402193fa111c1ca88871122236c47081e10c6a0dd429981e9013227ec065823d13161bea00fc589140221ec00f89ef140227f41fe858d054210ac470401f940227bc4fe858d0ad202ac32180bb08d216142c38399088a14ec286809d087203cc2cd814d00fa00840198597003e03b403b81ad01fa04b40f880730ada16ea03ec9fd0ad227bc22280bb01e6166c0a6838f0b0a161c1cc858108720ba4286846901d6020c298840300fa0be4056849b0a7e13c40e685ba81d715a44f789fd088a02ec079859b029a16142c383990b02143419e85b5088603ac07882e1080e046c0f880ad09fe100c27d8301035e054c2ec82cb065a0e0446c8346815715a405d89b50bbe26cc4fe829b088a0e6430784ef015603d215bc1510cdd061e0c380c10b2d) (ReplayFast.packedGroup 6 0x1dc20f82bb0932128c331850118a62db44fe831f023e355c4ff8bf104da1a04085809317e206d44f7830500f6340c4fe831f003630140168b7f097a0aec03b841f058e12643318383094614046ab8b6d023e314c136810b0d020d2c0e489f9046235ac09286391a3200242c58c3f0786063c0ba8d7305261214133826f04e606fc25b844504fa02cc04f80db18f5024e6f28093024a0774470830683bb27bc6b5811f18a609b41a58d5713fa30fc1e183b5052635cc13382ad04de163435b8484839327bc05d41af80ee1afc4ff88e10b1a010a061c2670c660ab203bc9f300ee27fa016c9ef13fa159404683c113de27fc03b89f30d7e17d432c830713fa11143d58565011a0b540618399005a1eac32c89ff00ee27cc35f820701fd030e4f780bf0186081c110404793de27f4222808d0aca166c0a7827f0e0d006e4f789ff008d005e00d801705b612020b7c9ef089a19fa091c9ef0742176c04084eb032d015615289ff0b0e365402c89ef00120e7c1ba8793039211942158123035e1afc062816f07260154500416f862604dc6aa809d05fe01cc6b982c903d9041e152821116fe0dec4f780bb023e27fc1948031083e301402c8c7b018e041c0b78218820f375c6ca81dd020e0bbc6aa42e7854a0842138c2a513fe00c435f80590d5a1e9417e8215107e20dc13882e70dba10b2038c2a500e100ee152803a825f0a944f78345025d03f615280fc85970a944f780bb13f627bc22482ca844b0a94112438f854a048a1c6c2a5024506e615281b8847b0a9411e4279854a09e21c5c2a5020d0536152814c87030a942664029854a00a20d4c2a5035100ae152802a803f0a9400f4075854a01d2021c2a500850b7615282dc85b30a9416c437f854a0b2a08bc2a5022d0cb6152832c84130a941044141854a05020abc2a502ae280218cc2a506310dc61528494858b0a94162436d854a19c206fc2a501bd0b0e15282c283a70a940e9435d854a1672013c2a5004d0d5e152855685830a9416042a1854a0a82143c2a5050d0a161528284861b0a9418640af854a02ba185c2a506150cfe15286fc86630a941384261854a0982129c2a504a50c9615285fc831b0a940c64307854a0c1a114c2a504510c86152842484170a941054317854a0e920fcc2a503f107d615281f481470a9405141f1854a07c2187c2a50bad0c2615286b881270a9404941e1854a0782168c2a505a1072e15281ca85f70a942fb42e5854a06ba0d0c2a503410b5e152860082970a940a542bd854a0e7a019c03313dd09ee13d8356834730fc629834b03450aee34e89ee8497047c5bf824b05ae0b945f941b7836e03220c7cc3f076a063c34442ad8d66137425f81be8557108c18b428f8d7e187c14784ce834b27cc28281a4855309f425b425d85e61b842e2425584aa09744fe404d809a0e120cacc5303290a962c489fe84b311ac33c41d583aa27ca079c47f0ae603ca108c98b007606ba0b7c37b1bae27fc4c583291b2a27bc68182790cca00ec04d86b502de0ca405d82ee82df355417f82550bf6099410181bf03da12dc6b986611ad637941f483d308fe0fc424080f3095101c616889ff01fe05bc06f403b93fe00c402c803b00e104be0a889ff0a1a27bc14d80590f561afc09787ab0d7e000410886e10dca0a8c14385e90b86028c230412f8a62065c097422580b20b442128225066e19442eb424d80a603b210fc265067d04be0c38033025d021e04381ba8407375c12c82a5072206fa050c98b014101f66b5807d0b1635cc2aa82ad03da106c33d407d987e09dc03e418f849a063a055c41f015507f66b5867702d9077e20783f082171a0408541bb82a20a6c30581ba83b3021c10f41339ad6049409941a7862e189c08540cb93e605fc065418983b227ba077cd6b13f605d40ee8d730661029e2f787ab054501466b58d190a3214f418b8188801327fc2c4837f13fe012c60289fb06ba27f415d83831aaa0e4c63d82df046227bc68c823d09620e2c0288dd701de27ec1ae89fd035215cc1ae89fd072606ac4ff83b307160dfc05389ef050a340c025809d08d2069c2c385851b2a27ec16f836d00a20c146eb8d6b0462346460282bb070608f42588b7f1aaa31ec19285590d56093c10180a50bf609940df84b704b200246b986890b160af40fe837080130e2c1c989f713fe0d744fe83b306fe06ac23485c909aa27bc04e80730ae6161c2c28d9500120e7c1c0831303da0b242e9823881df37940d5809d06da06a46ca83b3050a0c942c28587017611a422d8d030ab20244355824f040602942fd84d30cc212dc07741a9872627dc0918279009606a41878a008013077c1c989ef06ea27ec4fb87ad13fe27cc4c7838b00120ecc23a83b70a4106a60a685ec80a327fc0d4839313ee077c02841a9872627dc16f89ef13fe0d744fe81a907661b5422b832103c20e7c1c0831313f6014418481f10aea0aa42d082fb0556168a1c5c35d13fa17da1c0c39313ee0d744fe86cd0d9619c21bfc9fb06ba27f44ff858906fd08f61c98c7b048e08f4681437f80960e4c4fb839f066e0a0c33842bb8096301415d4323872627dc3d585c306450dd61c989f70f5a0c320cac39318f6012c0ca433d918a1b0c19e436d809630144f78b6d05ad0dae60282ba86bb27bc05d89ef13fe1b8c03b89f306ba)) (q (ReplayFast.packedGroup 6 0x2db44ff824b0b1a31ec08f8b7f000a27bc4ff80bb088a06e2002cd55003201840ca804b057a0b643d286ad000a1d9c3b18629068a0b94299852b01fe01c40968dd702ca015c0e88160803327bc4ff850d0b0a0124194846b013602740398587003208040c080f50b5e10cc0cd851d024e023c5054019803627bc4ff804905f611ac04e807300fe340c19783391bca161c1a28d6b06520f742c280bb0136084c06e80db08b602d41ec80910ada282c28e80191bae068416b84b90482081c02f401993de04d44ff801916da044c5bf863107ca163463d8c3f059a10dc2ac823f0496050462987a50d5a015c4f78465065214341978403080214c412e83308143081c21e83a080ff27bc2c3834502a2161414d832f065202ec0b7844d093a080414a811d0a3a0d0a024c9ef014227fc6eb82bd16da092c089838d003627bc09a80bb0b0a0ca418485870372110423582fb013a024403982851a060b146f283c51ad60ecc03f84af0a1a2dfc31883e5038a08f416f858d18f6026c05a856d075e07dc505814d061e126428e8559080208fc3408531034e0bcc1ec80a507fe0b842698049037e12dc33085fb02da07f429e8607037a054c68d85d5070e116205ac9ef013a01fc286832f065211ac05d83f7062203741d08531017210cc1a98332814327bc18482bd13fe0cbc194846b01760684192809d068a0ecc12083f7062203741d08531027e0ccc2868482811f27bc2358441081a0492036cd5500d2301461f820d08ee016463d8559016a078c1a0834f047e048434081a7083e27fc0368623008e04442868077025e100c0c0813080db04d435f85831aaa27fc19483b504aa17ec133808f0056346c050870f08ca01b2098c45f00b230141aa86bf13fe1eac24482010d8a1abc38086670409028609a83cb06360e241bd867b005a0dc46b5408f826a023c02c89ff065209542fd826708ca01b405081310075023e09a83731aaa01644ff83291316346c17c846500da09542fd82670142074c047412193de340c224837e82230d144f741098b1a27fa050c70f07121afc2c189fd014204d44fe837b063635541b882571ad605b42fd810913fa0b5c0d085510db2119c32a8228821334141e582e70ba200b2050c08f131609e407e408f826a27f46aa8d1b05f209542fd82030aaa19ec68182ca80db04d435f8583063627f46aa89ff014e0a8c68d842f05f2379412a85fb04ce0ab42698555037e174425b86611bae06841b882d704ae35ac2a88d730d3601b2042c2b713dd01a6002817513fe27f40424005814200140e8806902ea27dc4ff82d105b20784172853302c2016c08482e502ea27dc03481e10a66028400281d10d5a27fc16c82090bf205340b48523011d0426107827501fe059418740a182ea27dc4ff82d105b206841b0400593de375c1a2817513ee00640768069000a05d402b80a081db27dc16881e1066e037a00cc9ff0d7e0062050c17513ee0c840a6806905a2118405082a302ca08a2050c9ef02ea27dc190814d00d20b44230833101761ab44ff870f0dba1b7c14281b902ce0f140b54057803627bc232809d017627dc4ff832905a231ec16c89f317e6114c286832f080610040c083f30a6216142c38361045e03b422d83d101220b8400d89ef08ca27fc19486ad05e617143328d03078a02ec37182d1014208e40d4835d0eae0c9c1ff820b00ae23344c4833c8143006c4f78135180a2dfc2388383048e0b1c08f8b6d02321564280814d13fe02ec3718d5508ca1ab40e38681034e02941048d1b064e162c02b89471bca134c0df84b70cc217ec12a83b5036e1a22002c6ad02ea27dc4ff89fb1316001400c85f9011f27bc23480bb001200144f9829b13f61ab44ff8539042a016c1358109021a044411983ef06760364059401993de27cc286818306ee08dc201400593de27ec4c586ad02ea27dc16c83df06b20bf405086bf00b6067410a8469017609ac00287df0e2e04341198249053e053c00c857902ed01a600d89ef026a05d44fb89ff05a231ec16c804b187e0ecc17d81e105ca0d142c2836114da0cfc06f848b029a375c0cf8223027a023c0a18069003627bc0ba89f713fe29b416c82d106c2122c17d83b3067e0d140f080df033e023c0a1822313f605342c2858703a2147c05d82b108d20274142845b13f21684090847b0b7615b40bc412193de27cc04383d702421582034c2bf07da2fc420c84d10b8207ac11d86f702c601a41bc80bd093207fc34586e3050a379415381168197057c2b982f50322128426b408793de012c4f98087019505d62c689fe826b365400dc9ff00361862099c9ef068a0ec2079c01501e5049e2b68412824b07044f7410b93f614741b340db8806065c2148216816727bc4f9829b0a1a105204fc33f13ed024e4f780bb03720a1411489f91006025a042c9ef13ee006c22283990da901ee0938135026501de4f7832e808727cc35f8043008d01ae21d89ee808f27cc20f8c3f18f60d54311402d85fe0094242827309be0aa40df401b835601dc00d830703ea063200dc02d00ee006c4fd86bf11c227bc23789fd0aca111405d82cf01360134023401b835e27bc0e4807713fa159404689ff010a006c28681bb00120c34302832f00d60d6c298840306a210ca00dc9ef003630140168b7f097a0e0c03d8d03058e) (ReplayFast.packedGroup 6 0x16bc0a581cb004a27fc04289fd00ee054414d8453000a1eac13c85ef0b4214cc1518243053a06041f9804104c6036c1d386a6805f27bc1a280f302ba066c10980da805700a400889f3010a27f417d402783ee023c0fd4021805e006c4f78135004a0014008802900560cdc63d89ff13e602144fe80771aaa301461f800b041a054414d8bf30f560ca41c683b305f60b940768229061e35ac2998c5308ee06cc14186a906c2009c23283450dd60f6c2ac8197004204141d58d030476068c13485990326379425c8dd7028100be0028011005200ac19b8029002227cc04289fd0452006c4f78465005200444f981bb01020a6c0a881d9004a27fc03b80050f560ca40d982830d961aa40cb8213062a0084179821701ca17140cd81f3016500ae19b89f3010a27f40628075045100a64f789ff002227cc28685850536054401482bd0726001419b831906da0a2c3a98286805327f40178445011a159401480bf091208040c0822b0b22100412d83850b0e10d428e81e6805327bc00d813713fd004600286bf061600c44fe82e5006227f417d89ef002200c44fe800513fe0d1401480770a1a14c4201840103a200ea014c1351ad600944ff803113fa163463d8341180a124c61f84370ab20b346aa86bf083e00143d58bf106aa02ac345823f009206cc2e184ed08ce1e5c0158d1b0d9204a415580190076010c0cc8029130626242f482551ae60b2c10e82a30bf607b44fc86d904ce0ab4101854105ae06842a84049806227f4002804905ce346a024c9ef006227f400880bf0092340c224837e809327bc09a8005004a1eac35f8583006227f400880bf00da04e41bd8d6b187e27fc2c68bf1015631ec1a08c05092610dc2ac8d55025205b4166823f01ce17ec1338345032e067c09a8c3f004a27fc2c68bf1015630141aa834118f6107c00287ab003208940cc8c5303a601f4101402b804a00c4002898b01f9004609a8025180a27fc01889fd0b1a0d042498c7b1aaa00143d586bf083e0ca40008011090e012461f812f086e0b345f883550d161564055823f005600c44fe82fa805735ac232844d05e6064c681802b05c211b43408d1b0542089401d82ab0a7a314c54685fb00fa171413382ad04061b6436f854105ae068449840498f560b0c0fa8655064500c64ff860513de00c405f89ef003604dc4ff4031803627bc35f80050f5627fc01880050f560cb2018c08d040208841408136805f03ec4f7402593fe27bc1a2802513e6163401785dd13ed00be4f7801b09ce030409b402d852e03da012c02513fd009e01689ee804b27bc025802513fa0ca419585b3005a27bc194815b004a27f4018850d027a0cac01381a4805b16bc17d80950141009e1a68213090e085a012c04b0109008e08a89ee8033072c144401793de02ec14f85b1053603aa002c9ef003627fc002832908d602ec27f801700a600bc08680e10ca60eca00bc9ef13fe00141a28402800b006c4f789ff0176001409b89fc800b006c4f789ff0176001409b8d54800b00145f889f3002e009c61f8024802f04d44f7801b1bae27fc2c68c7b16fe2db408f863102260f940028bf1023215640e2826913e600c420f8497047e30142c28019019212cc2a281a7014a30fc35f834b065211ac2c3801707d600b42d585030a3a1004024866506de0fa41f3810306d2262c147805b00460f3c08385d305fa314a024c9ef026a27fc2c68c7b16fe2db408f863102260f9408c8559038a09a411f84b30a8a069c0528031083e301468183b50716086433d8c5304e2346a016c9ef003604d404d89ff0b0a11ac04e80730b0e012419480bb005a0f4c207866508b6340c50583b5024e09540cd85fb01e6087a016c01b13de27fc2c3846b013a01cc2c280bb013600b400d89ef13fe161c235809d00e6161435f83290176026c21383e900aa03442b88a0b021a0494126804d0106073a02ac01b13de0fc4235809d00e602ec04d80630b76046c50581cd021a049402d824d009a066c151814902a900b622d861b0ac2282c0688244804b27bc09a89ff0b0a163463d8b7f16da047c318811307ca04642ac81c504d200c420f8497047e301419f8c5306c612cc2a281a708d60dc404e80730b0e0d2c02a85fb04ce00b44f7813513fe00c45b6858d18f6107c24b8b7f180a047c1b1834b018e0bfc05d809b0afa19dc0798de5055a009410c8120805b04d44f78b7f023e2db41a589ff0b1a31ec0188c05083e125c2c2863102260f9408c8559067e314c1b184b30a8a0dc42c3846b013a01cc02a81c504d208fc0d385fb04ce35ac063837d005a08646818284802f27bc09a8d6b08d602740398dd713fe163463d8b7f16da047c318811307ca00145f881190ab2071413489f30062107c24b823f096615140d380a50b0a30141a5809b009201542fd820304ca06fc25b86611bca0bc400b89ef0ae60bdc31d8523013a11ac05d850309b21004264861d0bc605640118258802f104420781ed01e635cc0cd83b5002e340a02acd6b083e05b403d8d7f1b0210441e580c7119e070c6828c5300d202bc21f404993de0ef40ef83aa803327bc00d813513fe163463d8b7f16da047c318811307ca04642ac81c504d208fc018841f180a04b462982fb058a0a141b18d6b1bca340c25983cb00aa1a0413d807b014a17ec156400593de))) (q (q (ReplayFast.packedGroup 6 0x62c32e84e90b1a0e3c00b80250052067c0518278802f0d5c29780250052005400389ef0022001416081a1071e067c1ab82dd051606640f883b30f221e5c1298695129a24fc4a8855113f2112401a841701520c0a00ac00705ae00a2003c01b0042001400f8011004a27bc09a80291bae010c63d8007180a083400a8341054e015c02684370ab2093c05280171a0627fc6b5898b017611a404e86e31aaa1aac00c802d004a004435f86ad00821e94174402d869e0144037853d1bca35cc2fd85730672080c1478187008a1a3a00cc01b13de007c0028135004200a4008802500ae010c63d8007180a083400a8341086e156402689ff00a6006405d86e31aaa1aac5bf898b1bae0a9c12780a5083e005c6818d6b06aa07542c5805100de14f46f28d730bf615cc101828f01de07b431183df06f5001e4f7801500a627fc003834d001a0062003c9ff090e001c5f880150086011c0168565006637942b9819105ea129c0c2402d804200244f783ad13fe001c5f881eb017a161c00a804318f6161402784370ab200b4010801f13de00940088005026a015c681864513fe121c02680530462010c63d800717e207ac05e81c5048e12c41a2813d09d2005400b8dd7029e022c23d805500920abc1a38de50ae6064417a84ab030900b60258503007637940198445011a0b54306802d0799012e010804318f6001c5f881eb017a005402784370ab201341d689ff090e130416a8099006637942b98614808f0084012802903d602f463d8559004e11dc5bf82248077121c29280ca8067008400f8005026a00940088d5500a608c40218c7b00ae340c0038bf103d602f40e282470962013400a80171bae014408b8049008e11ec02a4007801227bc00d834513fe04f4274858505360544286817f0312016c4f7801b0ab60d144ff813d02fe14340a8829b0b0e16140038487080602fc01981ad07661aea003c9ef13fe05fc28681510536143c02c8011003627bc4ff85870b0a156c287851f068a04f427485491316062404483ad070a012c00389ef012a008c207803b0ac1001e0cd810104a2129c22e81e903f2001c22086d4800f27bc008801b053627fc286817f02a206b4287851f0b0e014c2c280b10566001c37f80cf01c2086c329405b8376076402d89ef13fe05f202dc34d0806084c044850f0ace066c28284f10aa60364069834908b614a202cc34d030e00cc071404b93de075c2828065012a103c01d401593de27fc1a289f302a214345368015027a05fc32e8301090e02240ed80870ab6012a00ac021008631ec5f98c0500b2005402d8011004a00a416c82d1062e0534104405b86820d3a02cc02103d602f463d8559086e0f6c1464015804200440048005003e04d44f7804d1ad6015c4f980851aaa01bc6b989ff14da161c0298231008631ec6818bf303d602f40e28247096214340a8829b002e16141a28dd70d56093c028853d014a37942fd847f02ba080c32e81ed011215f40f786d1002a0efa021c58d13fd005e4ff8df11be60ef427984f5002e012c021839318f5010e00f8009026a008400880291bae01346b5801713e602146aa8df11be613dc4ba800300a608c45f981eb017a071402b8d03048e12c407380a512e613d460286750b1e10dc2ac804307b609da025c9ef13e605442c2858707ae05fc12f80950046103c033803b8256012a00bc01b0022009401089ef00a60c146f28df11be613d427b823113fe16140268d6b1bae016463d801700a6006200bcb7f015a02ec234809d053e11c460286e3021a01cc087898b0d7e016c0e682b502c202441a7803b0882005a021c029000a04d400f8d55009a37c46f984f712ea000c02b8d031ad601bc6b981ed098a080a00cc02900b209e401280190085015e4ff802e80ab009401481e101bd014e4ff89f9005d013601482fa809706c44f74049804231ec1a78bf1009d011e4f7802116da0baa021c6bf054100a600d89ef005227f44ff86e2808300941688364805327bc05d4019804a00443d585ef003211ec0148198807700841a58005003e002409a89fd1aaa314c0f2813b18f6156414c8129034e0294023835500f2130c6b985fb055a19840f6839b01d100c600f80050696006c01089ef026a27f46aa8129034e163463d8d6b052217ec13382ad05c6197c1f1813d016d00be4f7802f13fa112405d81b8805727bc004831d005500be00d89ef08920e6436a402b80d60172014c011004a262c35f86a901e20a1a013c0210c6202f406b84370ab2163463d402593ee16344ff4021987e00260028008803f001468c401193f600164ff80050b1a27da002c9ef13fe00444f98077000a0d14201400593de0424010820713fe00444f9802900ee054414d85850652161c0158465068a001400f803113de04d40148c3f021200841688c53004a27fc00889f317e607ac2c28085040e16bc2c3802b0ab600bc0128c050b1e009a017c54718f60d3c1a28d6b180a002c10684770ab209a403b8d551a36166400f802f1bca1b2409482ab007612e40c9865d02460514066867703fa340c2fd858b018500ee0178de50756346c6eb8135010a35544fe8129034e029426981bf096e19842fd81fd0a7a048c2268d028063017c113808905da042c30d865d0a62051c206817b046a0fe2002c9ef00520d1400889f3040e) (ReplayFast.packedGroup 4 0x140048029026a004400b89f3010a35545f9800d04620004602820d068a2dfc234809d0b1a11c4360802718f6027c0d182a718a604a40d3800f00520dc2007cd6b005e130c03785fb1ae6099c06a83811bca004c0078338802f0054006800b802227bc0148007004a074c1c785a10332025c05d81b880070d2c010801f000a002409a802900220094602820d086e314c2a3822d0d5608c40058d03094612c41278d6b080207442c68c7b069e01bc29e8d730bf6099c1c080d503da0aec0b98002802b00a413c401393de27cc0ae865c801b27e4017400180520094008834b004200144f783450b1a04f463d84e9001a00040078487075a0dc400c801b040e0b440518013002e0054629813b08f607942ac89f91a0a05c414c84490a1604cc169802b009200f46f281bd0061006e4f7801b00520034000813d005a0b64234838f002a008c01989f9016d008e01489ef001a00641b883ad090e161c2c289f307ae143c01180950a3e0fd200ac9ef000e005405682b1013a055a019c0250022001c0d0852f006a11ec4978032806b00940088029002a001c23d83350aa100ce49f8260805b00a400381a106c100660148007034215d41b08029000e009400882070296024c00bc9ef001227cc2d783d6801b27bc0148025069a003409e80bf068a)) (q (ReplayFast.packedGroup 2 0x6641b586cd000500164f78001068a13a432e84870111000600289ef004a0044007801713e614340a8829b000200dc01c8183074e029a002c00f002e27cc0a88015001a00040148011004a00144f785ef13e6262c1c782830a6616842e18199014e05cc07c829d0572098c0f983d4801f27bc0038021003e) (q (ReplayFast.packedGroup 1 0x400e834513e600fc042850d1aaa000c4f789f300020d1423f801306be0222001cde5000a06cc09e8145030212240038029004a0dc413c838f067e) (ReplayFast.packedGroup 0 0x9ff000200a401789f904f2002a000c00913de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000480000800000000800010000000080000200880000000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000480000800000000800010000000080000200880000000a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000480000800000000800010000000080000200880000000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 87, 91, 101, 123, 156, 175, 211, 231, 234, 250] 0x4000480000800000000800010000000080000200880000000a0000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j7.mp hpred)
