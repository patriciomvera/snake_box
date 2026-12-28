import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec39833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb024a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13623445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xbdd742e6)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12c8a8)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe5dc4250)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a22c448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x121892)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1ea1d439835) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe05b9370)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239464869)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef25c)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x2022043e841) (leaf 0x1388c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x107163) (leaf 0x12a824)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2744a815) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd45a1246)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1622b41882d)) (.fork (leaf 0x1722c454889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x105e04406)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 3 (by decide)),(pinD h 17 0 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10e615266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2444688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x11e80c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5b036)) (.fork (leaf 0x14227c4c821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xf75e725a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13783e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb0d5a2b2)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2744681d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe7dc838e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16a2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd0d9a244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1035ff260)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d639c728e3)) (.fork (leaf 0x10a177) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1e62d459893) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac7186b)) (.fork (leaf 0x12223c46889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615429813) (leaf 0x120810)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18628c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xb8d6a236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x12b826)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd7da8248)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10960b414)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63cc69873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19623c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbfd782ee)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4e01c)) (.fork (leaf 0x1822844f89d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf55e3258)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d639c71863)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xced96242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x4207c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd260)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x104147) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12789e)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f63b47586b)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758723e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12620c09803)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xfc5f13e0)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb6d66234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xeddd4254)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109159) (leaf 0xd5da4346)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10760740c)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 24 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b736c)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23a472869)) (.fork (leaf 0x15a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x79072)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf95eb25a)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe9dcc252)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x15a29416825)) (.fork (leaf 0x1722a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x131832)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1ec3986b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1762dc59833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe45c124e)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcad8e240)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0xba1340e80d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xff5f725e)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d239c638a7)) (.fork (leaf 0x15226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbbd702de)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xf15db256)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd9dac248)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45288d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10a60d418)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b124a)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11d88a)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x14227c4e899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf45e1258)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023846e8d9)) (.fork (leaf 0xfa1d42a835) (leaf 0x11161b434))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe0dba372)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4888f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394628a5)) (.fork (leaf 0x2022043c841) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xb5d64234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xecdd2254)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd55a3246)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20230440841)) (.fork (leaf 0x1d22e454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x106e06262)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdedb624c)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x72064)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf85e925a)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1298a2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd1d9c244)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14227c1081f)) (.fork (leaf 0x1101a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x103e00260)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x114621440))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c678c7)) (.fork (leaf 0x1762dc59893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ba2744d88d) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc024e)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615429843) (leaf 0xc9d8c240)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xfedf625e)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023f4768dd)) (.fork (leaf 0x17e27c4781f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf05d9256)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x151872))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x109e0c416)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19626c45883) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5602c)) (.fork (leaf 0x14227c4e821) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12d82a)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x104a07) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x102dfe260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x202384688a1)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe24e)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x10d18f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x18620c21803)) (.fork (leaf 0x16629c51883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xfcdf23e2)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb7d68236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d53a8)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x124818)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x108e0a264)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1d439835) (leaf 0x110619430))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdfdb836e)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10a169) (leaf 0x12e8ac)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213425845) (leaf 0x11a804)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0xeadce252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x123816)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1622a452889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x105603262)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x115623444))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x128820)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xcbd9031e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1922a444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf25dd256)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722644b889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12589a)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2b44682d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11d80a)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf3de0258)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61cc3585b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0xcd593242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x130830)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023846f8a1)) (.fork (leaf 0xf21d42a835) (leaf 0x11161b268))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe0dba24c)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239454869)) (.fork (leaf 0x19e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xfb5ef3dc)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x2022043c861) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda13425845) (leaf 0xb5563234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c4d897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x10a163) (leaf 0x12a8a4)) (leaf 0x10e1d1)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd4da2246)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d22c454889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x108a0f) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12689c)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c72869)) (.fork (leaf 0x15a2444688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x6a054)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf7de825a)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021fc3d877) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb155b2b4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129822)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2744a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd159b244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1035ff3fc)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b869) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762dc598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17a2744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14224447889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x120890)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x15222414809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12b8a6)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd85a9248)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x109e0c264)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e638c69873)) (.fork (leaf 0x13e2744d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdcdb2362)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15626c45883) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc05792f0)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x4f01e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf5de4258)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e639c718c3)) (.fork (leaf 0x102a03) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcf597242)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13583a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762d459893) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x10d19b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe25bd24e)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc758730c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x14620c11803)) (.fork (leaf 0x15629c51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11b806)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xee5d5254)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd65a5348)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xa213c2684b)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x1328b4)) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c6789f)) (.fork (leaf 0xfa1d439855) (leaf 0x110619268))) (.fork (.fork (leaf 0x109145) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c456831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdfdb824c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x12e82c)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1021fc3785f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb355f2bc)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea5cd252)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa2744c895) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd2d9e33a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xde19c17827)) (.fork (leaf 0x1d22a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x1318b2)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be36c678cb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d638c6586b)) (.fork (leaf 0x16224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xcb58f240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f73ec)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d239c53867)) (.fork (leaf 0x19226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbc5712e0)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xf1ddc256)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1422644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12581a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x20238440861)) (.fork (leaf 0x1da2f45688d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10ae0e264)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdc5b1360)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15623c45883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xbf57723a)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x87)) (.fork (leaf 0x14227c4e891) (leaf 0x149862))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf4de2258)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1d239c728e3)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16625449883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x101dfc260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21dc39867) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x101147) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12781e)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc6d8623e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xfbdf03de)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x12622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63cc758db)) (.fork (leaf 0x1be2844f81f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xed5d3254)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xd5da4246)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xba15426845)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x107607262)) (leaf 0x1be36c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b724c)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x73066)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf8dea25a)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d2394718a5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb255d2b8)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe95cb252)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1622a453889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x103e003fe)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4681d) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe3dc037e)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xca58d240)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0xfedf63ea)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xba56d236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee19c23827) (leaf 0xf0dda256)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xd95ab248)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdd5b3364)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d239c728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5702e)) (.fork (leaf 0x1c22844f899) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d8aa)) (leaf 0x1ea3746a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x10817b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc758e3)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2644a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122894)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x108177) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744d88d) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe2dbe37a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1de3ac718cb)) (.fork (leaf 0x11018f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc8589310)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12222408809)) (.fork (leaf 0x1c629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb8569236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ea1b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeedd63aa)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762b45582b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10960b264)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xea1cc2a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1101b1) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe05b924c)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23a472869)) (.fork (leaf 0x10f18d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfadee25c)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x138840))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xb4561234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xeb5cf252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x123896)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x105e04262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x10915f) (leaf 0x1288a0)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x121812)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x11e23445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12c828)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f63d479873)) (.fork (leaf 0x1b22644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xdb5af24a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x133836)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x262227dc94d1321132e3e484ca89c31ff43fc89a489b30c6c18184d185720aec1d244cb8f9a0eb2264c55f1311131e12383a4885710ac33044c581ee03e41d444c38ed21db41d3446589be1194260c31b131112fe25b84bd85620ab41d244bb93120c9425cc06f018112de124845c896b0adc15a83a489670a6414f83a8896338cc721445788ae31e2257c45718ed12b622b8c748957115c639449d88ae31c21f2c3e51715126e1f28b88891b0f945c3448b87ca2e12244c3e517050fc61f88b7c890f0fc45bd448587e22de2241c3f116ed12061f88b74880f101c5af447f880e2d7223ec40716b511ee2038b5888f3101c5ab447780162d3a23ac44d15ed11ce2268af488e31134579446f889a2bc2236c3f715a910ce2198ac488d710cc5614435886a2ada229c43515690fa6553845307d22a62234c4531529119e4c1849c842b260410a446589c6137c22d44638dc22652230c6f910f91176189830288b7262401d80c088b301244c7445798da0004637417982f2263a21bc84f10a20e9a20acacd159e01fe270807f1325101e5a983b716a90fc65b88b73026f263c09b89910ba2265a1f3cb6113b22d8a1f2cb7f07822e021ebcb3f167a2c444e98b1281a32c9c068400b80162ce459383db0016112c2268b3907ae2b9c57b8b09001611341fb8b3907ae2cec58f8b2116222c4c5828af508ae2b921edcafb13a22bf21ebcb2715ba271c56f400b88b20f942268af908962bac21b8adb08662b2c20a83db07ce0fc420383d70016390471f8a5a8017002c53443d787ae29da203c40715010fc61f88a8e87cf0f9c54f43db87b62aba20ac41515790f96226844b07ee10cc21a8b0d161e2bf457b8ae715d22b7c56b8ac5156e116c1f483e5152e2a645498a8703fa2a1222dcaa7154615a222cc44d08960fdc5918b2516222c4c22a8b0915ee2ba422bcad5159a270c567445596262c4457d89cd15f9114e2298a83075e2a12229c3e5150d113657683b915dd112e1fb843715b10fde225844d07ee0fa41f28aa915562a8c54b8a9915262a1c0fd8a84889b10d455c444b88662b1a21bc437086a105455d443788662b2221acab100062aca219cabf07662b0220ac3db07ee2ab21edc3e707b62a721f3c3f107ce2a321f8c40707e229fa203c407082a38fc71e8a58882b002c533440787ae29d21fbc3db07d22a6a1edc3e707b62a2a1f3c3f107ce29f21f8c3f107ee38f471d8a5687ef002c53243f187ae29ca1f4c3db07ca2a221edc3e707b629ea1f3c3e707d238ec71c8a5487d3002c53143e787ae29c21f2c3db14f20f941f38e371c6a29421f3c00b14bd0f961eb8a6c87b70f6c1f28e391c6e294a1f2c00b14c10f6e53783d7930a29aa005c98114b900260048a0500150f4e0048a0300150f460048a0100150f3e00489ff00150f3600489fb0015001e00489e50015001600289b5000d0f0600289b3000d0ee600289b1000d000e00289af000d000600089ad00050ede00089ab00050ece00089a900050ebe00089a700050eb64c3898313410ea64c28981133d0e9e4c1898713390e964c0898513350e8e4be800a86fb25ec005437b92f2002a1bcc95500150dd64a7800a86df23ec005436b91f2002a1b4c8ef00150d2e416800a869320ac00543479046002a1a2c70f000d0d0e386800686771c2c00343398e12001a193c707000d0c863828006863f1c0c00343158e02001a175c6ff000d0b663698002858f1b4400142c58bca001a144c5e3000d0a1e2ef80068507177400342818bb6001a139c5d9000d09be2eb800684db16bc00142698b56000a129c5a90005090e28380068477141400342398a06001a11bc4ff000d08d627e8006846713ec0034231897e001a117c4bd000d08b625d8006845712e40034229896e001a113c4b5000d08962598006843312c40034217891a000a103c48b0005081624480028407121c0014201890a000a0ffc483000507f6240800283f711fc00141f9800e11f400241f7800e11ec00241f5800e11e400241f3800e11dc00241ef800e11d400241b7800e11cc00241b5800611c400041ab800611bc0004199800611b40004185800611ac0004175800611a400041658006119c000415f80121184005415988ba00220a5c4590011052622a8008828f114c0044145886e00220a1c435001105061a48008827f0d1c004413d8686002209dc23b000904e611c8004824b08dc0024121846a001208fc233000904761188004820f08bc002410584560012080c207000103d6102800081e7080c00040f184020002077c1fd001103860fd800881b707dc00440d783ea0022067c14b000903360a38004817b051400240b78286001205ac1410009024e09f8004812304f4002408f82720012046c1210001022e08f800081130474000408781260012042c0910009020e047800480cf0234002406381160012030c0890009017e043800480b7021400240598106001202bc06300010156030800080a7017c000405180b20012027c0570009013602a8004808f014c0024027809e0012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xa61d7802882ff05fc4c743818702265a1c4c389132d0e1e1c38996870b0e144cb414d878205320bdc17b131d05c60b8898c8f5f05ac4c6405d800601720b3c16713191eb60b6898c82df05bc4c645d3826e261c2e945b1876e16c23d5c86d13291e9e43789948c0b18144c645ff8bfe26323d2c60713191806300898c8f4721c44ca47a187a625da3cfc91113311e7648a89988f1700244bf475d921a266223ec867132911c648b899888bf244c4cc4435921e2662205c40b13310f6e1d984cc8723002422f438b87160e444d1409d88fa02745a38b49167e2cf41eb83db013a2d1c59e8b3f0b190f6e4c480ff164e2cb458b843515f6028c57e409d8eba11c459383db08e22c9c3c5875d013a10d458c8aff08de168c20a846b08a61d5c2348a9113762a4a3c5c471164e1d744c48b13162e027421a43db96222c5c1ed8434813b2bec04e8afc8f1334c43288d328cb31acc32c416982d226323b2c0a7014a0e92282c6f90a091d8e02883a88eaf1d5c552447188e22cc2398c7311c0d1d863988e048ebb11c45994415882a2b422d1c5a315c11d6e46e88ca8e3b37844738de28543337c1508ce08ceb0ecc158871c8ce330543388c168cb734c43e78d328be3305433a8c168bd309dc08f82788b6712f418b83088ac700141d4452f98a61b24628452d8cb62642294c30113960c2a247c9890182272405f44778a461a5a239c8d70e1106060c0898e88db0c1c4f6830088ab1f2c3e389a48193262406489b901890c3e187832d061511364c884f70a51112e1ec81530775101e2f485f1074d0cd6199833507ef13dc2bb43f18b66266216fc2df0f9e264a1f3c5f30bea0e9a1c1c383132d0f961d7848e825b04b4297898c815326442e6866b0cbd002e1f3875b07ca0fc42198b6f080e11cc236800b07ee112c2268b4f167a2d4457d845508ee2bf457d8b3f167a2b3456780a90a5a262223bcad515d211dc57e8b3f15be158a23bcaf715ca2bd45858b1f01a22cd2236c46d160a11dc1eb8b1a88e711dc1eb8473163e2cdc0058b508eb717dc5cc43e7975a2eac3ad8b9b07ce2e723adc43316d6121c24d847f8bee2e5a219c47f0eb611c459b843308e62c823adcb4d08e22cc45938b4b167e275459e447188662c7458d8455086b0fa4580443387d211b458343e988e21d6c3ae8433086a1d5c1f4475d882a2b4a3adc5a315c51d5e55084a915451d3e62f800718c11cfe64d800519391cee654824d19551cd66b588211ad91cce39989951bae236c6ec4733931a375c1e58dd88e63265470184211c011cb671183d31c4911d671580091c5911ce2368b0b08ea168c2258ae688db11cc396841508d91cb62d18ae4882b2b3420a898900f62b3a2fbcb8d0bee2e3a395cc8d0df6323a394c133030e0602020c98f031601040be41db982a076c60b45a395ba13e456f459d967a2cfc2d1859d07591c8e66c8ced19de337c6708cd313e6332a38ec07100c91c3e1d683b907511c363ad89a48e171d0c3a684a50e0e0eb43a989a48e0f1d443834709919628f4462464d93120c74189864d09f91c1e3ab83ac8e0b235c464470386361c02286c50d092a123a380c7170e3a0c0a1c7cdbb071e36f237fc99510da28cc43746fd8f4a264a373c2ab05460ea2372c999121a290c48a46e388422652207c40f13311b864cc893f1086243236ec83b107a0e9a301c60313191086491842113311b562bd867b0da7161c1d646d1898a00d406146cf923e20cc48b46b78d6e07944c646cb877a0efc4d1455d8aba2622358c98d02a62634095818702dd1a2606280cb0d6600e44c64683898a0ea401a80ca8cff1c5438d83a68cfb0d6c1ac83a48cf715ec11985768ccf21a44ca459f80f203022cdc59f0b4226922ccc891111a222c44783ad0b32166c4d246659b76224c6de461b8fc21f8c1d64617901620544d246138c2e184c4d246158c2a186c4d245358f1614d232cc5e70c7e1a6232bc6c30c6e1a7232ac6b30d3119463ef87d90759193e4238845074d193626d89928c7b2f245ef46319412160230fc7c314221ef230ec7af132518363e18a130f8117f64c7818313b605f22f7c881146e22122f2c5bb0b610f3e6f583cf1bd916ae37c893f0b55178e40985068bc3244451889168bbf340c68c45dd9af20f346bd45d79c1a175a2edc9f70821176633289908b4f169c70b45d78b4e38522e8c88d111626922dcc939126226922d9c41313c610222d7c883132d14ce299853d0af90a0e4c6860305061802285c50b099916b62e083ac8b57153c3dc45a9883e103a2d3ce1107a2384a2d2c6410c7e0e9a2a7c7850a9d14e629c85470af915d64af897e8ae71a6c51886a08adf26443be8529128614ac3308273075915b62bb8a150af1157e12183ac8ab718f431d83a68a9b15344c4455593121acc28785568aa717b4465454f8f060e9a0c1c183131d0a1e11c8287075915362ab8a150aa908ee11d83ac8a8724cc49d89a48a771f0452287ba8a6f25a42f6869e8a6b1e241d345318c6e2662297c5c7132913e627c899089c710344cc407d80fa138c4c944c7849e131a295c7b9062a1efa294c9911286196a28fc3b70b7217a42d845158dea1ee2283c7c114721efa282c93f0ed61ee20bec17d131d140e004896111d624e44bf4501909621341d344ff8e3a23943a144fd8ab6) (ReplayFast.packedGroup 6 0x237c46888cc922f0f0c01c8276922b027c050887c922723a43c54911931200cc08980c286eb0dd44d2490f931a17a443887ae822f045c08a89a2921b1a5c510869c920b13ac2c2858291fb1adc34e467b8d821b1c2e845fb8cf615ec11888e08bdf17bc4cb45f98bf617e437f48fb8bd6179c1d3485389d619cc32e4849805a167a1abc85313320d5c424899691f304a447bc135024522064c4809f110123d6094814f024508d611a82390af915d62f3857491e7262426d858509f90ce63d383390ccd23c641a8837074d23be35588ed8bda1a8a475c4eb0cda239e2ec8a1f0cc1133e41a84ce91c3223c44883ac89cb1394266407f80fe262246dc98d031600dc0b54421883e108421a48d98bda235c46748c18492028443444cf8db6133a2cfc98903c2167a45ac6c10d4e15ca455c20f0411222e01680a102a200a2443c999083e069c20748859326107c03882ca91071b0c4c848819312078403680c090ff055434b41ed83da1a7243ec35506a60e920b3c16713ba05a243dc17110e3061c0c583a8884310844ca486f83ca195a239c5ed08e521b64c681e1025205a2435c999123e20e421a4869805e057401448418a3a0f6a12cc25904b60e9241fc83f10820e9a433c83f0fd31bc43ef47579b3236b2255cd8d1ac212aa3a7cd371a951cfe6868d268e773434690473399ca33ea398ccbb199d1cb665d8cd48a5f14bc39d472b983630ba387cc1b186917562ea8c048e1b2fbc602470b97de302a244c48917bd0f8e1f18bba8daf2e845dd46d187c62ed2367cba117691276241874f19cd120e235873f19a111ae367846b0906127464146cf8e5632f2235c6cf08d61d5c62346cf8c5e1ccc618462f8bee1cb460e45f78baa1c3460345d58baa1c2c5f845d589121b5c5f0448988f217dc5e5447987c612245db43e3890211e45d1433d803a006c4c4809b0da10aae40e833c85470aac3aa875f05461c3a1a0c9710ba90cfe1a0833e85d30d04174421b8682086a08dc34102350d861f1836087d30fa43f4445387d22cb422986cf168912061f484810c5e2cba1e7c3cf0e611f8e3f1873090cb36e46e448639b6e372242fcdb91b8d21466db8dc6909f36546d3484d9b2a3692425cd57095d21166968d44905f34bc6a1482d9a5a350a415cd031a3520a66828d18904f336c678482599ba33c2411ccdb19e5208666e8cf2902b123466344579876115a405cc3d08ad20266088c269003304c61447f597ce2fea3f6cbe917f9002e0058bd68fd7002c5ea47e9965a12021f4c7e907d22c0a3f4caff163111d670d84748937386423a44879c36387a23fce191c3d027604e8bbe88d302745de400b813a002c5e0443388d22e9204ec7e908fe126c243809d08662db23f4c46917511f962348ba688eb387423a45a79c1e169a398cdfd0e611d866fc8760879f37541e747e39ba60f3a2d1cdd10b451cd66e785a2895f35a425744ad9ace12b22eecd650bba1cd46b945dd8bba36023a7cccd0e7f1cac65c448d99161232245cc890915121664284848e773204241472b893a1cec39f8c7f0e56324239fc73f193d1cee39d8cac88af313c22b447b989a11ea237cc4908dd14be622846a893b1d5c24e874f188614bc62a474f8e9e318a3abcc2d0e673064396cc030e1b2fb4385cbdd0daf2f1c2fbcbb3091311e45cf44819686114a23cc6cf0bee12242408b65168211e22fbc5f717211b3e595862f95fe2c5220aca93082912c6548841488eb12c423a872d1c5111d623a8e30896312c4317872d1c4d18be23a8e2e879f0f3c6f487331bbd0f3e1e78df28b47168c6f387331bb9168e1e78df0895f12bc39a8d76895f17746c244ad895a1cd46ba44ad8bba360a255c4ab0e6a35c2255c5dd1afd123624684ab0e563262255c73f194d123639d8cb48917122c246872b192d123639f8ca489171cec6594485890a122c3958c9489171cfc65144858e7632c2241c483090a1cac64944858e7e3282241c73b195d115e22b84830a5e3172241c74f18d511ee257847b0a5e316a23dc74f18d111be256846f0a5e3162237c74f18cd11ae255846b0a5e315a235c74f18c911a6234848d013a2da424244698bee2e52229c4530916120c23d8b6688a717dc5c9441588de168c20a846b08a611a43ab4499893200ec4c44607908216f431785b08bcb357418e8d5a8b8f19a4336866f0cd61c2c37683ad094a1d1c383870c8a1b101c33f83a7094e1432267c0010e261bcc36b44cd8766133c26644d78766135c2664065876601b4032459b931a235c2e386068b330ebc2864575876e17922acc6cf1331142e445888d0b361662004c0090ae910461d9850a82db26242ac8a0d099105ae4c6816b13ae05b2206c999082227e42064095877202523f0c4111331102620489988827104c4cc437f86fe265a331c6631321197e32f89908cc319844c8465d8cba2642366c0070d991826304898c85970b2c4c947df80021b5a3edc86b13291f4e43f89968f8b221c4cb43d187a22562388c0050e211ed643e899688a322144cb43d387a61142062c0c51311155e2ab89888a130ee428447a98f52264a281c8150a0508260008208879b0f344174123876e048a166c2cd13250b3e167899285a70b4c4c942d185a2264a3d9c3b300c902fe05f8988818303044c440c381862622063c0c71311))) (q (ReplayFast.packedGroup 6 0x21264c48317131202844244a93932a17043334a919322270c139823a951f1dec3bf83a687171dfc15ac4f507b508f615a820f047a26d205dc0fb01fa0e2c26240b9817202ec2f484c4951b30945ff8c0893cf114c33c83ac8f7b0e544d1455f84f6279c13c41a384e619842af87bc809b013402880be833f067c0d189a2812f025c04c83a4951734fc6e18d531b6612b4544ca3f1b412a1e4c6815714e12a1648f8a729507279c1674a81932e0f541bf4a7f932e0f541c34397872e224c4cb4a7d8a4e14941d348f782b623da50dc527143529ee096847c94f320443dc4a778c6e29d64a1891894e7264c1928079059d286e0c2816514351f6e361852c80ff1f6c4ca407b80f601fa538c98d078605a2537c8a300060ea250dc6ab11f61a623edc7db14361e8a536c637128224620b4c03902d129ae01a89c094d31bd43ef4a679242246237bc6f50ded26fe4c7817f137e0602532c12903c20712531ca5f07511bde37b837e94c307a40e24a5f854e0c9401a827894bb20cc49f891882fb1b240be4a5b859e0b4c038820f074929666658ceb196e1cc252bc039078e09da52ac31705662552529c9410eb9283e060806101851b4e2c286d293f715ec507857e816f071405b81c893a3084413f495d81f603f44d14131824e04c40914887931a171446b860088272664209835b110e19f2209c999083e1f8420981a50969221e25a888692b30f5c24089d1164d219620f82ca9097263c099818702fd1ea6222869e8e3b026c4c4851b0d4118764c9861d0f5112c64ca84b11b6a21944fd895888671c745d8898f131a2e740c7843317722f323f2c4b112b117962f2884a895725742f284aa8bbb17942ee452f8e3a1f92235c9790a5d105638e8979082a11ac66a448592f21212317c71d082a18bc61a448b92f2122a40ac979102911a638e846894a31c7421943e3882a1c741f1409d8e3a0272241c71d12f2105424145d58e3a10542ea45f78e3a10542fb449d882a1c744bc849d19f51b4620a871d0da1293e20a871d0c5e30ba244c71d082a122223cc71d082a11e2240c71d082a12021ebc71d082a0f5a3fac00b0fe91fb600587ec8fc712c43f143cf89620f3a2d1c4b10b451cd62588734909f2574427484d92ba2132256c5e5095912be2f28d59095d290e4ae8d90947f25746c94a378a26145c1d34a3191a223544d249b7932e0eb447086ed0b5d031e06389b7018928ae3bb8779074d289e1ea813502f124ee48f893a8c1304841d44603931a182450d86028547337c1518ce09447262418d802f0181285660a81d9182d284631b8536941b0a7c01a827c9417091412583a4940f266431b89430eb9281627787bc94072cfc2c68b3c9403042c08486ca93ff18dc32b86c314421a5a3f5c83f0fd60e9a4fdcdc31b8a19946d58dae8d77263424a86bb0c0127de6dd88a31b7927d620a871d1762122214dc29b053a268a4f7c8110fed27064c480c31382031a250c4a109260f922cfc98900720c942cf49d58b4e1d842eb89d493d3111434b49e587ce230a4efc44512d226624e9c8930732265a3f5c995123e1b6c333400b8e3a1fac4ef8baf13b2274c00549df88d2002a4ecc18f173525766c383571b111c765b0812d16c512c638e899712ba263a20ac9d9082a126425849d9931a12c401e841493ab388423a49d388660272451c8a311420eb21f0c3e107aa23324e8cb3f01fe2cf2175c33b05d61eea4e6c3a70c9e173c28f4939927226424e5c967107224624e4c943129a104a016c02d0051271e113822f0af107f60fe81fb0aed270e2be82250aed0d1618f8344937726644a18982929f2644275894e937316242c589a48c3b283430e46d5875a129436a403f8b0a13ac2be402b805600fc014493d87aa0eea208c4f10821002649e800891131be444449b5844208224d9c4a50ad926c601880288adb13dc2b649738de60e9a49dc8330f3d1f0e49d8008846f1ee44b987c3046e0eb24d7c4f70f71066e5e1819b1789114e60a8677182d0fa65d886ce87af0fa41eb8452935b01d443849ab997e334a4d4cbc30c222f124d3cdbb114636f2023c0c5008e03020c7cbc3031e2f12121c24313210e0e4cb838313d20e1a2dfc98d0b7e18443d249a18f9a13b43df49019b3a36ba47fc90111fe23124cfc47f0935267640f880f1349266e5f58bf28cf3305433c8c168c3734c430d8d329317043c1d442738cc209cc296400991d200224c3c3e1131d1d1e3a38a350e91090e27787bf048619824c2c7c3046e1ee24c1c45f149e1e7a4bec66912f901f603e84df0181260659f8b3d12ff043408983a892fb19bc4d2497b9a5234fa4bccc7b042631f24bbc0491115088e111820892eb08ac10c857892e71bac3e1833b0e9924c6498897189961efa498ca1309de24c24b7c317060508b6300822d0f4925966d089619b66370a4afc6f911ca1d3216fc2df075125766f083e11bc525663f187350b4e1d8423f85d7093508c611482310af10a4e14782930a51255e33683ac92ab0c1c4f7830292a72fcc604495189aa0f6a1a2c3450f8108ee27b87bf0a5608ec2be494f8cda19824a5c6eb075924e633684ef0cc124c626583ad0dd61f0a496c58509da15f2494c41f081523ae27983da8c9b23ac4c844c189820c6c2c2864c88c7027c05083a48427118c10989929247) (q (ReplayFast.packedGroup 6 0x25b428c89ee922f143c40d892d0da9127618d891689072d645b28afb09061ccc5b4849c93ab2d9c1e789d483972634095816f019a072a441c8830d2d2dd659683b911452dce00389a296e330845f5870c96df235c2f688c482d30f2c46b816913192db648f807913251dce4cc877310d507460e889a28e1f1c3c2374b6b825a23da4f5c9eb04e923be361862111dd17f6013804f0bf92a66042805115312da63a78cca96cf38240f48e0a96cb33d45b28cf50ede33da5b2c993056633da3f6cb5917ca1fb25b1cc0f15192d864cc896910861e725afc1d903aa0ea25aec4450d312d6e0aa898e96b32f645ed86398c7226425abc31b16912d5601b829f0abd1c665448db28e271c4c38c83a696a7265444787a296a31cac23549f1861227c41834b4f825605ca5a6cb3f167a165c2ca89a496970ccc04d830496930ccc04d8308968f0e9c54787de968b0af41804a9b8f0e1df43b58a9b06112bf657d8b27140611e2240cafb0902256257dcafb01462bf251cc6bd19ad18ae314862b074d073e25981cf053512062408a028a77207427b853a8b6317cc2d844518b5e28e42284b43825a199a5a0c15b02ba134259dc5c10dfd2ce666f86e719c10b4e2378c1f186509ee147828d04f5019e165806705a511be587846e88d72c3c235447b961e11ea405cb0f1015115e587845689072c3c241449d961e127259bc91b13712a762888a9c966b0c944c94b3390862394466465992d21962380c2af06261c024d6c0a7008a00a220dc2d3059e08444d64417882e106c0c643d388360f4a4b2c5cf026e2a044c74829997e336439188211a0220a468a882d1a522b0c69f885115b625943f24b31907a2b2a4cdcc23151a19c44cd4b2f907a11ca596c39713a60ea2595c94909ea2bc2594c3c50dfd18665e1861917891f2637587c90c192c9666f875f19c12ab66cb8d9c94df274c5374a47845a2ab43d2441d883a0f4a3e9c9970f6a291c3e94a5d923e2972591c6a70d6a2692590c005075929be1cb8a6e963f018455d4b1d80e6032a049c093071128ae4c987c914552c6e00b801109a113a627484cc9633262407b8aba815f173c2d840ad815e02b413e439f930e0e7c4654b1793321e1c3ae43cb8796265446b898c962b25a450b4b0f9882079461f409d813a2ec45dc4987930e23944cb4b0d88862c2e157896e96131b8c48f82ce960f16442c983ac88431084582c83913292c0e37884a7074d2c0627b89c2897326241d284630971087610e820895ff2634355888695f326241928039091d2bde28e8521074d06360c6818913452bd641c85a512312bce26983da95e31ee452087ba95df1fc4126830295db34a46d98d3f15b62a224e2c23f13892bae361850f0af923b64b486c30a1e23b2574c96907ce1b0c56ac50f0d45290e3c18514947f196c69d46138c26180a01ec03d07c928be03c81c494571b7c30e4407830a101a4e2c313061525e651589f290f3206c2b64407880e166243bcc1503aa305a168c99305a227141694471923e11c2400c6c30d2d0df64008bff18190dd61be837490a715cc34d8445133111c64cc8435145e11c2427c51d0a4210da33dc0a30d3117ee33d85fa909b21dc4c885d111c221e442945e58bca213a257c4af109d1216257884c88df11bc242446988d22f4204ec09d17a5213e51f884e8bbb28fc6d1448d8bba34dc6a8448b891625e42468cc8929b122c66246bd8916330a2eec5dd148512b66aa84ac83d325344c841e583ca26340f486bd13111ba600a8ad48db31ba436c49f3835627ca3f5c7eb13292b260d58ac894eb1dac53a446188c2265a539c6e314e52a163718a84944f056c51348678f06219a47cc62b09aa2102434c14f11f1093e1278868957f011455f423d86a608f23decdbb1b7a0e3c3de48f786a223da3e1c8190f85133e3b884ce842b084c10a46d78a5e1b5a562c62515892b9e390871f074d2b9649f8470924b249422f4ae39286117a570c9990cfa102a56fc91f13312b761a68996927726643b5893f12752b6e6a984ac95b31db4279850695af0f241e94ad590fa26d2569c839123e11c2563c76b158d2b4624c8276959f1dac4cc4acd931a12544434acb8b7a16c2564c1850ed21bd44f9498393062662563c43714eb24943138a748a37146c1d3449189220f92562c4d507152736199830c8a3706640ba86231399028e051851b13112b0e2f2884c958332dc65f4abf8132054401642a5854a0aa44d14abd88f2122431e818f175d0b96172865b1325017e3ff899280b3016402f81c89577262403980c895731c4c38c8aae956f20c447288d8956b34ec559ca431a9e1772558c6b3154d06765e1819d1789020e033808703910186030808303912abe31a8633074d2ab614483ac85cb34c41728d329557008400f89811312280a554c92b0f411ade35b8aa78d3628b434c42a999be0aa467046d991e21b643ef49f38dba1b6c3ef42a599c20a9466f474f99be27cc67044ab8e9e12aa552c9a905452a8e38f83e695431afc354869c953f17cc42388c2953b205c3ff87f689ff1be427f416f931a05c44de816e95370c4c4c94a178d2e285c34f446191ca1182063c0c713112a6609c83a8952f26445ff86711812307a4acc989162625624b2ca3f12c91ca6394898e952b262401c81e1017d04761bf811d070d) (ReplayFast.packedGroup 6 0x12442f787b10996136c2778509100a19cc4d24807900e2aa24eac9971292275263bcd0718ed293e0a8814f074911ae527846a96af08fc18d8b5713f22d2a640c8c318ff2b241f34b7782a22dda63ec6b90d5217424eacbab0f69169633285a51b8637dc4ea4c7b92da1c5c461428f851e0a3418d89bc92f325a44bc8a5c98f318843514c779b2e20a263ac2af18b11ec626588e109b61ec2639cd1d1a49317e26588e118be0eb22d2c5a514b92a2e68e8a8a98e304b40e2445d855e1172317c62f08dd313e3108c4e98df23843e24b7f8df22dfa631c9871186318c126827698db13dc4cb8949007e15f44e188e108a21f142e686ef0da531ae10183a68447088c5784c698c7a1c2a2f1c1f50bc5319e1578d06971b0abc4e247ff8ffe14445c64c65960e2702631c3cb073e3186418899498bf1bbc36f871098bb10cc5c34b8b99d62e2a614c50f0d8630a262dc52515cd316618983089363282c4d84c5791461e9a081cb3f02062cf2603cb3f167a301c4c04c558c422002629c6ad146e2d72400caf7100131460c5805c989b313434e4c4f8d5a30a4626ca250d412bce57983a694db25a45364c4b8ce23002311c62308d531260028b06957b07940b749b7962226245ce898d164e280c55e47df90621f7c60241f383f207cc0fb89b680a7014c0604c0591963014609447792da1c5c60941df8d8611da0c4c18903bd1cae2ee8db28c472fec39540998c4602623a9ccdf19c22c943a94557894a27ea115c22b0aad300e4c78bb1031e17da52ccb9d131a263c5d8818f18051d3e5c5874f14b1311e6098994988b1b0c621c0a30d2d310620083ef038930fe0518696987b1af44144c3b87820ea261ac1d5029905c60198170896334fc6888adb1a4a12bc55a84b0985b262401c831b185a306a618cc3708f530be6dd8b2d1b7930b64408a0a98531884356869c8c631b543698630883b10ec18c841c984f1044612c3e7183b2abc3618a16983700e45e5417782ee06c40b84c1987ce1b744654bcd979a2e1a609c8c71492230a582c3cb160a232a608c29913a111c64cc883908e1302e6748b8a980f0f0458344e789ce1332602c24d07962f2a601c6cf0c792c560d281a70749104631a84108f5b232451288cc84c318dc58a425f931a337c151825f04c2061c3d64a8b90a234a454549d7838e275c0e44bfd8c7a2fd23efc5f30fbe0f9a5fdc63d0e192e462758b9097e333046694bef99d22e2c6884bed8792268a5f4cb8f000a279a5f3c12b09652f965fa8b7095172a2c3f24bdd951237dc5ee4b7197fe2a5c6048b7097c7349455a4be1923e24625efcc3308dd01a603487b297bb36cc6e189d58e6a275220ec1e3083926f613f89bd04f925864288a8912c21f92565cdbb16ea36f2556caad07aa263a127c969107223620efc1df0f5d02662e78aca808b011404c824e97b72bdc1d384a707c90cae41889690655262e084898a8b972afc26845b58b6a172c2d84aad9322265c37c8aac8657247c53641e783ce0cac20e4bd997a21cea5ebc6390d2d2f561d388f989e623e25e9c4190fc12f4639887328bc706dc26584ed0bc52f2e18d827697931b7c4394b7f8cfe2dfa3b0cd1d0cb61d823efc67f0fbd2f1e40d84f70af92f0624b858702d9143628683a691db18dc476450d875e14325dfc81d102614a25dec6d302d928163e68a04975718d45d54935926a26925ddc96d0bda1a625dbc83111b12ed637187e09767287c5ca422b845613f25d7c517146e130c5d24b6596ca265a5d6c67f0fd12eae27a8af297531d9c4984ba78c6618d433f8aaf0dba2e923f4c6db10761fa25d2c6db0fd12e8e2d189d48ec320b43b08ac310a12e8609b812d02452e4e5c9899707aa263a5cfc08507512e660d28b6694bb1dac52e4b97903e1e2a0c1c4a9030527be3b389ee972b07cc0fb85ee8dab00fc36a4761999633043918cd3170a296468a8760972719b44c846178c2e1fda269c1ef03ea17ba208c4d308212d4e4ca86df16a51f7e36d86f30fbd25e631f86410cfe169437989788397079435981ca972307dc0fa86d30b02282401f4b8f982a2d7c60b4b8d95ce1bb640987f68923128c1f38491074d17be4cb88e10f8a17bc37685cd07591d866948b8b1a7e34443b04b678252048a5b2c94908c12d662e685ee925326641578928961f0ee41d64a9d8e2e2a723dac9970f6a0e9a57dc74914121d323a9c755075919b637c8aac8cd719b4335897d0ea60eb2556c81b133f13dc4a48af08ec3349456d8d3b15122acc6d98d9d1b8636bc1e78dbf0b4e168c4cf85d78ec2175a4accafb12b120a65b28b67105112c65b385dd155a12c255ecb5915f62af24facb5915f627d23f2cb670fc91cce5b28732882b2d6457d8b0f082918be57d8b590c5d20ae5b2882a8bbf2d942ef43e395f60f8a2eacafb16b217522fbcafb16b217da368cafb0da1293e57d8b59149d122657d8b59091111e657d847887af2bec1eb463d96b218f23facb590fe9002e5ac800b17ce2ff22d3cb670b4d175e5b385d697172d9467f4b8996b22f925c3cb5917c52e165b28d0093df1c5c4f74b838d861b4c5c0c6310af91ed632785cf0f692dfe40d84a70e852df64cb894910621be43e24b7b911613422b0c50f0da615825bcc303139e0c2a4abc66b12ad2dde01889ac86031d9418049ef8ffe)))) (q (q (ReplayFast.packedGroup 6 0xd946d58d971b7625b44b4850f0d86351c6fb85a91a0e177c6158c4f17be0f343b04b95996e2e74528809d1622120436b898913b62bf457a8bf9136e2fd46078a8d17ca11ec35e84f700160df440a881b0b92196c6e5804d12da25a428786c31a8e37dc49489c31722341c6cb8d1d0cda27dc6d5882918562f7a582cd1d0f9220a44f3870e93b71724147804d13b626446e583651b76365c1b68dab13fa25b44b48df71a3a16a46838c2b1a8e26345ce8b1109021b5c65b865b14a202740058bff131e063c5e68bf906fa30342d3899b18621af44148bdf14b22f924edc5c9051e372c0268d9712d224a46838d1d1bee25b46a38b9d1622120436b8cb70cb6294404e800b131a2ffc4c78a59031e21a45bb8bcd09a230ac5fc8bf517ca10241be8c0d151a11ec5ef836706e6169c4ed45a9855e16a24edc6bd1b7636ac4144947851e0f7c4c744b199ae33b4415882d0961172e04d85cb0605244e27d8a90908300e418d80c08b93172448f883914ee26422e4c991130e17244c68039122605944a3828f009a2e9c27a83b3131a21045ad898f13b62c1405089151732118c2688a0b166121064c681e1063600e462280c100f62102598c20906e20fc2582c98d03c20c6c01c80c100f6210252bc41f00f207224a3c98d0b9200e44c38913174a2642489cbab029118c62138bd28b93172448f883914ee26421cfc707073d17264c48913130e264440d850f174a2e5436184f70f9219fc31885b7907a18cc2db85c90b61244e4898989130e2cc44c84913851e244c1a983550eca0d946dd8d9706da36ac6fb8cb7173a2c4424086d71312196c4c38dcb009a294404e800b131a2fac5fb837d1856169c4c78a59031e26445e689ef172a1c045f98be51a8e341c6078a8d08f62f7c68e8c3c9227244c4c4898716622642489c991196e2634026828f18562e74528809d00162fac5fb837d0b4e34744c489ef1a8e37dc58884810dae196c4c38dcb174a2e544c78a59049a19fc0c78b77076e2f342688bf317ca0fc45bc8c0f151a11ec5ef836706e60c4c35e8dbb1b5631da258ccd316e2302c69484b0809b0eac02647579b2e1d5a3e9c99712921be43e945a19a5634fa26bc947172d06865e181a117890f365f58bff08d50e7e2d083cc85b3251c48941499826301438d86dc809b26445d6898902920a3c4c7898d132a2eac18d89f913b62d6c2fa81e100722e9c27a82d905f6026c48a80a309a626f440d8b9909ae1a0423180bf009a15f43e4821d021a30ec58342d993120c6c4c681e10072030403d8840829326444c38445188e052462286350c6619fa0a4c987131a11141478c47049a2eb44c489950072052421d831b1836295c4e08b05073e0d5c16c883d17962ebc31c88008f831f343e04bcb92ba045c36184f715ee20042c08bc1840a2aba5d7c427083210325d6c995175a2eac5d28990975b26444c38445188e1c6c38a8c26839f073c0e6829a975717cc5d683e69663188426f86ad174a26544978b950e2a19fc1f3864b8b7a2cc450b864b0c912e962898baa972b311c2f987e907ce28dc5d541db8f9e0b520e8cc15182e076c0e84a6f9b7629bc6de4b899286272a5c2c4d108d926d615c89b491db0eb42658508850f0a1c37f44918a2e0594248441b93260c9420d4883814618e4441480b8d6623b22dac8470c5216d236cc18503561b62245c80b0915115e22b848a902b202c40a45a788ae2052243c5a7090d11fe2d3847e90572e144154b87970a345a5b8cb851a2911a62348b88813b02745c4447b987211ea57acbcf170d289e4b48af493e717b45eb468983ca1a224eacbc1131126063b48ba4880f05942034837830a27ca374c0110dd10d7e1ab835e86bb0d5c1ae4099906e026220ec3c9083911462288996873f0f2c1cf4959944e263a3f6c633106e173c2ba47df941613623edc5cf08dd1ec60d3806d0389169659f8b3d189226022acc2af062e2552269c6c3189911be4c884f70fb510ce69f8d1d1a510a3e4cb828f10622652147c997051e266449f89690ab22652147c28f12da134c61589691bee11143d8895914b226340518433170e167c6838997132a19946cb8cb7173a294404e8b8917f22fd45b18c3708f61af46a387ed06fa202c40a8da90cb6372c68e882908de2dc4619428f996e2e74528809d0fda2e242198b8717f20df43d8895914b22fd45b1880b102a134c4c6899713aa00e44c3828f0636318c6158c3708f61af46658cd7104217d40518da90cb6372c2cf89951b2e341c33287df0bbe06ac2928d4717ca30cc2378cbf0e462e1468a882f158621442d28db315122b6c69f8d1d1a511ec626987b1132a2ebc273899096ef092c5bb49d589a626243d8899109ce2ebc4ca47b18a2619fc4c884e7932e173c5b244d38f62263c4c38991132a26340f0831b0072265c4a48b65172a17342e784d30e362e9c4cb86f90e361c5433f89d509ea139c26b83ad091e206c4a844d3932a263401c89970f5a0f2c5e5888d141630b41d984d312c61f7a4a8c6c3138522364c6814f10d9216e27a89508f631ec44ca4859814a01a604080688f6326244cb89870f6226244cb86f9130e1c6c38a89d513211ec63d889870f5a258c26989908f6332045d5899089a72354468899715921be44a48b6516fa2eac4ea84d30b9e223442c885b0a16) (q (ReplayFast.packedGroup 6 0x36cc5448adb1a7e3474694437384a6199a13dc99112921f6a028c051132900f65c980310796261c4c787ad007a0f7c4cb8831132900f64c38b9300620f2c3d6865b1b9630dc4c6898f031e2ffc5ce8a51013a002c13d82bd0ed61d9c3b68d47132a365c41886dd132e0ebc68e8c2b007a261c5c9803107961eb44ca8831132e30dc13d876b131e26343b389910ed21db43918c82807b2c4424089db0dae2f345fc803d181a0df45468c31091632dc35e836517be29645f2427b986e01444ca403d94b22fd2018c987131e2644624803107be0d9c4ca8b93131e00c41ef898718921da43b683e7131a1ddc4c889891826258c4ad852d132e252441887690eda0f9c4c48987184e139c13d84910aba00f21b3c71b184d00c668e8c490ece351c3b58df70cb626544c6898f031e2e743bb8b1109021b5c5e6899117fe294404e8bf9181a266c005837d131230dc15e8b931b96261c6658367049a1c6c65b8c27102a1edc23d86bd19ae20846158bdf197e0dcc4ed8b77006209dc361831310f2341c3928ce109610dce6cb836486cf34744c38c490ed22e4c3b683e70ece351c3b5865b132a26344c7818f173a1ddc58884810dae2f344c88bff14a202745fc8c0d1336002c1be8989186e0af46e58c1312c6256c65b88150ce60d9c3d688d1185630c435e83730eee2624287437386e62ddc4ed8d9706ca2f7c52c8be486e729044c88c850d8613dc40d8633178e2e444e189b9126e09cc1b947b794b22f921b9c94b0f750d961b68d0706ca36ac6658cd7104237dc65f882906e636ec6de89a713a60a8a1b3c98d031e2e7436b8bcd14a202745fc8c0d1336002c1be88151bee0d5c41886dd07e236ac1d7836713b630ac6dd836d1862365c68386bd10522f7c52c8be48ce7256c4b1876d0ed226244c88997184e1f4c5be868f0a5a20c44a486f902ea12442e6850b11c2157427784db0e8623b440686730ba115764c48997187a2df42f781fb0a16136c0b6855d100a31f2349c1ef0b862c12347c997106207ca296c991132e252428b8a370d261a3c3da85cf0f6e14b23bbc995186e31245c98987131e26346258c6318ce1ddc391898d1892306c12287690eda0f9c63389910d8613dc40d8c81190a0edc60d8a0b063600e40f08c2d00da2bac2c680ca990f143c6274c858eda1da463b84c299070f9c41e8c770db9320640d80a308c615dc1db84a7098531de36185c898cf093460d4c639322265c3364c4b8ee21dd4619c3e708ed239e01c831b01851de647389908eef1de43bb83e71865312661b80511329311e27b8660958f25a45634c3d932e1f4c2e784c298771b0c36a4c3981060ea261bc9990ed611c64cc8969132211c44ca4b61933218dc4a08b609867242c48488c2984f265c3b4876d12921be43da4c0599da20aa5ebcb510ce20f322adc55b04d211325e0c18702dd1d461638bc08cd71d443354bd386362de25e7c00512ad26d627b87be8ec312f43b0425184a226d2243c9e700062e3a23ac48708e92f2e40d8c6c9767011426c4a1389e215da387c70f189618ba256cd3b0959273604d89cc87a7253466b41eb83d60f4a1a3c3470aed176650985d8955b149436e4051955a01425d6c5270a4a29f44788b958db629a224ec24909392c1631089570c91126e371891f081511fe23f849a83e7265c5d981f28e472ddc4ed8722952f2a5c5ef4913967e2c1c59e45c989ee206c0fe8bda8a131374277850886e737dc2588d0706db24a44fe85a886cb0dcc1b68408851f27f42054177847e2732028c99100a217244b48365051e01340bb80a113b505de02685c9051e01444b481770496276a0bbc98d06ca2c1402685c9131e01444b48a2500720a3c0f089db172a288c0a88177111501464c88b05051e263c40d86c309ee17244b48365009a263402880a3014224542bb8869094e13445d38913081101464c6828f0b9225a46cb836503c232dc5ce8a51013a002c5828b2707ae1b5c4c7818f179a2fe41be8bff181a266c40a8df7144a25b418d80390cb6372c0268a5917ca11ec35e8b951102167c4e08a0f1a0e01441258bad141501464c68d47196e26f40288d1d0cda30bc6d5882918562f7a5d6c87d10d12e5640d86c309ee143c43c8aeb094e15245d386a09663222c26c498190762602582cb05009a17244c68969051e263c5bb89da960b01342e4896d06ca26341478723131d1cce1eb86ce8e471c8c1aa88688e472ddc0f0809b063600e42e584d1060e282c036806501aa032a2eacced16e10d961b2899088a7347439d43658b9225a46fb896d1a8e0d9431c8b9d1622120436b8989196e196c1478dcb009a294404e800b131a263c1ef818f19962f345fc837d13c630ac5ff89db0b4e30345bb899b164e26dc6188a03103613dc28786c317ca2ec435e89c3125a313c5ef85d519ae27dc5f583cd197e1c8c4108d970e62334c4158b8b170e20bc5618b0506da36ac42887e51b8636cc5448adb1a7e34ac68987330906114c3a94b0589ee206c4e18df70cb619b45488dab1392319c58249db834e21f40d381a514160e942688b30928f0abc3b0c31316f10d964c8898d13b626244a3898f031e2c444db8b9d09021b5c57e8af517ea280c5938bb1051e32dc528809d00162fe41be8c0f151a205466585c9009a2f9423d86bd19ae20845ca89fd06da) (ReplayFast.packedGroup 6 0x23dc091813708a1166e4c8894911c2213450244fd932e23dc09a812d0b362ca4116828916ea132c1c283870df61eda23ec4f70d8617b433689c3132e11f447b813509fa268235dc3b701462bdc18288371592207437d899711ee04d409686f7070a2ca411684fb1342228a0ecc997070a0e1c2d683eb085210ac02c8a0100e6020c0ec80948c07264427b86c3132a19b44e18a91132e13ec47b8135025a29fc5ba8b288b5b04c410f83a88acf2d5c4ed89908a9b143c58944fd89f620a21bdc99511c21e9c5a985ac857f0afc4c8431f8d760e9a13fc29b0d9609fa15fc8b909ee1b0c12a8471077e0af41f884fb0ed2265446b85ed063e2d5c1998b7913122d1418e86b30a1e1c7415f8aaf093612540b682830a9a159c4e98791148e2bc218fc6c304aa11c41df82bd07e213ec3b68769132a235c2f689db13121acc28782bf09360c7c36f87910f1a13f447986d30b82287a18fc9890a1e1acc27b899500fe199c54985bb074e12540b6860313a616242c5836b063e226c578837b12b62692111c52909b220741118462948f0c7c03f4a1f948e1e9a4edc4f708e20fc427d8255063614a4181881d01462bc439e811e81af04d44ac80d702fd274e4c486b3177915e62bf8a190af126e63598982936f1acc56a49b3933218dc5714983946e1a620cac195075125d644f88991645042e0858111075124963b283088327266431689248323064c0c889a29297118c184490595a62662476c0bd038504164c8810513321dac4a18105133218dc4ca891f130515ce359850f0ae521a637d83848fcb0ea42598043052d0c36231831b06191f6e2928ac487a30f444d2467389862f520aec15d0ce51ea609b817883af1aac3d441d383ae074c1d447cd869a18c2393c1a510d10fa61f489d917991b664c484c51382126401a8601075201cc344461d81aa1a222d7c96d0fb516660d38064843710a421386ca820b264430e821b057a04144c484110d86110c4ca88d704aa143c35989d50b5e084c1a685ed057e0efc2cc86dd103613dc2b2847c8c3b19b44cb45c98b92132c1d789950a0e2b6427688e118be1bfc2dd83a70e4e29a22e4c9950b8222443d54599875e12542688b6b0c0115963e689050e7a183223ec995068a01fc37f86e30b8210341d681e90a550d161a283ad0b82291a1cec9890a1e1acc36c88fb074e12542cc856502d90e6e4b68ae70fed086e4c8821b069a19b44cb42bf8c72313210dc5af08860fc44ca88d7020a262428786b313aa084c2f681e913221b0c27b8215057e126c10d84cb0c3a1da440d84f715e21b0c4c4850f0d66084c350869b155e12540b686d3063e22e403f421b88fa265210ac6390d4104961988304820b206c1ec85c9132e0d34082844304aa1f945a083bb057a0ae4157899511ae17b44c884f70d8616bc109855d16ae0efc1de84d1034a04d447b8131175e04b4411882909f62bc43df86fb09960e1416281250736085410d839c905326543f08a8114fe1b8c37d8a7b0c1a1f34451482392ea271c30247e9955e20023f2c5c9132e0d3408282550886264427b85af07e214a427d881d06662bc418d895501461cf408f447d8b820b1423e465d938608d445145c98cda2642296c235075909c627b89c3129226544d0827085e30d6c296427191c22cec11d4105820a0d344cb835b0202118c22182550636157433e84d1034e01b43d9830d09f220744c889490df22bc2082c96d132a110c12a87e5132e17b446b89910d86148c4f9855d0636204c27b87770ece16bc10983d903be1a6c31986350d662b9c3fb865d16820bc417c84d1127a0414098827113822e9c3f484c50b911976221825507e2273427d89c30f7e132c22582c585020b1432e47e58cda26423edc717156d1ede27d861e8eef12a402585768eab079435980c08593280405f42bf85920afc205444b932a1e6c26585c108f90efe1e1844a83cf0efc0f343e98dae0fa457a411f8d860fda082c105023e0a5a392c0f107490c0619983008e47187454984ca8ce7056c1d245af92d21dac4ca891f107229dc4c8455d80922302296c46309b112c631686ab075511c6222896913310eae34c8a190d3d00f635685190d3100c601e80310ed62662163cccb104e208c66f8ce1164a335c3aa86bd13ce013660f847a806300f4026871b006217cc26140318062110c026803d058e264438d8445131a0eac4c48c1c8757261c01c89950eda05221b3c70d090229621b2c3cb18c21eb2026c03d009a00c422289870756265460985f30bea130a028c7c5143e16ba026c03d0ed6266201ec031009a11c2018c987131e264461b803d00a200c41ef83668063263c61b8b93006200f402887671a8e1db43b4876b057a196c1e58dcb130e26340c78bff13222e74528809d0016332c38d83670cfe32dc55783b7132a365c41e8365049a1c0c231891504120dc41f843659622120436b8bcd17f230341be899b102a12c45bb8c2b13b630c435e87b717be34741b244b1973a294404e800b1622120436b8bcd17f20df44c88bff181a266c40a89891b2e26543b38d470ed637dc32d8b27136e1b0c40d850f14062f945d8887913662e4423d872513ee1af46708cd7104a33b441584b1132a24bc2de86ad09be0ce458244b197d618bc65f8cd318162e1c4178ac304f636ac42887e51b86))) (q (q (ReplayFast.packedGroup 6 0x23bc43f898c8873003425a80710f65066e40989b4832b2f0c5e2898f0336065220cc9990c6e294a208c6370eb90f4637c881b0e850e461578b1686f71ff45544375890214bc5dc8bcd0d9e18f45f28beb17fe18ba1b5c81d066624b21b4c7571b810cae43b85a4859309cc4b8400784aa001a144c523045d0a0e3b386ec80d301a41d2427f85ba0b52138c501015d01a658a809700d1094609b844c846b1b243d4422f8d8631e2111c52311dd00a6409847c800f26540038999123e00a43b589b3132108163618637136d00fe6de8855007d07c64c481e11081079e2ef882c83b318dc52e40079322001c4c4850f0d6600a42f681d9145a1a620ecc5ed0a1e1acc014869a839f10e40f34177863613444e6413185320a7c0e7410583e20e4206bc6c30821001e003834d132e19b44c84007800e00a42f689910356066431a8800800f001c4ca85af01ad001e06b8007132a04141958990820b264409880d7132a20c40038029088617b426e8b5711ae157408286c30fda13dc1388223103e203c260815b0d361ad435385d10bf21b2c45b8b95074e129c1f2413181ae265441880070886028c14183b715ee19fc5ca40078052110c2f684dd16ae265446b810503ce0c6c15e876b0606126c29483f108162074196833109f6106413f80071322265441880a314821b0c27b811f188a267c4e1869b0afa1d441bd86b5176e08d42c788dd11c621d41e840d7820a26544cb80d703b204c448f89910c6e2e22098c1d91026148c082899701ae15741288b1507b217b44ca88d7093a00a40bb8205076e056c09a88f7026222ec36e88b10ffe0e6c09684a10ff21ff44c8831b0d8613dc26b8777045e13dc36181fd0c0a05fc30a8611126e08ea102c991132e15740828251162a00a40ec817711ee04b41ec844302b60eec06b88130a460edc1cd87ff026217b44ca88d70636283424e86c309ee1ddc10286e30f3611442064205840a08be199809b0db2087e10f8299052d05de221855d04a22c543e688130a46035c0f3831b08c613441d2830d02ee0fc40368599065a0cc427d899109f209fc361857d1522077408a86330ffe03120ecc105132e035c2ae8251162a0f6422185ed132a235c18d8a0d093a00a45ab84c1076e056c47b83bb025a076448f88390fd6148410241d9820a12745ab89970aba094458a84c107b2110c0ad83bb01ae17b44ca88d70636283401487cd03b208bc082849d063628341ec89950886235c2f6899701ae0944260815b0776157458a87cd03b22d5c3718927125610344c884fb08520a2441d88bb19050a264c884f70d86265c47b812d026a056c1ec8b2909fa0b140f286b30d4e11f440f880f134a22641b583850c0a16b424c8073059108be10288bb132a20ec6418990840b265c47b812d026a0edc4ca84fd0cce1ad435386db074e2ca44c886c309ee0da40ff82050c0a047c2c0828906d6203c1ba822f09962dd4434861e86d32ca42508b75070a0e1c37d84fb0c3e1f2c1b441d9932e15740828251162a130447b812d026a056c1db831b088626541ec80a30a1e148450c8af712aa1b7436d8b2909fa199c0f286ab0d0a1b8c58f8991165a13dc0ec40d78aba094458a844303ce0c6c1ec82bd0ed61d9c18185290f9a13044c880a3103a0cb4198827f02b61b0c27b877701ad088e00b82b9044613ec1f844dd8886069444182828983110c231828286d3264427b86c311b22ca41b482c5133a11f64e1823a88a313ec3df44118c6a24321cec46306050d1637d860c860326a430c83ac85db1aac2e287a4839f074c0e742bf89ba2c12138c6c304e105b635f845480ff20d45ca406581d20192024cb3f0b2a2cf201fcdbd1596215c1164029805225a44cc402992da25a401f834d132e0afc1ad807f057a2d04268835713121acc28789d5132a235c0248255020a0e841ce816d09322b44176802880ff00fc1ab834d057e0d6c1ac825508e20c044cb89890d66143c4ea899508e226444a487ed00fe13044708344873b26542c2837b1466206c2e44345931210444cb87ed0d86143c45e88b3159231b422883a7073a173424a89d280ff2624359850f13aa2654261849502da1614470834500fe1e443c68554868b1e543c78554857f00fc1ad835908e2118c141c2550aba136201fc47d08e20afc45c88b304aa265446b89890d66143c4ea83bf0bda2644361821512520a0c5a0803f09a21b2c40d84f70d86265428786b30aca0d12141c9890a1e1acc4c886c3042a24a44ca89d509361c8c51586db0506125455786a08acf2644557846e898313044d0881d061500fe12a8b41174a13dc361899511ae143c35983bf0bda206c1d78995007e17042dd84cb074e1efc36d84fb176a1c8a01fc9950c021bfc24c8345135a00fa141c9890a1e1acc14189d288fb159c5a0855d09a20ae458a83d908e2095445c88b311521b2c4ca896312b622f41dd831b16ae0efc15f85ed020a264423e899109ee1b0c1ec84710aba09545a089950572258c45488b912b60eec58a84d106360414353868b0d0e2834301880f0b3625242e8846f17421bfa2cdc6ab03ca0f644cb88f7026a18c40968b2912ea076223ec6c30d76283423e84fd101e2b242cd84a1155e134a23ec99109ee1b0c4ca85ed0cda180c23e89970db623dc557812d03fa1802365c6ff025a) (ReplayFast.packedGroup 6 0x28be0c3812b18690e7618b839c904b107c4ca840f13252086410882516d2335a0d4c98d03c22e3c01981a88d9f12043674a2d89ee206c2c14a2b8d5a137c4978692945310ec21f89a293b72ddc5c243158dd60c543a1860d057a1c0a01ec96d007921ee0f489da8353263460a8a15035221ea510cbb91799284e57b8a13074d28765058a1986360e72506cc2b18611ece505846308b91e8e3d189948413091c104406f80de1eca502c28b04f128064cc8969082127ae3618c4c93cb204437887b8913b30346114897912e22744d244998dba1262447c88f132927864b489e0840b23ec102499d8c3226724f0c3e711790dd65d8898f131a2e741ba479d8c6e1e724eec6e316da0b2a2dcc5b9134a246c48c405191c201424e6c8e50e2e1eb22a9c8d70aa5223e0968a7b14961eaa36ac88f11221b522cdc6310796273216dcd311a660b6c5b9859a93b704dc237480792b61ae440349d58ff626923a6c969133108a6114874c80531b0c27b802893a713dc409852a84e7264436184f704e5274608980be939b27ac13b4425884a2b5a4dbcd3105b634ca48ec81b12bd02561f389ae8107264c041807700c6025214cc3cb11ae236a13ec29904f91d6e518875a84ef0f2c31882769007264c03c841f04391e864b588d50d72200c48e87a08b17162c407857c8f471e8c50e87aa8c17171430540998be602624dac21113791b1e4a286c711c62e5a040c081133126ce2cd8d3286eb063c1ba48bd8cfe22f24d7c8e518f526b6254895891d71e144754869826e1f864c8863708dd0e4e0f489430fc10e3640e84f715d502ee05d838d0726257232ac5ed0ca917fe2e2886884fb084413e4509944217fa0c1c81b023d04564ab84cb0a120eb2077c0fb022a03bc0c1857883af17b436181d68a2b13dc4a4851483af18840eb49a189ee204c36185230af926764d48b0f0329266e4b681de93070c1440e899e80a301444cb48c991ca19fc4644981874e1bc45a34081907202024bbc6eb15e125d63c4800305bd24b64b489829257132c37587670b1d241e4838998924f153c53b492583d2250c2ed4907907e0206490843480d701ac04087b291f3237c474897c886f10dc4cc48f384b62afa1b9c26d06e5131e1e184c70cf123be1db8af689270d6c2684339932a171446b833887cb124c25183e491cf001c120898c91b3026c4e048bd9086239446148bb847e13fa45bc18502ca22ce42188e513c9228e31c88a291632acc229c4531a79228e202875c9137007c00d83c1160e0462207c71513010a3e4cc828f081d22663b5883917c121d6321833890d3263447d860089370abc24d485b8952212a370c9990a9e1b8233cc153127911a633c899088cf11a45e1809d14a22e745cd89e1178911264cc8969089110b64c88999128610b2161c9890076119a0e5c6ad03950b0616182c0818f031c4c448579076320a226c6c3089911f623e837482ef08fc0bb444b8f32112a42ac76717591ffe3b387fe8c3f18dc574449d87ce1272244c61f13110d46244835084e305d4138469383f21a4a3e6c77d1711134e05184d28923061424846d982ca1b6221cc1a708710efe3e6899886cb239c4c4424184820efa194c3c306c907ae19481ea908321044c4484d8eda216a2d4c5a913310db61b689988cc72ebc4cc45db9332176c204443593321e7452284348bc317844cc45d993221764331425784ae25da41ac471187d20a63b68ba4903f1db447c42df85be34c23f5cae513311f762218249128d1f5600e801903291ede011801f03291ea663b83a68f3f00ec060479b8dc624845b68a6482cf059c4c6421d843a264a27dc63909f6241c2044411882226623cac949135d1e461e087888f1f247459b42c184260b0463886668f1b266458a89288eaf36fc6fa8ba284b309645864723932601e4165871d932a20e42d6426984d231aa387c21305951bfe5cf80c48af715042bd42df9a660b9416f45018da60eb4276857e83971acc0e585008def18b4490879c8ddb264c10889d10db704e4168460981061a0a10ec20f0595031e4c9831700de087406382cf010a182210ec993062e01bc165420d841a087236cc8e516fd1b2e4c9841f055e0b2a35dc33312491a6e34d8a290d2d130626088c6846b08d4343c9dd02f51a160518519061118f618b8b488bf317e44cc463191ae00e44c6462f814614642cf45778aee03fc2c1461f88c6288c1d2461590722dba301c99912d61df42fcc9b31496281a2e8c83f13310cee31689210f3d0c5618a833b0e891726259813100ee275a2e0c99112fa18843bc45ad8dc6107c3ce409381260dfa2cdc7d50fba26922cac4fb12861022105c20b0439030e4c4803501f2030a2c7c8110c19161650a81948acb18b45334515902614522aec98f075221c404889be810f01dc04389d68aab07845174503931e21c41d48133137d140646d83a880c7018c043419f833e017227ec6c50a05137643889be8983293446242cd93262a0c16640879326021c54184c087d314bc4c78bb117720fa226bcbf31322303c4cd44cd90221c5c37c87428983021c03182cc894320744098306893b19fc5ed4351890214bc5dc8bcd17c90d3e1a8834f08c506260c4898c89370c5c4e6449991ae231223ec5f70e1d11ae600846a88a30cdc197818c846708cc266444d8c42)) (q (ReplayFast.packedGroup 6 0x2462521ca431b392ace5f58a5c88a7114c5594b3b8852109c4d1486580f22192266c8e509992cde17c8d46966b2aac0ca4b2d8be62312021c18b00860172594c6f317d6135a451ccbf114525164cc8b1506d9238e31c836c815f0e9c1f380ae8f17238c4a2878a8f2b17b42b9472d90361e522f0ccc10e59114e2f08452964b265c1c089fd07092c8e409852316031b0c5804b1f800e095c4c648ed819e23b2554c6e31551087e1ef804b0666087a32fc661046a197a58ec24917a52c5e4c681530786236a44fcdbb113e36f21ddc3c307752c3e4cc8783140d2ba66028a8310552b663998bfa956f26745fd494d8baa2534541cb6919a526e60cc81ab0c8226e253cc6390d921a5a240c48115ea2ec436741c189ee27720ddc1bb038203020bcc179131d29b606080cb0a1e16345c0455388e2110c2a94a65875a23845e44a5d98d225443894a43956625d469d4a3f964e28fa3f5c54f0fd528fe50186d0944f2f344ec83d693eb2fec4ec86d68f8313b43e049e584261ba2176c2ed1319277640d8af093031b3c5fd497991f61d6a335c66b12ad25465ff8bfa80a7015402943d787ae2bd45d887328feb18145fe8ad9173517663fa85d88b7320cc2dc43e38f360f8a4a6ccef16e124ae6778b86905733bc41548cf99da2e1a410c94d104122f64a68cd88d7b1af441048a38d7a336223dcc2108f51c4e6108bde88cf119c5fb409d813a2fda386c09d17f1002e04e800a8e1727d438546d793ea1c32302c9f517e9120624086d68a5f120429743d787ae1b5a077c0db01dd11f640e860486a31c4c4c0415b86a211f2091c15b0245055e0ab8a82910b1dec4f246f78dee2662436c91f13b90e36199838c909b210c536463b83f224aa19dc33b133109c631d8270892305d4248441988322662274c76d09d11b1e4b186c68ed30d5c45146d982ea1b6203fc76900fd1896312884c90d3204c54787f690bb09242218bb290ab32dc1f445ff931a1aac2ff45d986fa176422b43e987d22ec423343e980160fa45fb837d1856169a203c71b080d1e6e1eb852e8d2325a441c8472880f129c20343e997d630ac2d3869113220fa42408b130d86321a33cc34d0cf11bce4c88bff0ce22272111c96d04451a460058bf906f910664b48843083118fe26280ca8c5f0cd418246158d86321a284c509131916ae0f283aa878b092c1e244038bee100a21ccb3f0b2e2cf21e2c317048a00e425c425984aa2d2a11bc013087107660ec89890a1d08d64c786c9026e08d2114c23f18e9085e18d82490609081e114823683b325a40ec8994840301e420f846a83b320cc100844303b224fc05188e5042e2adc4c68207131e08042218217156e0f143188615132625e40ba85aa840f233c34882070be629742a789930aca24643718b6d08d618bc12c4615840207644c680a30c5e223412c42178146085c3808979132516ae46b898d0c62080445683c50886028c4bc8855075e16cc0ab886c8ad32174444450596da1e6c56483a488d70694532440397ae11aa100c5210a3a08041d38505131e148c18d8521040214741d3896903b224fc051823f080615a40008257074a053c4348b988ad326342f688bc8a0b1bd438a881b0b5623942b444bf86120ffc182440387fa100c18142018c7e09ea0ecc013001a076428280a30402093426c420183b20aec2828013001a028c25f820108da136440e88ba897f12fc4c9876b127e265448f807f144d16ce12484d883b312fc4c9899112d607644ca44bf801a004c25a80a3097e13e42cc44bf8c2a16cc2828013001a028c25f893f0efa221230ac00d002612d428280a30e0516ce4b4800d002612d428283b3127e028c2918559062e128447288b30de615a452145058a0a143a2cec55503c204ac1d484c514f1141622184710b3a263430a859d131a0ffc051859909f20ecc009800d127e093410b87f30a0a264c2d9881d14860e9c4c887ed1329185630a89948a0b0ffc051859909f21fcc12683ff01460c6c184881d0a091676051806d03e115ae03c8a648ad315ac2b487428ac7095c1d241039556040c2b1859c8bc31cfc51f44b195ee2542220c5ed12d212c2097c9990ed6250c2f04123824e04bc1ad8122824b0954220812495cb00ec01c86008f7313dc40987b888a7342439f8452845308a43a14ae38a1e27fa326c9910c421b0c32648d991b226221cbcdbb1b7a22841cb899d131a2b660c7898e8e9f1d3c6054ad78f0e266202fc7170f020abc02f87f68ac31ab426f85608e63302c5c58b690e6129fe53f899295ab2d44569c7d50c322fa2568c99314fe2c52564cb3504392b164cc87850bf12afe4c4806d03e12ac62f6875a8e0b20c4382460589ee1eea284c5090c092aa6490828e95270b7416b818c951b2abc4cd43bb8492110c1dd4a8386b62d9a3adc51915611ae6354875b0d7119de33b89908d0f261c1ea8c12832726643b58192833f00dc0cf41798d0e05e2540c34d118929fe192880294f703e453cc0330195299e4a18c4694b30c6c11f8b4a94a720e43844a4d81ee2c72523c03907860c6c12485e89483025c06545d989ae30c2028c051132d02560c28165012905b64c885d90d8a05b2519c6e3083e2d823c8c79716851ae635486b913490b7e3c882de936726cc69848858df229e215bc993056e2212393c3550e4d) (ReplayFast.packedGroup 6 0x269c1cc85a483db188436181ec8c171b7c37e41f3935218640f94319863210ec18545ff919e2a0c49545e382ea06142fa8c548bb720c423945d395ee27aa2dac6ab12da2eec50d8aad08e5163e3b089448b0312cc02183a88ae31b0c50943478b820d1c2c0451f8ff628c2283c7fb0c2d131e6608cd30e9d12ee4c4831b041e12e2251cc170cee305224fc02300422ce222dc1b703de1d4a0fcc1f703f21d4a20dc01900362ce2204c11501010f2665b88d2873720fc0974341822a0202170c9990c5a2b144834081933218b404042c39332250437b42199526106a0f9cb21032906be4c981a5096a2b4208ac99103e604544c685ed13121aac5458aff063606cc0d7845a80eb264c0c6841710e201d417082ce83e70b0c10c89910132239441884a5094e09b40f942c78ca21eea161c9910cda086610c826d132d089e4b48a5283d70f240f54219932229d44cb81150c7226242548a1f0d8613dc1db8219036607c448a8a8b07e2191c215421985761344505888a83f72b6c6fb896083130d34263411593220454336818883e707cc4ab86c30c4219343bc805109e225ca08ac189132e08644c686ab0b8a235c2f68887045a1e940fd82c3093e0d0408a881f143e1b74314851f04de174a08aca09131a17b435585c51312235c572822d06362a2c53a8a1f0b6e06ec4e0828f057a1f245838114843326444c4818904322824252899700720c6c25486210d86287c27b8a75076e089c4408a0a844f2cc4445891509a210242ca842b12ee255a112ca310f5908664c8839b0432062404c84a3099e1f6c1d342198736089c10c82c71322265c1428224858f0b1c4c642258736089c11286a503121f6c3b3896d09461c5c2078bab0dba30cc38489230e7223a446a84550b1d0e6e1cd898d044626421e2c7170e821cf46198c4b106d0e6e0c4881f078a11344b685230d361b042b886c71062204c3b3881f0a4624bc28385e30f8e1f2c26588e11462170c2da88730f320e6a226caa318fd0f160c48767103e148c4b684a9132e1c5c253840f143e2eac31586dd0b7a16c434382350d3506260c484a4858f235c305418993260f1415782c7131a1aac0c48989132211344c88993078a0abc163898d0d562a2c25b444d9062235c545896f049a23943d644418f6e16921e2c2c7031216bc4c6437f86522812163c1890c9a23844c8826d0d990626252818884db264c1578989064a1c9c03c88031312118c0f841899326265c1638997132606244b4836c8313264431081891492265c4c9826d055e2aa4253898906fe249c1db85f3188a16ac1e2896e86ff265c1b68992858f2634220836c8313265c4c98189173a11041b64189932e264c0c4896906d90626589852f17622ee40c78bcd17fe1b3c5fe8c0913260624051859e831334244c88b130a5e06245d88bb9031e2f3438686f310aa32dc16385df199619c40268a3909ee1b0c310899704da0a146e58993055e2aa46a38d971b5612a425d8925129e09cc33089f70f120eb43a985d5105e2b0c4e9883910ea1a8a142c3d5053909b6254899306fe263413683cb1312263401c852312da265c4c886210d8613dc3e6844d000a255c21584bb0bb509b64cb8993132218843e682850e2e148c4b684a7095209b459688cd09762a3c39c89250f710dfe1118990853b0d341dd428589ee1b0c1118621131200e41a683c30bb611345e7842a8313265c4c9823d07be262419281891312264c1928b6f0796235c2cd8631042211344c84189971a2d5c2ac823f055e286440e832d0662028c48a81350bfe0f2c46b863104f22634142829d029e07ac1bf8189167517fe4cb8135055e0f7c25487af02ca061410181fb0bfe05e40a786c902fe1a6c20b8969051d1ebe4cb82af07be04d41db84a91322188436184f713d624943558a91131a153c0a78b69051d11364c6852312da262419286210d8611340f687af10e201d457c80bf021b04344d04b6f894e264c4cb8b7d0e6e1d043d6826d96de07a4136899096fb0d34120898d04462642545c62109a51b364cb88e516f91a9635286bf0cd21b324e9cdf71515182e35585ed0c1509b631086c304e611bc49c83ad04da2a3c4e94b6f86ae20e42ed4a7592d220e453a4b69882e05fa50fc40f16d10eee0a983ba8977262401c86c30c4224541aa844d03da12ec490c9b110f91a8e31089691286248441c86a316de24623ffc96d0ffd0ce64ca898d0bda235c2e28339143d2e265bb84d095b326345cd89a915b1289e3988d108f172ee4513408192d20202230c8190f150a064cb86f911ca1f141408460926b143c4c88b67189d0e8e1d18934970f1a1c0bc45178a2e144c36e4b858be61b823b0c017002a282c3b04b7f981624aa387c7a30dc61c3a5bac4630ab11a660518698968b09245a24229866608a25b9c24511552dc611e86ba96df080c2f9854e8f9b24843e6410588520cdc0824b6b9a620b8c69948d3997e234a4afc70712bd2da625386728d1f265c5be868f0a1604525b3c6c3132123ee5fe8c68863f263447d831e930b265c4c28c6e96a7103c3394b4b8be620a42618baa929b282c2f448d3917a2532463c8df11a6231a419c8e5153d1bde4cc88330ded2d1e40c880d0b812d1612688e511852d0e408805e876b0d5c5ad83b511850e861ab83a1167f0f2c3844b3d8ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x7b436184f700fa204c0c9881f01720d941e28576817726440c9862101b2178c05d8c450be62d4a05dc991032603642f180bb0be62d4a05dc0b9010202ec4fc807d047e0c6c18489910326207c06c85e30dba02b401c870905160f2c13c40bb80fa0d0405d40d980fa277c4b683410177064c2078991047e0c6c056825701021b0c0bb862f11de136203ec07d015a264431081930172103c40f83e70b561b0c621899701020c6c01c884106ca03642cf81bb036606fc05d81d70bc6059c36e8b3e8177206c0c98a75081e265c1a084b7051e02ec57b876f0b22164c2db87c90759036631083e70d86310c05685ab06ca0c6c40d84f70102036407f80dd01be07f44fc899b0bc6315418486dd0b7a16c41268137170d07f61a085830a462bdc1db89da80fb264440d89df02ee18841a0895b0326103c49780ad01020c6c01c807d015a277c0bb896d132e07f4040407d823e02ec3458af70b7a16dc0f089c100fa2c1c2cb864911f20c520ffc5df105d07f618d8727157e282c2e5419393220204056861504da265a03ac075082e08620bbc09b01462a2c0c186ad081102ee27b8578815b264404080ad131a075a056c0b9132216d405d8991015a05dc4c686ab11ae17142f6822d125e264415f833882ef2634355862109a617b457f8081107620f418d8b57047e0c1427b86c30ce620740fe40bb9326264404080bb131a075a05dc991010202b44c686ab0c42134c2ac8222815b02e40c9898d0bda2bfc472870503fe1c5405d835708e6277c4ad896d010204540568177132102b638a898d0bda2bfc0ff862b049a0c6c37c88e506ae235c17685c50d5602044c982af0e02251c40d80a3122a1d1435080fd06de0e8c3d186f30eb2084c0564193931a02ec1ab88d70d5617142f6822d032624bc19c82bf1321064e05c80810176265c48a898d06ae11cc4b689df13262c2c1a986910496251205dc98d017217b457f80bb0bb623944ef870503fe1c540c986ab01021c0454589908327264c4c88177925e20c44c688d70d5617142f6822d0a360afc26a869314c902ee05c898d0bda1aac4c880bb08e62cbc41d8af7045d02ee4c88621131a235c35585c50bda08b44ef8177125e103c40f881b09ee02ec26f8acd063e192458286dd032616c205dc6c309ee206c4c686ab11ae17142f6822d125e0afc207862109a62bfc01d834101762bdc2bb831b1381064e32989768177206c41e85b7075a1b7c3758873068602ec51e874482ef25b44b1895b13be263435589910c42134c4cb88d70b8a17b4116808113260c5c1578701060e20740bb81e909ee1b0c21589570cd61bac57d87bb0fa223e20bbc0b913be263404082af0d220fc20b6c4f30afd03f640d889109da17ea05dc81b0e9502e605c8443010102e64c88259017203f410b80bb05e2186437b40fd84b202e44c8821701762c7c473835b02ed02e64c882590cda264410b82590176265c1428991042e096405d80b9103e0a2425b8521131a1714355892f0bda235c11682bf0dba0ce205dc9991286064a05cc259132202e405d81150df2252418d8249050a20c401c83c309fe09e44728767102218b43af8984817702e44c8898d04b216bc27f40b9932e0a144c685c50d56265c1ea8105013609644978217132217b446b82ed15ca08b430082bf053a264435585c5125e0afc124831b132e0d3404d86210ece20441bd863b075a255c58283c1145609bc307816d039e2364232860d01fa03ec05d80b90df6086c1c4429d963a206c42e876f168204d43e483ad0b7e26fa12cc99113260a7412c86c30616204c29186c1189e0d0212cc255062e096424d8602853b264c10b8991053a0b0c08a881b05c21b040c180a309410b8614e89911326085c16182af022a133458e429d842e264414e82e1132e264c142828885c30b84253852103050a264c88217131a092435586210bda0a2433d8b0c853b264c18b82171322026c14e824916f22c2c15985f8853b265c1ea89910c06085c14e898d16ce17b435586210d3d085e4c88217088e0e6c19d44478cda264a178cb1f04aa239c1ac82f0873725b42238a59088e085c4c8839b12da13fe37c86211276045404d8249008a136440d83b71656239433f8742873702044b6844713260c5c12c809b042e2c2c08a881b09fd0c2e04083170d8609541578b0b0616028c30a83410669085e4cb84471322085c40d839b042e0cea1cdc993096e207c49786950d1614841cd892f0d8613dc14288a9131a0bb445c85c5138e0afc19c439b8736266225bc993125e1b0c27b881b03062c045c083410a7e15142a58a2b0ac2132c305433b932225b422382490e72028c28e8521096e2c2c19d473983060d043568081049218842698b0c86770acc4cc8943107e0cea15fc1f7057d085e04d899712da111c4c88b1d042e207404087dd050a0af44548993131a22fc45c892f0f921aac2e2822d057e0ce208ac93502291c3e25486c08e0f148c361890c8def204c36045b5931a18842da46f38e1e1e9a360c523023d13b61a5870709da15e21d1c6c10bf60e8c3e246a58d8a1f0a351c23f18b11a6e25285871459128618982af08ba128445d4297862626d2133c267052d19de238896d171918b63a28a3b0e9118a62638d1082131ef40848a6e8c3324d41a04617956e2d422d2cdbb1b7a) (q (ReplayFast.packedGroup 6 0x2fac4c78b110a5e2ec414e8bf3164e0e8c230450d881e14321a1c98f07be212c1a1872881b303644c74597962e0ea216ecccb05b90b6640c82d88b2317344a4889111ca20c44444561931e2ec42b0458f85ca2ad22c3ccbf19a6302c17689948aff1cac431857f052706fc39a829308e20a52230cab3031e11822bfc31f1b8915860c7898089df25b44cd85f309dd156e1c781a085c3234c2808d1105c109be28a850115b612bc137445f9332117c3ae437d94de06dc1be4559933225a42348ac5161e0f9a097c999123e04ba22fca4b08bd155e20d845b1595074e24f81d28a8b26443c1855b0a9d146e5e8851a8a7f20f4596452b914a1d1a170c97b1a4a2b6c2578ab50e56218c0df847503661cd46cb82e08a371cfc458451598e6085a282c8291849140668e81fc89ff30744c844f38d86143c493878f178d13be2fa886889db265c41888e5179507464cb889116b106865f589a303a2068431144e1814a19d222eca1508b913565f58b9b17fe1b5c4c8898d15aa0f321bfc63306fd133628789ea896f143c20b44a18e4e2e2224dc96d02290a965888b27074627d2105c20b0749074e20d81d30549124632087850eb9096618984bd0611068e4c889430a9e068c12c448d94ce264223cc50f08f1120e2c3855688f31b0c5c841f38a5e2fac04e8b9b0902135c5f9898d081201340f98aab013111be25e86a288d31b0c130446593fe21bc31b86c310fe05ba230cbeb173612045f9898d013211e41698a1517d62974169845d88d207ca22ac6370d861a5c0abc5f502ad111e14f842b806e010a20bc6b30bda2a9a204cbeb18d20e621f1c2b707490f6e19986a287a302740f643cf8c7211ba1e2cbeb17a2127c20d8b39171e2aac24143a3962228fc4c4439b999630c451c83c90baa0b4c25182a28733254423d438b898e34421bfc6350cfd01d64cc8075128d0bc66e182f086fb2fac1cb89f717f611a45a8437b898e302c5a8845b03f2279a170cdc30cca0b821b7ccb7090507de10d88630cca36aa0d1c1f7036e26444a1854f09de090c51a81a28697092422e43499332250c3b5845e85e3086c3ab42dd87a60bc20cec1d708e9065e5e18bc5033a06540cb82dc84e31c646e58270868f211c27343438d921dda117cbd9045d0a7614e84808683372c39a433b8ef6145219cc5a305250c865fd8b3513e90c7e6cb8900862b0d144b2429383760a4a137cd9704dd0c3e3b389a508aa24dc0cd42ed9a3a0f244bd8adb095e3444176430b96a218a41444307958217fa178cac115d10bb66cb826f9a3a36ac692821715b61c6443182e104dd0b7616b82dd13450b866d589971b8637146dd8dbd134e36bc1cc8a42807b00f44ca42d98d8a0b62161c6f90e590afe30889be853b27645104295836611d2137c1bf04dd0a4e0d9847e851307f46928ac3042e0a22145cc5b07162b9a06cc3d713b20362144c85115b62f720fdc82d12f62b0c0fd4271837e370c137c47f0e6a06ca10ccd9d043109b665b86bc84b314ac1d6422f9a761232111cbb915e9087e2ee885e84372a2442f4219951236d210bcd2b1a8107f669488448017002c40441ed80160df20f5cdf50fc5075e6fa85d6837f37dc3f141bb9bee0f3a0d9cdf70bad064e03d83da82fb20c435c41778dc6247c28240af8c9e02ba0abca251709048e00689b0822b14645a140838fd6266202cc05900c2020a082c43f020903fe432899281fb08fc10f40bb855a2dca05cc1a50245026604c870a816706940ab40b1833209c2056c71b092102a64ef8aee8133120430240818d86143c34d407f80da1a0a03ec5f5125901d6125858e807b01f403f8075010226443108829089a00f2040c0b9015a01f403f80750d5a264431084d3010208fc0bb4081932228ac41480990c421ab4418808111ca1be4207867f0f5a28dc1d383e7015223542488b5d0f52258c34781150e4e1d0c40e89da80eb01fc03a8c29132101d604080ad13260c5c15780b112da277c059824d061e14a419881eb00ea2554051809f00fe1ab4149828b052a1c5438d89bd0c56083c6268a4f02f902ce05880ad00fe01f4040899312da277c157831712aa02cc11f80bb0ced02c6058807f18522642058c07d0df223940408993055e0c5c03f8831015a277c4ad811501fe026c05180b107a2206c12688a70e8a03f437987a30b86084c19089bd0ebe140207fc07d0102277c08a896d094103661f18bcc817723941bf407580ea264a03fc07d1322026407f881f0cfe264431084f700fa1b0c3bc86690cde02e4363881f0132020403f80dd01762bdc1f389e9022a036419a831b047e0c144b684e1050505de18d807d013202040bb844513f20c242f1881d0ce61bd44cf41778d8604544c1862f0dea2bda054c83111ca1eb446a80dd00fe26444a4862118260f9c31284f50d1a02a423089390b822d1c4af40ff80fa03fc4c8862109ee1b0c3bc80990e2a191c2e940ff9322188427b807d0d861de44a482730c9a02e43638993062e20c405d80dd01fe026c0518a8b0d5e1914321897d101e270c2be88e1075a0d2c1a486ef0e22084c2cd87a681ff02b42cf899281bb20c446888dd0f5903664c8809b01462a2c357834681771b1c41888e510361eb446a85c680fb264430a89910176204c03e809b05fe0d04360407d9322036405680bb0a46) (ReplayFast.packedGroup 6 0x1e143c183e7125a09843438699076e181c2368067046a2c5407284e081a7010403d855900d601f44cb8995131e251c1258245162a107c4a1824d06260abc3ee89690c6e08ac348898d0e4e021c0338765076601c427082b708da275c27c80e501aa084c108826504ba219c438805d07ce2d7c343865e80f701044ca8839131e1c5c4b38559132e262455885190f4218dc4c68aa10efa01ec3528811050a1fdc49189d480f7246c499891880d726440208559088626544c7844500fa265c4c4831306162634393822b00d6093450583b3056e084c433831c80d715644c480411322265403e822b0c6e0c4c1ff83ef00d6000410e807b01a617cc2fa83e7146e153c15a40d3808226444c4846880d7263c2ac806b131201042218991132a1114185898d00fa265c200872716ee0c4c3b283a5097e1384074406b85fa15642218991132a11144c4830b0082156422187171322265441c898f07fe0fbc222807d132e26244c6872710221df418982f316ee1a1411586a50c6e29dc19c87f7154223fc48d851e808301044ca40679416251a020c07d0ab20abc4c4807d132e010403a89ef0a3225b42ac841f051e18e44c88655131a263c0d2831316ee0ce44cd4041932201044c48614808717d45a54041808226344ca8559088a2624221830b132101064cb807d131e2ddc4c88559062610fc21d82af0e4e107c4ca84451312010411e8333047e03f458a87650d760e94342823700d627bc19c80710d6e275c05b81c502620ea45aa80370086058c06985fc80832fac4c78b110a5e2ec414e8bf3132e01f45bb8bff181215646158989088a2654221899106162e742b087130d9e027426b8c310bb234746e58313055e1c9c20f8dab199609b403383fb10fa365c1d9807110b20b741978d09056e0b3c1e4821101ce17cc2fa8b5b0672010414c8d4704b1039e2808559083e0fec4eb8145132e365c1ab82d91856110c6e5843f087626542228dab07421c2446a88d1196e32fc669837b1a22349428a848501ce32dc4eb81451856262417e85190d6e2a9c05b81c50d52072c1d48b3902c226cc2af84ad027e0a9c2bf81a1045d039e6a382e105120e3c16d4067931e15644cb807d16ee264418982af0e4e107c2228989065e039c31c81a7162a282c107820d043a019c43881ad036205bc5ad8a170d85039e5f5898f162214bc5d8829d17e6265c03e8b7717fe30242ac8c2b173a1584389809d09ae30c46d58445088634742ec826d05ba332c1978d09079226446e58313055e1c9c20f899509c60aa42f985f516b60ce46a380e70766216415b80411b2e084414c82588553156403e841f055e138c4cb8663162214bc5f5809d131e2ec414e84d7185630c42ec826d17e62ffc60485610e260b746d5844508863474665832f1a120f24280899105b2372c21f843b132a0aa40f4898f0ab2265c03e8b77088a0cbc4c88313055e1c9c20f89890a320cdc27b888506390aa66a382a9132215644ca8445131220ec1a8816518390d464c4899510760c72154c70911aa234465b8cbf19a60dec68882e10a2a26cc16d8adb0be20aa4257857f16a2146a185c4170a2e11ca12ccb8f185e0c2a073c98f16ee0c4c50583a5041e22ac106806706e20ddc26e4041931e2ddc18982af0e4e107c36e867f074e0f840008765074a01c411b806b056e275c108855d11b6010413180e704b10ce62fa85f31312146419b86dd074e0d44000821307c50cde1d984f50efe18d41d2819304390cbe4c889951312103c414831d87ce206c36184f70a1e30944298175094e12742a08582862336ac6cf8daf1b8a0da419c4267869a239a03ec9951312264403e8993081e07ee359850f080e2abc4f5407d931a26444c985591312347403e8995081e20a44f783e71a8e08ac0fd84450886372c4c7818f176232dc6cb89930cb6341c588852f173a12043868beb09ae30ac61885d917e61b3c55988210bbe20b456189911b56234c4bd8adb0e32218c149832f1b8507ee2ac8993132201f44ca822b131a26244f7841d1a8e2c442978b9d09021c345f584d7185630c42ec8bf30cb6341c4cb898f0e4e063c14284a116ee372c6cb8bb10d9e2acc41085df063a273c0528765141621f45bc83f1062210a42138bff04ce07ea197c995131236ec6de89a71142143c36186d309fe129c516426787be012c13386e883f734744168dab132e332c1e482ed03f6156c263431d9a3a20b44cb84a11b2e0a146e5841d1a8e36ac2368333066e0cbc66583c905da07ec2638dbb1b7a0e3c1ca8bff0341099e110826684571dac41c891f12d229da03ec991132615644c484df0c421ab4414807d088a161a03ec9891326264403e89ef1a8e1ab461584df0cb62c442978b9d09021c340f6898d1a0e15644cb898f0e4e063c14284a11b9626544978a2b196e169c5d886cf17fa2d8c61886bd0bbe365c11589970ab226346cb8b110a5e2e74240870d03da169c0c786cf17fa2d8c61886bd0bbe26541428dcb0666332c54b8556845711b405280a30eca282c5bc831d152e08ac2ab84cb1996279437e4587932a103c49783e70c96314a03ec8290d5a18845638175030a01f22abcd1d11a620bc6d585870aae07ea1cfc7c7101a20141cf42d992c60b622d1ca3715e5166e14b83a88ab326444ca8999107226542ac898888c3))) (q (q (ReplayFast.packedGroup 6 0xaa64c880410cd901ee4bd85150cb601ea041c99912d220c449f80fd11ca20cc3d688b71166153c041886114d109be5888bb104c1087e10f81bf08ea365c137429f843e06fc23f81b3046a365c10c4037853e00dc62840a5802602944ed42a79312264430a423d9b2e07fc11e42a5933a0dba09fcccb17e204fa144cbff12a508f6561823c833b2b0c56d819c85030a0410341fd96fe07f40728ac31a12214432d8288853b12bc55a82a6851717845134271956a11d4137c21904dd058632d8160847b25ec56d81ca833b1c6410d819c841b332c1c5419d83d608d40ce41cb932a365c332827083772ad40dac5e1144e34920cfca3913562dfc0fe819f15863424428865b0539067e5f7815b0a2a06d209fccb702450106020899081cb2dfc5f7815b0a2a039203dcd0917dd019e37683a8808301040338559132e26243618795131a0a144c7404180ce01044c4806b1329019e4c78067027e265c2ac834d00f6262412088e7131a0aa44c9415b9a3a083209fc997027e01ec4c482a900ce04fc4c489970ab2010403d823d05162e341988615131a078c287881d1602251422c838d0b1a067c6158b110a5e280c59380d90e1a2fac2ec84d718622e741ba8821132a1b0c1b589f717fe34746a382a11b56263c5d88295031e0b6c117815b1b2e072c5bf81ba851726844b6850f06da251431c83af13d6266c2a3853d0be60a2c434429392da2ac20dacac3036909c6428827083772b0c15241b590a20a4a09fc995131201040338993027e258c0da4175845e17544bd8adb095e2fc45f78d25156a05d20dac50f09ee1b0c2c58829170206ec0c18589126e1cdc3a08a3110ae1eb20bac72b10c606fc0da847e827f262409f84b7131904fe0208bb107462c444c48a03164e0364297870d131e063c09f899302ea196c6a380671a0e0a840f68dab185630a42878c3108c2105c2458821173a0a5411785d503fe34744bd8adb095e0a9c55a8d2517de32dc2f041bb89ee21e439e89dc82eb26244c9817480f701ec2218558833f26dc5b582df053e067a072cac315b606ea03dcc2b162214bc4c4804114062c9c06c870d0ab211146148beb09ae30c42ec850f082e2e741ba882101ca342468e80670542263414a822f0baa07cc4c789970e4e0ad4157831309ee107c4ca86c31b56206c2418183178e1ddc3a087370b1a304c5ad834305ba2d6c17f807a85bb351c16e897b15b612bc1538ab51a4a2fbc65b85e085bb0b9416f84b308550b6e60a8be9026210aa072c9890ab211140728994856b264c2ac8445131203944ca4295931e2ec414a42a78e56218c0df8475036b06cc18f825882eb20a43ff8175036a17cc546428992f606fc56d828908e90a560c783cc83771c6410d81bb046a0a52072c40f01c9019e2ac82a700ce110c4cb8989131e0a144c682a98d86143c35985ed11c61a82153c98f1326265c0338559050a26344c486c30a1e1acc2f686a10c6618d42868994854b214414ec97b052706fc56d847f05131c64137c2350365085e692821715b61c640fb81bf08fe06cc11a825914de163c480415b82b6100c660841484cb11544cc41e38646078c21242618a5e0a744c7425d931e1e6c3c542599b8a0d020ddcdc3037508d66e18340845f330445e41bf9b9606fa0f5cdcb03d507f660281fc841b20ac0fe41f38bbe07f20e5cc05105906b6415882c834330144174161905620ba09fcbfd16c5048e398892a822b1e7c4c4410586aa2482057caaf015d03f6248899881d327d44c740e7801e048a069c3dd0209019e0338989132a0104035c50f0306129c35286c312d218dc27b881b107211a432b85f30a6613cc475867f1245019e4c4861513120104501806718561182033c04100d62c442978b271312280c06c870d17621b443fa8b6300ce283416e406781a6019c020899517d6351c588852f164e262450180d90e1a2ec436887f516c6263c6e58ccb132e03a42ac8067132a351c588852f00822c9c4c48a0301b21c345d886d10fea2d8c4c78dcb199611141858c2b131a2e740408c31031e0f4c1e684c7060e140407e8d09081e039a07ec989008211e44fb8dab1a22145456d84af10a20a4c6e18d970e3103a61b68639141a30ac5ff83d3099a0a94359898d173a063c5eb84c7060e03a45f58ccb06de21dc65b83c481d3344c13740d3808201ac4c48a031a0e177c0748c2b08c101ae588852f164e262450180d90e1a2ec436887f516c6263c0f680d3010211e403540e99312156402080671326265420780e70cb6341c6a38b110a5e2c9c50180d90e1a2ec436887f516c6263c6e58ccb185607ec618898d173a0f240c783cd105e131c17640e7888a0396414831c81a7122c136407d98621764136406b88121f540c78be903e5019e38b8041102e26242888559132e25b408a86c300ce264c20f807d00822624288896d082e263c4c680671326156420f8313132e1c9c4ca81150e2e060c4d084a9094e0bfc0358b5b00f501f61478639099a13dc29c84ee80f7048c19c406b92da1444553899b0a8e18cc43440678d8625b440b8511153a1dd43b883e7184a2a9c0ba84a70af61272020c991008201ec2ac807d0fba26244b4806706162652033c0d300f626344ca80411312263c35689690c4e250c2ac806b00fa251c1258245049a0abc4cb88390aca) (ReplayFast.packedGroup 6 0x1c9c0688a0b14b60ea409082b681b336a46cb81fd054604ac12f4075816234240538d1d054e2fac588852f013a00dc11f8995008220c4472824d131e01c43d688d7173a12044c68c2b09ae01f4618818f013232dc6658d470cca01d46d48bb10d9e365c057819f0792106c22d82df047902c602089910cd9029e4c982b4813326540208831006e08fc472824d0f5a23544c882d901ba1be42c88949131218dc0ec8969106622dc2a7817d040e20342dc40718082264401b823f132a164412689891036247427b894905d60a5201bc041132200dc4cc8941132a20c44b48637161e03f40ab8070809726444ca8041131220a42264043932a010441889cd11aa25b438b88e5153e248c04a89890a32264431b853509fa05f442680431236141a021c96d132a01044c487a10b7100de01b804313122644149898d0256007c011898f10e22644361898d131214644b68041132a20c404a89af16b605bc47e833b155d010e025809918562c4429782a717d60274058894708e209bc2ec84d7186200dc3db898913220abc1ed80a3082e2e745d886cf015e20844c6898f043636a400f802310e204ac21f83330632029c18982a11a8e21dc0208995106219940218b650d9a342409b8cb71126228c0a68bff02622fec4de8b51041e178435d8b151b2e23d41fe80e48163012c01b89911312263c06c8471096e02c44c640d9806e26244c886c30a1e13dc2c580410d8e25240258099078226544188b8d103a0e3419a85890da61bbc3dd87d71462239439b87ac8163264436189890a1e01044ca883111ca060c27680b107be2d6c42d40b191860dfc50b40999326264433680408097351c01b87b70046007c4c88041054e26544188665162214bc5f5809d1996263c4728cb7009602644a38c2b08e210fc21d855304de26345ce84d7176221c40958c3100fa1b3c51c80af135602c40218d0901a236a43e986cd026e224c0a681cd03a6365c07240d18082010c37c89911292263c5bb82af0626107c1e089890e4e296c27b881b01020b1a058c041132a012c04c894708e200dc41888e50aa626444c6812b003e008c4c7887103b2119204cc0411322264c336404b853a00dc1e08989132211e43a98ccb00820a9c4ca8cb7162214bc5f583d1013a280c59380d909ae2054413850f131e351c3db8023003e006c332898d173a21c40958afd013230ac057839907a626ac5bf815b0096347433680811a120b7c10f4077949e05ba025c96908c900de4c88989006e0a4c01b8991132a012c301406b80ee021c10e8b1480970344058898f0096010415389911466263401b806b132a20c44c488e50e2e126c4d7832916ee0c4c5aa8c1106720ea40d2808681a300dc4b68042816326440208949006e25b44ca883111ca1c5c04a88331022164437c8a8f040d02be47d829e809700dc4c489ef132500de0358991132a26240588999006e012c4a384710615012e4c98995006e235c4c88041106226242f687ed1052232201bc2a700d602c44cc898d015e06844c7821b1b52063c025822905422c442978beb013a2e7424084d7185630c42ec894708e2264402089491a8e26544188665131223942c8804302062ec465b8d090d9e1af46cb88fb0552228c3e980e5026e17841e680d10102038c01b85ef02f20ee4146859a84370abc189872716e10686588852f054e2fac04e8b9d0902135c03580b1133202bc6158c31128e11c44c68d47132201044ca86651996263c03e85910086063c4ba82a3176232dc68486cf1472365c47d82a90baa068456189ab17de145456d821b1a3a06fc6928270856b2644020866c808726244c88829132a0104207804300e102be4c98991008219b2038c8e5129220c446588c30e3619fc03880ae855330ac14fc9510e2505f635f86a9189902c602089911282265441888e502fa1e143c183e713c2089c03880b082fb01044c882c280e3173c2b4406b8082265403885ed1312143c4c886c30d660854429806b1b52202c1b689930fda20a4286407180e205f2112c6d9081e0e9a038c22500e1087e1e4897b15b612bc5f78d25156a0a7c222821e844b264427b804112922654418898911ca164437c881b0f761b0c28786c703062bac5c1858b0e6e16243eb822480e3206c02086f9132226542c888e5131e263427b89491062262433682c30f76264c159841f06261b0c28786c7030602045758b830b161b543288589000a0bac3eb8327059a0b4457d8a310f5601dc038820f0ea204b44388a4f157a133214ec99511ae26440208831131217b43f681fb0356232214ac50f1875072e24f841b171d01ae0358991131226542f686b30d86143c405821510a6072c1b684ec839726440358989132a01043f6899310521432035c06b02fb26644c884f7132a01044c486c30a1e1b1c20c8b6112d218dc2c587850f06246c0ab817d0c3d01ae1538b111312280c5938beb173a02644c6899100822524297809d01b2135c4ca883107a223942c8881b054625d41ba8c0308f6122c41082a91a1201ac361850f03061b5465b84a71112228c46985cf0342072c2228c2b052a0a2c28a8d1d0586349454784ad1a8e0a720e5cd09162226245018b27054e2fac04c852f013a036426b8c0308f6234c0208c2b052a0a2c28a8d1d1a4a12b425781ca80d726244c8806b1329)) (q (ReplayFast.packedGroup 6 0x9e452389910c6e25ac0f0815301362934438817502e604ac0ad85190ca905d60f0815302ea04ac5384175948e165a0b3c99502be180c4c8415f888601420a6c357150102d64cc8839016903f648f894301f9052e46b8166828f2654233825d09ae30c446985d90d7a36ac68e8094828b264c25a8a7e8287259c4cc41219612048443641279326108c0e48145059d049609080fe82371df44cc4119807a2fac593825d12a606d4389818f0105040638982d303421b5a06cc9910efa13dc06c40b19a0e30c466580b1039605d207ec637139503be27b851d0c6a20a40c980c081b713dc2588aaf0591033e37881c0812b079c6cb897b090a08f456d8095132d03364118970812b1c640fb81bf01c606cc11a8259072e169404a8900817b27f40a5835f05560cfc1b140b59332250c208408f811e2662048c4d700f9023e4a1879c8047008c4c7408d90f60e12043c091011e070a01ec03d0261008e4b480231312143c4ff898d0256061c232402392d218dc4a180230d86021c31b81d90a4209ec3704087816a24344c68251007a01e442185ad11da28bc24640238d8618dc02081d112d218dc4a180230b5a20e44ca4023808200f403c80b701b6023405e83170c6e1b0c4cb8087019e03343c3894306ae1b94165810102660b3c47680fd08c629540a381430f0e0c5c011801f15c608fc062863d12960504216881d09ee10bc218836102360ba41ae82e707621f64077889a81fb2634517848c81b7021c020803d00f2024c47686370d86265c1ef80cf019a1e1c05e831702660e1437d82210ed61e143c1848d059e07545178143029a2634093820508c6031411f8a55028218f44a58147052214ec0bd842d0fb2036c218811b1135033e1f683f9016d03364a1845f132902f6020803d00f2265c09983df0d8618dc4a1896b0a4602d43be87b90df602f44768995083e117a05ecb25070a0d5c3ae40b583ca1a72049c0b50199021e4a180930df6021c3be87b8810f250c04986fb132e08844b48041007a01e409986c30c6e0c5c04389430126265c4b48041007a01e409983df0d8618dc05e8387132a20e42d681d111d9021e0e880cf07060d5c2d68391016e10143b4808d161e03f4372846307ce0b3c52a8469018a050400f801b0782250c11f8b4912960d74198808706c60d842c9811b089e04640af8448819f1c7447640bd84aa010418b89430df6265c4b4807902660f7c31b8357069e0d342d68a070722049418486e514aa0b3c19682910a7610f41d882e3032205fa049c041007a265c09983df01260e044b480cf017a0d5c03c8637128616b447681c703ca07843b483ab131a17ac2f3854e83a307940f085371319073604e84d7113a161451041bb9862332c51c839b0baa2a9447d40cd819a070a0dacb2717d602bc16986d10343128c195404d97d6013422e8398833f1b0c536419d8136134c3408b81031b15240194167931a07841e5863102cd05a6020898f03c2265c281816907c105f64b4886a82f325ac383400b801607b43388beb0139056e1b28a0f0ec5055e04d8a4c806700cc4e840b3942e31142cf4049809210e45a68897112a244a056c07301ee0312038c3cb0c6217a423989c104f226340388166814b26344d1818d078e05aa038c12b0ec5019e4c9831701fd01464c7806712d201040ec8051132a00dc4c48285131a19640384067932a00dc028898f050a26344c4804113221fb403385ed13121acc0ab836d0d860852033c99304ce20a41124051931e26240338991105201044a48995106202cc37c88e5081e27bc27386cd05b21ed451b80ad00a2136c0ad898d014a08920adc9950082262435988d7092a201c28584c88167019c4c8881b1312143c4ca8041129220a4241818308f2129c47881d10bde1cbc62f40678166264c0ab82af062600dc12489890fba2644149898d16ee019a059c9951326055c4c489910d8613b2033c98d0262264c20f806b006e0f0c58b896d008226544188b65026e02cc19c86b70d62019a0abc0371312028c28c834a814b0ccc01b844311ce2ddc052867c8263262430a8990820700f44c740e983fe16845618adb10a21c640df82350366038e23f847108e9037629180288163341c618848b04da079c1e4897b15b612bc5fd8b511b2e02c206cc2430add02662ea809880f72dfc0ad807b033903464088ba88163341c61883c9041a085c0db8cb71a0e264c1458075042e07d430d40a78e6602ba04cc15b17de14540ce407592f62b6c38c8863037e11fc0d9823504b20e5c4808ab517f601d204ac4030375020e5938b9b0e662b6404140878ca211f2041cb2717f61104074407596a206d2038c041131223942f6824f137219fa025c49f03f2072c30b404385a62b4c057403780e200dc17e8037047e01c40208037049a2654418896d009626444a488e510221be40218833012a092c1228945151e0a02025c071006e01044ca8831132625b40258b4480e300dc12689950082020c0208991006e08fc15389950b2223944c78ccb1a8e09344188665162214bc5f5809d0f5a32dc04c88d7131a2e740c784811856135c618807d1472347403a89df168a2ec45ad86cf015e26ac06c82a7132a00dc4c78041106223941268071048a092c58a87ad11ae263403a89df168a2d6c14c80a7055e107c058808713da) (ReplayFast.packedGroup 6 0x26620fcc0290b5107de014836c83eb18dc4cc41df805224a20eecb6d1331076654d899883ab213c4cc41cf950a26620e5c9ff133106e65088998801300244cc4179916a26620b1c02907e1056e014840c82b3195c4cc41178a86266207ec943133103b63c1899881d729144cc40db8f0a266206cc839133103465258998819b00a420540c39332030c0668997050a263a066c9911332110c061815b01a62664221866d0586264c15e892902ba19f2061c991131a26642218249018619b44c9899512520abc2d7835906b60e72061c0c30193017c4c740c39332110c4cb836d13260d34331881b04920c6c06189970886092418d80c901360c1407680eb12b21344022898e81931b0c27b82bd132e0d34221881b131a17b4124831b01921b0c15c82bd132e0d34221881b0146118c0c18b01178e0edc4c784a707aa23dc09a899511ae04b420780db074e2abc0f4839301ae08cc1c386e31172315a064c30501921484068839303821bc457b8aaf0ace094c13982c9019a129411888ad0a55032636184f7057a0d34221881b039e09240c18bc7131e12a42538b41118224f44ca84d1077a103c1db89ad11ee07ec06d83a7155e05641c98193022e06e406440c39332030c1478b1d0606209405184f70d86060c580897700fd0346290851d0d8613dc4c685ed07d620944ca8af7155e235c36e85bb0b6e15d441184cb062901fe2538aaf00fe09cc1d6407f932213ac06c8660805300a431b8990805305e401b8103005101a61d2806900fd01de37d89dc8053263c0bc8037132a072c48f8993055e29cc18d8b6d0d22263401c80fd01a21b8c235846301960214365821110e200a409587b100ed00a60bc8037063626540e5891f16da1b2c4c98211055e29cc348898d007203f406886e308d6118c065808510e205044b4802904c626440b586c316b602ca014c02902f200dc18d8691131a00e407e80d108d6118c06586cb132608441d4810f083a0abc50c8401087e310409380a51452058c52f41cb839625a44ca88391232250c4c841cb81fa05e401b831b057a1dac4c980d100ce107c03c8211059e072c4c680390402118c065808503aa092c5058991035e19d42ce84f9033d07560bc80370ed6264c03c8029057a0c6c20f82cf01fa240c48580670396263401c80d10402118c065808502820844181840113ae049c16080b701c228a41e58a62839726540bc869081fb05e401b80fd02f21a444ca40fd83c22632014c029132626544c8876b01f905a668e865b17c500a601489950ed603f44c8402982f200dc03c841f132a20e44b382af0052072c09284730e2e263c4c681d50036007c095814b0e122ccc5ad816883ab05e401b80dd083e01e44ca883912ce11cc4c6846b03c20abc01481cb024a2b2401c81c883a702dc61c41d1816e18220e5c179062e00da0e4c0970c7d05e60bc8993132218dc4a18995123e25a441c8b3c8053264431b89430efa00a20bcc1c902f226443618637128613dc40d81831522129c48485450d2d072622180a30a460d2a092c125059d05e60bc844302be026c1a58991132608ac4ca4179932218dc0ad898d02f100a62918028833720744088528832318dc4a18969113202cc4c94175813e08da0aec00f0022096c1ce411d82ea263206ec1030261036611c8b8081a7057c0068013013e16ca068cb1b100502e64cc8993035e24a202fc05f132e26540ad85af1319017e4cc844302b626344088991132a047446b81910172017c4ca80d10e2e26640ad805f08860d341f8898d0bda1d9c0f7899103d22044291896d05b21fdc55387f90ffa1a9c44b844b033503464cc8443069a0fc40f4899306da18e413940b99332110c02f8249132a0d341f889910852109c0f4815b131a17b418d85230ece034406e809b008a02e44cc805f08860d341f8899103d203440ad898d0bda148c00080d315720f9455740d3932226342f6899a817302e400983b30b3201b427c80d9110a2a9c11687f10b76034a05ccb150ece26342f6834d02ba0e944b68ab10b5e103c49e83bd017106464c981af06d9047646080450e1d034e1f283a680532644139802880bf056c4c689950392235c2d789911332110c5a082f5069a24f41de871712da2044291805f02b626342f68191055e264c15c82f905de1e0408e8b1509a20efc1db80b901a6071a0e4c99502b626342d78996838f035c3d4411d875e2a3205cc96d0d6e204438b83d5069a073c1db80b9026a23dc0968a8d131a05941f287a902ce02b44ae83a91382047401d81e90a120afc498419193320abc4c9840f132905fe0ee80c882f7107c15789c91321059e07c8a6a82b701ac4c740d981360c6c30e830c818f032c2c680c080d725b403540c392922b742ca406b81b226440b3803d03c2056c3c087670efe1f9c3f7877b132601e418b80c701b2266401e815b0ece264c20f8167062e1dec3bf8781132207840a9809b11e6030c12483c3007201ac4bc890e818f268436086c302e615240198849132626642218167082607a40638639079e09a40ef40c79332264c20f80790886078457080b7013e031a0b9caa70d3a080c557415b81b226641428991132e0b0a061c1e102a6291c1e1831b00722c640618871169e0ea206cc9910c6e250c0ad8b2310261b0c06c415b878609240b3831b0072)))) (q (q (ReplayFast.packedGroup 6 0x265452a80b51321015e192803904fa262c085810303c2015c2af89bd00aa12ec211856a80af0a6c21185c8802700dc015805300b200cc00a8013020607844c98079064a00e411f82b1013e09f403781271296032c02d813d066212cc1d4855f021e01561e38bec80a700ac4c98037132a036402c81e100f20c9401c8063001a004c02a805700a62644065874d0066023c237812112fe0e32031c639005600dc03181290e9a02941d28257131d018e015899500c62b5c05a899080c700ac02c86390e9a264c01b8325007208fc13e899501b201a408181e100f202f437181c31322018c36180b3075217b40b8898e817b18e421a40a5806e264c03c8325041e0ab456481d701d6094202cc069005604ac01b81e1131e061c0b78229132900ae0348037020607844c98079083e02f44c7802b0256061c05b816f132a18e44c885ed08e62cbc41d88008057264c157810300b200dc0d781a7131e264c10080e5083e01a40f08079064a00e4167812508c6282c065802b173d01660a081031326107c052821d132e03341ab803703c2016403c8325024a0ea44ca80bd131e080407288e508c61c0c08b40a5806e264c081807903c203941008039064a107c0a0812500b20ea405e898f024e295c034841d08c610fc2cf80cb0222038405284b7132105061578992817b00dc08189930402039420f81e100f2031c05b8471006e040c4c9820101ca107c0f08079064a00e44b68b75055e041423181f903be0b3c23681c90196050405e40c788e200dc0d3896d0f6501a64c78151020600dc4ca8b5b03c201a4095814b0286089a034c037029e0544034899516b6031c4c84143932601e420f81af016d046e4c982110db60a5a063c1910d8501a64c984bd03c201e4192803901ca041403483a508c612e40ba80c709f2264440d8aea822f1eb41da8298820b264c03c841f055e0c5c09240dd8d9e20a4589405d931a07840948a86806726544b6811b0bf2264200dc81112da1c5c00d801d03ba00d40f7805d02360c6c3fb80dd020a1c5c4b6805d1022046c3fb87fd0ff200cc2f689950436241446f8179022d04164c98079020a26844c8410592fe152c05f406d80da027c060403380ba00cc0828531132100ce4c981dd03de03744c6831b00f200cc0ee81ef00ba037438b896d1022046c3fb854b13422642019c03313422642082c1431329037618d801d0036006404d81bf0d0601e44c9405d83de077400e801b01ba0c6c0fe898d00ba13140df81b680bb07f44c681dd063626440f78035003a006c00c881112da1c5c4c7811f1342062c25484a712fe0174373891d132e1c9c10385f316b621a40b8854b110200cc4888105036206f417f82f90199081e5538a8d0a920004231891083fb077418d899103de20444b687170bda105c19e898f023e035c02f84a7093226520f7c1dd03ca25b40f58aa7132107ae2f681e1131907760208037132a263c2d78b16837f27bc19e41b7807207844c980e500f20c941008a4082e307840c5817081a7057c02f844304920c6c06981b70606028433e80b90cda26420dbc24105862642022c44302be011458e8b5704a6030a0a2c9530085039600880170289038e0f781b7073d025e07181bf03d501ee0f4866080d3025c034402980f600a40fe4099813200a407240ef8eda03ba0ebc0ff040d05260a48036820b05f408241898e4e0622084c10903ad059e0b389888243077409089988487107c12140ad815a2622019c0331311094620f84211331030e061815e82eb05d40af40b58e9a02d2033c06702bd06ee46a88068287050c3b941b58b4a075a0bec91502bf057c01b400b801626420a3c81b122e31942bc40fd8bda2cbc609840f15ee035c33f40d1847a0942046c08d071102564ca807d057214c41568993048205f203ec07d055e03f203ec0fd00a3090416182f700a2118c1208b3701460bdc12a80510136265c6d5807d01a230ac65b8103132a2fac4cb84f7076e2c9c4c9865b1a0e206c0c1898f081e2ec43e4873d094e1c9c557825d0f82168c4c68b9b06022c4c399814711f606d203ec3b7164e34740288c2b1326030c40d8183131e2ec40988b010f92129c01e872704ba2fac4c68b9b09ae01f465b89950e6609744c9865b00a230ac683840f03f60e9c5578b1309ca0eb418083c1015e06ec04a42358e3206ce42881bf046a038e0d980e284ab0bdc07e82b900a2069423140fd84821d3405a899481a3010407e80d1000e263a07ec0fd1319094e0d284d084830af456b40d193260abc1598531047a26ec50080d1132903f6120835704a61dbc12080fd0926095c4c740fd86ae03f4500425393260abc15980fd14010906120898e84a3075450041319762263c01e8beb08cd040e081813083af010433289948367075c01481b2818700a406140c9805203220c8c1911331008e0118998817300a405c405f8052017a04ac0290129051e0148146849f25a44cc42438e3a2662058c029016108f64a1899881d300a4074417d82fa266203ac02900e908e60148310837f00a40df42178052085a119c5451331068e0d18998846312344cc422d92d22662113c227133108ae014894484531a444cc417782ee2662112c88f1331087e3f08998843b00a4147421b849e266210ac0290f19081e3918998840b1dac4cc42038ae6) (q (ReplayFast.packedGroup 6 0x265403e898d0bda11cc05b883b188a2abc38d83e480ef265403e830b1319016e50a8bff00fa2e6c528898d00ea11c44c8802b17d6027444e800b185630c424580370636365c4ca85ed1556000c2398b2f0bb60c2c41d8dab162612044a982d31042016c5938af701361adc056405b8dae2d4403b803700fa263423885ed1a8e031417f86b700b501de11780bd132a01d4238807d131a11cc41d8b2f132217b406080370636026c5ab8077016d03063f48af701ae1c6c42b40bd999604fc05e813f05ca34744bd40bd97e22b6c0b085e5046902de4ca807d131a11cc41d830b165e00dc03985ed0d6e045406b849c816b1ef4084817e80ef03044ca407580fa26344ca88d70bda000c01b807300ea2c9c18d80f71322026c344840f03f6236401d8ae50b762bdc24e863513d501d60818077185601d203bc07d173629441eb870d17d6135c6158c3080eb01d46d58991000619b203ac075000600dc4c88077132a01f44c685ed12da02d429385250fe6126205ac96d132201f44c685ed0eb6264403e898d0bda25b401b86b700ea016c0fb8639188901de15781f7034e069427b8a1d06a602ec0bd807680eb01f44c6899511ae17b40018037017a01d46a3896d0ece03144c886b7052602d402d8b23012a05f4622871710261b0c27b84fb050608ec162844b0f7d01d60818a1500ea30046838beb196e02da062cd4712da2654060c07d131a17b429385250fe6126205eca1505a601f45cd83d702062fac14440b79b2e3474172807d173629441eb870d03da115c41081e7158628544ca8aab07720064469897b042e2b6c145871916a206cc1cb889f15960b6405b899500fa26342f680030d6606ec24b80e30c2502de5898bb10bed01d66cb8d071a3a0b9403e8b9b14a20f5c38681ed08ae20840f38ac3132a32dc08188d317d601d45d88732816b03dc04d875b157502ae3a680030a6208f40e581d50dc902a623980fd165e22bc57b81c6814b07a40e0409993221b0c11840938146143c0f8408b80061d3406c8adf011d00a61e9802881131acc26640878a0a000a03ec991010e265c4ca8003081e01f401b81e100e60c6c01c8021003e1b0c27b898f011229b439380a3013e02540c18bc71416129c4bf8aaf152a134c27b86c3000600dc414854907ce2bac41a8bbe8113000c06c812e810f000c336899080fb00dc01c81e10636055a03dc98f006e26544c681e100b204ac0aa814b0981019e00180370f22019a037c65b086501b64d58bef079203a2034c3350c5e02542944067883e1552031c0f902262682012c6bd114626ac09181ad0049018603c83250195016e58c810d157501664c6812b1781015e36184f700f500a64d5802880a7342468e81f2809f1b3c2a6400380062652015c03d131d009e5cd898d09021b3c0a2402595860032009c0470dfd000e009800304522632009c9910026264c4c7803d083e00dc03c8003131a17b418b82af020a0b3c013804f000600dc0128993055e019c18b8013131a17b423880a9060603cc015899703ee0694063404f8d6e105c02381d313e61b0a013c025002600dc4c9802708e2000c4c682af00ce0c5c18180f30152235c290851d0dba1eb4472899703ee0694063402b91ca1c12013c003131a148428e86dd08e500964c88003131a17b401287210e3e2a32012c003131a26444b685ed0eb6004c01b899300f2235c2608c13118a14fc4c38357107629f435b8317055e030402380c5004a264c20f8079059e04945cf40259326263c01e841f00f2024c4768087016e2c941c381a7034a29e41fa818101fe00943924013931e00f40098991000626342f6896d0e2e235c2d78997029a264c20f82af004e000c4c6896d0bda18e4622402785fe0332009c991006e026c050809f13260abc20f807900062634007847100261c5438d8aaf01ca06bc05c8a1d09a6022c5304013806e02840098471006e0d5c05c401388e2000c4c688d70f5a23944cb817d0171003e0518473165e035c33f8856801b2bb40d94003932a00ac0018ad7016a2642001c02b006e26540f0899300f20c9401c8991001a18e400180cb0e9a02d462286c30bea08ca001c00d0c7200ac4c8823d17fe00dc4ca80d900b201a40f0899300f20c9401c874d0452023c2d681d70242073c5648213098a2a640428cdf0752003c02c83a9000600ac0198d4700262654114874d1856365c665806902062fac65b80371a12263c0988c5d0352135c048895318620b4c23c8a39135629bc14c8171013208944708daa801f013c0368489011205ba006c02b132208f4081803700b201a40f0899300f20c941278053001a003c00880571416118c073811b004e0ea403081f50485014e4c8803703c2264c03c83250072014c031899100a600dc081802b049e26444ca80d903c2264c03c83250072027c33a84f900b6023c37181210b3a067a031c09f0195015e01b81e1007202840654053806e00ac127899501b205dc0474013805600dc0f0899300f20c9401c899501b2014c127801300ae032c0508991011e02540bb4057932600dc01c805900560c9411f827d132a25fc031899300560164029823f00ae00dc009824f132a036405082f702ee023c4c840638b3e264405a838d03b1015e019803703c6018c05080ab00ae0cc44e282ad00fa2642031c0370066) (ReplayFast.packedGroup 6 0x2ffc0058995000e006c6a38019005900465ff8beb01060042014c72716ee00a2016c39706fa02c2014c0070036057c55f87de804f009c003899518ba2644001840f03f5009e5898bb104c1009600380030cd900864318259012d00764c78bb1031e029a00bc5ed08e62cbc609883b0e361fa200ac003081e17b4054400d800e000c32d8d1d0002341c0818beb0036351c615809109ae079c6188ac307920032007ca51144230ac4c880dd015d001e0078991131e347401e8beb02622ec45ff8015088630ac0af865b000e030c00080d300be206c31c89e3034e341c4cb8dab1a8e01140c4834d164e26345cd84f701121e6c12e87331626073404889530642010c61881e700220f24106897b15b612bc0b4872b10c608e4255873b002e121c60382a4801f003c4c940178f9225dc12089c8800f0924221815f000e02344c6805d08c601ac12b84d8802b263c1248995002e034c4cb834d02be041400a844302c607a40cd8991000a1b0c067831b06062de40518b0100fe047a00bc001002e26440af8105081e1b0c27b881b05720144002801d002a011200ec31b0186094c1d788c1005e12a42b885b7028d005e0af81050042001c08e40158192057a000c015132e005c000898e802f26540168d97002a265c122824b045611c4007813117620bec11f810317d62c546658dab02be01e420f801b1a8e00640018317185632dc1f4802502be32dc1f48015132e0914125822b08e2003c126898f002e1a1c21d843f162a08fc0818ccb1b5601e420f8019055e0c5c615801d093e0844617882705aa347409d8107032e2c9409b8991004e04c45d88beb0036351c0f086b7131a2e6c0278a51044623ec02184d7009a00a2013c1c5004e04b4319883d0b61009e00a8997048a092c1158471001e09344c782af02be0c5c03c841f04220b5409d80170d0e041c592813514160ecc4c882d7087e04e4001840f04fe0bec013815f00761272013c48f00c209d418580fb00aa2632012c59d032a26345cd8a5113222ffc51081cd061634740488c311626059c32d80270d9e30bc012402d9322003c001840f002a265c122824b045611c4126898f020600c40cc8165005a1fa2018c6c30006103c1f388570f5211cc31980b31319005e00a8997048a092c115800f131e040c00185f3081e00b200ac991001e19b40014011964e2d440d084d4801f003c4cb80d3131d003e124898f00030abc0af800100be110c1a6815d0172005c10a4001807a057c03c82af0636006c000801b0006107c157815f0636264400889951322057c23880150136003a00ac9950095004610e8303034a05f4231816300ee02ea000c98d0402078401c8001002202845118b771116252c03084a9103a163404989fb132100060af8079055e0c6c14281e10072006c0008015013e08dc4a5806109f2035453686c313210006142801b000626540af803903c200f403c841f055e0c6c1d2807310fa2644000820f01760b5413b86fb10361f3c05a876d0f2e1e4c01883e700ae1c6c33f86dd155e0dcc2ba405780ae16ec41e866680af1ea45e9848f08e20c2a018c28500062654207876d07ce1e4c3cb815f063609dc1578079083e0b544c8803903c200c402b8a3d0e3619fc0a486dd06e611c4033817b079d015e1f3801b0032000c0af831b00ae057c18d809b17a60744341847107e601ec09988ed070d015e3d486c309ee07043198a6d106a272200bc05706b2005c008844309a208240b186fb03d207044c8404b932211c40af831b055e006c184881d08e620ec1ab8b2f0bda000c03c841f00fa057c18d86c301be2bdc3448852804b00a40258024805b057c03c841f0636110c00189f90bea17b40f583e7098626341d9820116b6282c40d80b7007201e40508a2316ee00b40308513095216340b640b7874a02d410781da816b0e9443e8991068a02ea03ec6c315ee200403e83f6811b0d641ec80070776263202bc057000e015c1ec83590776263202bc247016a110c02f89950bda235c1ac80f502c607a4123819b01e2005c00885b3163a034c06180a3132e264431c888307aa070458086c309ee015c04688b90dd62f1c32e8286816b26341e184430cf2034c4cb40ad932213dc361899f04f625243bc86f50dde09cc57b84b10a5902960d281a70fbd01f631c86350c66056c58180a480ef1bec0524063941601ca00dc01b132900d601b80390796052c5f382788037148c4c789910066000c00d8035131a103c0318997000600dc01c831b13de22043938a0b102201dc2548b7b0e4e282c00c80370952129c4458a8d00e6016c1d4407789ee1b0c36080758aee2362039c87d0415018e01b831b006a263401c801b131e1c5c4b6801900062394267807b065230cc1d4888d0766253201ac9910bda11dc474896d0e2e17b446380030ece20443fb87fd0ff22a9c353830e8037263c4c8896d000600dc01a89ef1022006c031831b11b2111c360898d0e8203f202dc0370bda07ac4c68b5b00b1007e32d81fe803301f44c68995045200644cb800300fa26344ca883111ae17b400f876d007d007e00c801e807f265c4c883471191007e4cb82c31321006603a8471132a006401b831b087e10ec4c8807700b62b2c056803700e60c6c03e898d132a17b41dc8021003e006405180b502161a2401f8472815b))) (q (q (ReplayFast.packedGroup 6 0x2c026404397620982003c9931322001c01ac04500860072010c9910d8600842f385eb13221b0c005803d103609cc27b80810069000e001899080030004055404d80020262025c001011500ce0008032808b00043a6404380020342011c00100450106000808e807f0004090403d800208f201dc00108bd00de0008232806b00040d1403180020bc2017c001069100b600082248053000410f402780021b82012c001040900860008202803f000456b401d8002072a00dc001037100260008008803300042e8401780021b9200ac00102b1004600080ec801f000421b400d8002036a005c0010a61001e0008ace800b000456f400380022624287822d000209940204001800226440038003000a19b44cb400582be002c050800d162a001411081a5012a027c0318639131e0f7c00386c3014608fc00c8011103a003c5df401182be001c00d800516ae006400580a1001a069404a809f00c613dc0be898f0d86028c2be8011001a001c00d800502be2d5c00184f70016028c08f89e3012a11c44e4873d15e1004644189f300b600544c6400f8fca016c4f4400d931e001c006801b000a057c361823f09ee002c051809508e214a440e8003063601a40078007001a265400d800502be2d5c11f800b012a11c4294881d0006289418d8019006a00440af800700360014361823f001a13dc00580a3012a11c4294881d00060c6c034817d0b2a1cf45784011932e20c40568635007d003e007817d0b2a1cf4578400f800e006c002815f16ae26544c688d7047e002c04a84710a5220740018a25132e20c40568635007d00360058095000e006c002815f16ae1b0c051810317d62c9c00c8c2b001a26345ce83d7131e00440cc8165035613c43f4805b003a005c00780151701005e615810317d6001c00d800502be2d5c593879b013a2e741eb84d71862176441089951b2e341c6a38003132e36a43328cb711a6007c56181b30e3201bc56d400f82be027c050800e802b00e44bf85808023001c00c800502be0c6c11f8995131a263c01a8011131e26344ca8005047e057c18d800700321c6c38a8a3d006a3062008c995000e006c002815f16ae14fc00881850bea1ea2008c995000e000c20783a6801b001c00d815f000a2d5c00a899480172654683800b08e2001411f815f0636001c00d89f906122074196843b087e000c5ab89910d8613dc008800d0ada143c5758549081e05ca006cb13000e000c0af80050036196c68e8cb707d230ac0818beb16ae2c9c3cd809d09ae30c435e81e7001a36ac4cb8d470032005c4c68b9d03c20d946cb8ac317fe254c08088d300de2b6c38c81b3185e043c3de4017800e057c00d800516ae0052008c15f000a001c00d8b57164e2ec412e400d800e000c33689908017341c4c780070006057c002801b081e32dc1f4831b12aa196c68e8b57164e1e6c0818beb013a351c615899117fe19b44cb8dab002e003426b8953131a2e6c61881fb0d7a2c4c0f3810111a601bc005816905162ec4008400d85720aec002800d02bd005e15c82bb000e006c002815f16ae2c9c4c783d71736003639385628017001c00d8d4715b612bc3958d9712020082002c007000a11c4001865b002e2e744c6802702062fac615800b000a11c44c78991000e000c0af801b0cda265c04d8017131a2ddc39380a509a21f7c032846c80172c9c00e8bb10e66002a002c00700062654207815f002e26340f08991004a263c18d8039001a026c33680ef132e0f9c01484ff0a1e1c6c002400d9762009400380030cb6005c5ce898d004e040c5f58c2b164e0074399800b82062fac00b8b9d14a202740138991000e000c6cb8d1d0cda36ac005800c804b001c0018995081e057c00b898d03c2006401280a30a1e148428e8af707ce1b741db870906362afc5058071131d00964c884f70d8627e40038003132a103c32d8c2b004e040c5f58017173a294404e8b29186202440af898d03c22ffc4a980011a0e332c00d8d470032001418d871b196e2abc04380391b2e27a458988810be62d6c1f3898f06ce130c02c84e901de1c4c0c98b3914de02840ce806d075236a4007c72700c500164c884f710361b0c0038003132a103c32d8c2b004e040c5f58017173a294404e8b29186202440af898d03c22ffc0008d070036351c00c898f1762063c01285f30bea0f9c55784c3010e13a40078c4d03262c4c53783c906ce001400b815f131a026c0f84005978e2c0418d803900b6001401b818d033a29ec5e34005817e365c4bf8be9000a2d441d6820d0b2236ac0744025932a001c4c884f710361b0c001840f002e057c4c681e10d2e2a9c3198635155e2f6c3d484a70aa2026c2bb8364802f26544c8800702be17b4361802508e20c2c2398b2f002e20ec3f48af7147a0594253831b17b600ec40d84f700ea0052012c007132a264400180251626103c0fd40259322001c0018995081e07ec3368997005a040c5f5852f013a00940138bff003630ac0af898f17621b3c5cd8727063600e44408a0b0b962c9c08c86d1036a365c006402d804a001c001865b1a3a0004683802702062fac615852f013a02445948c3117fe254c4c88043079207fc003801b1a8e25ec56d84af001606cc6cb8718804b26440128daa80170004683802702062fac615809d01222ca461883c903fe) (ReplayFast.packedGroup 3 0x2654002802e80030114000400980062644361800b007a00ec00c801f006e010416783ab007e079400940078b5a00644ca4001803630ac0108b130a5e00ac5f5809d00862ca46188bff12a617640018991003a028c0108033000e0c5c015807903ca011c34487550d6a024c5cd800117d61474290804f16261b0c6a3800b185600f45ff8243006a003c00f8017008227c40eb8d09059e0de440e80df0426084413589951b2e021459388d7171e2d7c65b8cdf185e0ea408081c30d7a234c011802d00a6332c5618009135601245f786d70a2a2d4456d8bd108a6086401889011b5609ec013401b93221b0c00d404f9322)) (q (ReplayFast.packedGroup 2 0x2f1a004c003003e00e418d81e10136055c0128bd3061221c44c9843d08a2084403c842304fd001e4c889950492012a002c045132a2644005803d0076040c002800d00220f9c0018991007a00a409b800b009a00ec00686c3132601e418b8001131a078462286970a42001c4c7800911da28ba002c9910016) (ReplayFast.packedGroup 1 0x1140038995000a00044c8898f0006012c4c68153078600e40b5800b006600f401d800900061b0c28780150a92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000809000080040008000000000000010084020000460000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000809000080040008000000000000010084020000460000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000809000080040008000000000000010084020000460000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 58, 77, 86, 91, 100, 159, 174, 187, 204, 207, 215, 235] 0x80000809000080040008000000000000010084020000460000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
