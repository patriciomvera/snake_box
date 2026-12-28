import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1656c3298)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xe615c29813) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ea1d432835) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x63e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x19226444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be3446784f)) (.fork (leaf 0xe21bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x102145) (leaf 0x1161f7)) (.fork (leaf 0x1822844e891) (leaf 0x147e88288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1528f4)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae1642b847) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x104a07) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21e434865) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2d45689d)) (.fork (leaf 0xe61ac31823) (leaf 0x11b806))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ee3a473867)) (.fork (leaf 0x11018f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10114b) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(finish h)⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f8ee)) (leaf 0x17e2bc5388f)) (.fork (leaf 0xba15422815) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235464859)) (.fork (leaf 0x106a0b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0xf21a433865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722844c889) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe619c32863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021c43786d) (leaf 0x129822))) (.fork (.fork (leaf 0x105147) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x15687c)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642b819) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043e861) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61ac3182b) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x118a2f)) (.fork (leaf 0xda19422825) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1d439865) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45582b) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1696cb29a)) (leaf 0x1622bc5388f)) (.fork (leaf 0xea1742c855) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xee1cc33837) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ca33462845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x110197) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842f85d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da39471865)) (.fork (leaf 0x19a2444688b) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de37c6784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110a1f)) (.fork (leaf 0x15629451883) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1548f8)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b633c6584b)) (.fork (leaf 0xf61b43584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2844f81f) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0xda1a432845) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x79072)) (.fork (leaf 0x1d22c454889) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 52 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x173ee02a0)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xbe1642b853) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1b232463889)) (.fork (leaf 0xf21a433829) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe619431823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234467851)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x18ff1862e)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xf21642a849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18622c41803) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19631c61883)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d432855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b45282d) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 55 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14d8ea)) (leaf 0x1622bc558a7)) (.fork (leaf 0xea15429815) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1be35c63897)) (.fork (leaf 0xf21dc33857) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce1bc33847) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722d454839)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be33c6388f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1538f6)) (leaf 0x1622bc48831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43685d) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61bc3686b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2844f897) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x17a2b44e83d)) (.fork (leaf 0xea19431825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ce38c63867)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x6d05a)) (.fork (leaf 0x1d22a453889) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 52 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x150870)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1021e43a839) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xe21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434851) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15787e)) (leaf 0x17a2d4598a5)) (.fork (leaf 0xf21642b819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1c22844f89d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x2023045e8b1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea35469895)) (.fork (leaf 0xea1cc32835) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1322240c809)) (.fork (leaf 0x15e2ac4582b) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x16bed029c)) (leaf 0x1622bc4782f)) (.fork (leaf 0xb215422815) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1021842c851) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19a2344580d) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba344668c5)) (.fork (leaf 0xde1ac3182b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219422825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12e25449883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b45588b) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 53 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x176ee65ca)) (leaf 0x1622bc568a9)) (.fork (leaf 0xbe1642b847) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x820c416811) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d232462889)) (.fork (leaf 0xe21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac33863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x2b9)) (leaf 0x1722d44a835)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023846f8a1)) (.fork (leaf 0x13224444809) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be344678c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x12789e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822844f821) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1a433847) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23a472869)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1d432835) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2f45682d) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 56 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(start h 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x165ec4298)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1aa1742a853) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39857) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca31461845)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ce39471863)) (.fork (leaf 0x11e23445883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21bc3382f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x17aeee2a4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021f43d85d) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d21a432829) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x103163) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d239c63867)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x10614b) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(inc h 57 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x16fed829e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23646a859)) (.fork (leaf 0x1021e43a869) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce35c678c7)) (.fork (leaf 0xd219c32829) (leaf 0x122894))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2744680d) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c436851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1887092ac)) (leaf 0x3643c85b0b416628849032)) (.fork (leaf 0xf21642b849) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3346288d)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14227c4e891) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045f8b1)) (.fork (leaf 0x1ca1d432825) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d439835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc5588b) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 54 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 61 6 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14e86c)) (leaf 0x17e2c45788f)) (.fork (leaf 0x1aa1742c855) (leaf 0xda19416825))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1dc33857) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da374668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1ca1b434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b635c69893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x610a212422843084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1518f2)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215c29817) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x820c416829) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1ec3986b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1a232462889)) (.fork (leaf 0x1d21a433849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619c31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233464851)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd216424809) (leaf 0x5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2b5)) (leaf 0x1722d452895)) (.fork (leaf 0xc21742a81d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x2023846f8dd)) (.fork (leaf 0x18624c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21b43582d) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1c22844f891) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a632c61883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21d42a835) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2b45288d) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x168eca29a)) (leaf 0x1622bc5588f)) (.fork (leaf 0x1aa15429815) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33827) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3946686d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722d44c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19e31c4784f)) (.fork (leaf 0x1de1bc35867) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1101a1) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e6f52a6)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b633c658c3)) (.fork (leaf 0xf61b435863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xca18c22825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x14224446889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12c828))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x73066)) (.fork (leaf 0x1d22a452889) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 52 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 58 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x172ede2a0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021e42c839) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x19231c62889)) (.fork (leaf 0x1d21c434867) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c66851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x18bf102ae)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b21642b819) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f899) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x202304588a1)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45582d) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 55 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x16ced229c)) (leaf 0x17e2bc5588f)) (.fork (leaf 0x1aa1d42c855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xce595242))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722644a889) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc778bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043f879) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a23346288d)) (.fork (leaf 0xf61bc3582b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xea1b432825) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b4558a3) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 53 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1776e75cc)) (leaf 0x1622bc56891)) (.fork (leaf 0xbe1642b817) (leaf 0x20230440841))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d234464889)) (.fork (leaf 0xf21a432849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619c31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x2bd)) (leaf 0x16a2944a835)) (.fork (leaf 0x10815d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19224444809) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1b43582d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e899) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23a472869)) (.fork (leaf 0x10f195) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1942a835) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 56 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(start h 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1656c3584)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1a61cc2b853) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1822e45a8a9)) (.fork (leaf 0xc217c2b81f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ce394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de3446788f)) (.fork (leaf 0xe21bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x103145) (leaf 0x1181f7)) (.fork (leaf 0x1c22844e891) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x17a6ed2a4)) (leaf 0x1622bc54831)) (.fork (leaf 0xee1642b817) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1621c418811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x10a17b) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19e334658c3)) (.fork (leaf 0x1d21a432849) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c638a7)) (.fork (leaf 0x11518f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x10314b) (leaf 0x5702e)) (.fork (leaf 0x15229c52889) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 51 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 57 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x16f6d729e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646a899)) (.fork (leaf 0x1021e43b839) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219c32849) (leaf 0x122814))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1b22844c889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea394628a5)) (.fork (leaf 0x15a2744680d) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c436869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x107147) (leaf 0x2023fc7e881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1568fc)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1b21842c857) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043e841) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da3446688d)) (.fork (leaf 0xf61ac2582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4e899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1b432845) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 54 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1696cb594)) (leaf 0x1622bc5382f)) (.fork (leaf 0xba1642a815) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3345686d)) (.fork (leaf 0x117197) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744688b) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16629451883) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1816fb2a8)) (leaf 0x1e22c456831)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19a32c6288d)) (.fork (leaf 0xf61b43582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be27c4b81f) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1a432825) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c63867)) (.fork (leaf 0x16228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22e454889) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 52 7 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 59 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x151872)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xb215c29847) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d232463889)) (.fork (leaf 0x1d21e434867) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17a2744a81d) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e234467851)) (.fork (leaf 0xf61d439853) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2b3)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x116a2b)) (.fork (leaf 0x14624c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b435865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822844f891) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a631c61883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21d432835) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2c45682d) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1686c929a)) (leaf 0x17e2c4578ab)) (.fork (leaf 0x1aa1d42a853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21dc2b837) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da394668ad)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f22e45a899)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718c3)) (.fork (leaf 0x19623c45883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0x128820))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023e47a8e9)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17def42a6)) (leaf 0x1e22c457831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b63346588b)) (.fork (leaf 0xde1b43582b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ca1d432863) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b635469853)) (.fork (leaf 0x1e61cc31833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x72064)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 52 5 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 58 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1508f0)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021e434839) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1151c7)) (.fork (leaf 0xe21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1422744681d) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e2444788b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c66891)) (.fork (leaf 0x1021c434831) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1578fe)) (leaf 0x17a2d459835)) (.fork (leaf 0x1b21e42c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x20220430841) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x2023045e8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1ea1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x15222414809)) (.fork (leaf 0x15a2ac5282d) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x16c6d129c)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1aa1642a845) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1021842c821) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x15a2744888d) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023fc778df)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x2022043f87d) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1da344668c5)) (.fork (leaf 0xf61bc3584b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xea1b432845) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e635c69893)) (.fork (leaf 0xf21d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2b45582b) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 53 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1776e72a2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xee17c2c857) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b234464889)) (.fork (leaf 0x1d21c434865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xe619c31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a473867)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e234466851)) (.fork (leaf 0x1e61dc39863) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x87)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2bb)) (leaf 0x17a2d452835)) (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1a233c6388f)) (.fork (leaf 0x1da1b435865) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844e899) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1a433827) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x10e195) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 56 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(start h 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x165ec4586)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xaa14c22815) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc39837) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1aa334648c5)) (.fork (leaf 0xde19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1e6394718c3)) (.fork (leaf 0x15623445883) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c6584f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e821) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x153876)) (leaf 0x1e22c457891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43a86d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19e3346588b)) (.fork (leaf 0xde1b435863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x17e2844f897) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219431825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1de39c71867)) (.fork (leaf 0x14224447889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 51 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1706d929e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e43a859) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ce33c63847)) (.fork (leaf 0x1d21a433865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2844e88d) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436831) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x188f0a2ac)) (leaf 0x10f1b3)) (.fork (leaf 0x1b21642b849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x2022043c841) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3746688d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822844f89d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ca19422825) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1aa34c62855)) (.fork (leaf 0xea1cc32855) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5582b) (leaf 0x14b866)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 54 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 61 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14e8ec)) (leaf 0x17e2c45782f)) (.fork (leaf 0xea1642a845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x19e324638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x121892))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422644b889) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44688b) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc7b8df)) (.fork (leaf 0x16629c51883) (leaf 0x14be9051e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3346588d)) (.fork (leaf 0xde1ac3184b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ca1d434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c69853)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc568ab) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x176ee62a2)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1ae1642b853) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b232462889)) (.fork (leaf 0x1d21a433829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xd619c31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c234466851)) (.fork (leaf 0x1e61d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x85)) (.fork (leaf 0x10f1a5) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xfa1742a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x2023846f8d9)) (.fork (leaf 0x18628c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c6588f)) (.fork (leaf 0xfa1b435865) (leaf 0x12781e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14227c48821) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c634c61883)) (.fork (leaf 0xd219c31847) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfa1d432855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2b44682d) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 56 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x168eca592)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xba1642a845) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc33857) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1aa33462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5983b)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x15a2444688b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de37c6788f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10ea1b)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x154878)) (leaf 0x1822c456831)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b633c6588b)) (.fork (leaf 0xda1ac3184b) (leaf 0x12589a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f81f) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1822fc5789f)) (.fork (leaf 0xea1b434865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16224446889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x7506a)) (.fork (leaf 0x1722c454889) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 52 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1736df2a0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a232463889)) (.fork (leaf 0xf21a433849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3d479873)) (.fork (leaf 0x17a2844e81d) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xe619431843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c64851)) (.fork (leaf 0xf61dc3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023e470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x18c7112ae)) (leaf 0x16a2cc52835)) (.fork (leaf 0xc21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1a631461883)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439835) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2b45582d) (leaf 0x1616bb574)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 55 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f86e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xea1742a845) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22644a889) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x104147) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14ce92522)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c237c6789f)) (.fork (leaf 0x2022043e879) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1da374688cd)) (.fork (leaf 0xf61ac3184b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1161bf)) (.fork (leaf 0x1ca1d436865) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a62cc49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c69893)) (.fork (leaf 0xf21d439835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11620c05803)) (.fork (leaf 0x1762b45588b) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x152874)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c23817) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1c23746d89d)) (.fork (leaf 0x102a03) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d236464889)) (.fork (leaf 0xf21a432829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31843) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0x12b826))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2bf)) (leaf 0x1ea2d44a835)) (.fork (leaf 0x10c15d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e639c728e3)) (.fork (leaf 0x15226444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be3446788f)) (.fork (leaf 0xe21bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1422744c821) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1d239464869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d432855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1541a815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(start h 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(bitC h 45 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ac61f842c86af2f0c2c9821086ab3fe42938ffa86a740fc2ff904086a3092c2ec434fa09e058c828434d9792291c1a5c94506690d16431886102810d064ed89d90281085e10b8bc2866b2f24198ca6914610cb64d389a917b90c864938bcc8633266464a899686272ef445982e6861f24345b08aaa85f30be45e243098a2e310c28c430793ba05020bec17d0f662f2a181cbc506820c0a17ec30317890ba62e88bd085cf2ef4523873a85cb2f0c0c8858b03a90b7e5e8885d05b72d9c5a542d9848a0c0a16bc45b08ae050a16ac4590c16112a108c21117850b3e5af8b1117290b360048b1b16f62e82164cbd116b22dd415542c7933632444cf42ab969e2f42154ca8b151a0502151c9ab134a0512150c73f17790a763a18bbc853304cc09a81428513184c05782ac850f30ec44042858c261732141c5cd050310041ff813e84ff0ff41fd813e84fb41c484041d783ae3b1213cc1d71d8509de0eb8ec084eb075c75f427383ae3af20cac1951bb109c60ca8dd684df06546ea426b832a374a133c1951ba1068e0d18dca84cb068c6e442558346371a128c1a31b8909060d18dc2835306a46d6423f835236aa11dc1a91b5108de0d48da6846b06a46d24233801636720dac1b51a9508b60da8d48843306d46a3420d836a3512086c10d1a5506960d28d1a8413069468c41a7834e34320cdc1a71a15065e67e8197033633ba103c19719d5080e5dd892884032ed41bf405f9772017a0ffcbc9145e326451941fd979229345308a3283f72f244e98a61145907e63b9877517b907de5e5890915d22aba0f4c90915d225020edc1490dd6272437041d99db2249c76d41d79d72000475d41d5841a2f0a0e5c08f010d06f66918d25013f1bd404f8bc6835336840ac8da2834736fc6e0819383262f0a0d0cdaf182e36c20cecddb1bba06660e58bc2832b37340ae8dce831336346c58d61181e358a005cd4f0016067c0da8d87031234ec6a58d5b001606d40868d87031236246b78d711ac2358c6ab8d49037a34e20c4cd771a623014699400b83aa075c0da8d4d033e34fc0d48d2f034a34840d18195033206740d08189001641fc83e8cb08017002c65f4189831233320d0c1a119ad06760ce8ce48333066467a4195832a34120d1c1a31a25075e6a78d5e83ab06d40cf810d1ae635d46b08d631a9e356c6a58d3d037b34ac6918bfd1a49065e0cb8cd9028e336a0cbc19719b906d66a0815b1a85067e08681a91a5904360da81bd033e066c0cb8cff1a0233e46768cef19d233740868cda837b069c68741b5834a34720d4c1a9034e068c68841a9834a347a0d3cd07000634220d2cd150292345a0d1c195033e340a0cac199032a33ca0ccc19d0332338a0cec1a1033a33520d0c1a1034641f483d8cae8347002c65e41a18312332a0cfc195033633c20cac199032a33820ccc19d0332334a0cec19d033e41ec83c8cac833f002c65d419d831233220cdc195032e337a0cac199032a33420ccc199033641e483b8caa8337002c65c41998312331a0cbc195199e065c0cc907520e6329a0ccc00b1969065e0c48cc2832b06540cb907720ea32a20cbc00b196d0656662818997723302005cbb5196500260048c65001505ae0048c630015058e0048c61001505860048c5f0015057e0048c510015001e0048c3d001500160028bed000d05760028beb000d056e0028be9000d000e0028be7000d00060008be5000505660008be3000505260008be10005051e0008bdf000505165dd8bb717b1050e5dc8bb517ad05065db8bbb17a904fe5da8bb917a504f60058bb3001104c60058bab001104be5ce800a825b2e64005412b970a002a094c93d000d049e49c8006824b239400541218f2a000a08fc791000504763c7800282371c7c00341198e2e001a08bc6d5000d0456369800682271b1c00341118d12000a087c68700050436342800281ff001c341800481fb001c340800481f7001c33f800481f3001c33d800481ef000c33b800081eb000c33a800081e7000c338800081e3000c337800081df000c336800081db0024334800a81d70024331800a81d30024330800a81cf002432f800a81cb002432d800a81bb193c00440db8c8e002206cc62d0011035e312800881ab169c00440c78b460022062c49b0011030e249800881830ed400240bf8762001205ec3af000902ee1d5800481730ea400240b7874a001205ac371000102ae1b78000814b0dac00040a386d20002050c3650001022e1b1800081130d7c004408586ba0022041c357001102061a9800880ff06a4002407d834e001203dc1a5000901e60d1800480ef06840024075833e0012039c19b000901c60cc800480df065c002406d82c20002035c15d000101a60ad800080cf05640004065818e0012031c0c500090176061800480b703040024057817a0012028c0bb0009013e05c8004809302d4002404781060002022c07f0001010e03c8000807701cc002403580e20012019c06f000900c60368004805f01ac002402d80ce0012015c065000900a60318004804f00d4000402580620002011c02d000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x23e20b0c161165516865568bca8b3f2b6c5e6416382c62e322cbcad7179916560b5864c820f041c5de458f8e762ef22c6c73d1779161e44f8bc48b0b226c5e242cd94ce0b321bac00106e915fe5178bc88af728c45e444eb89d62f2a2b8c15902c910962128bc6885310a45e3442b88562f1a217c42f178d10b62168bc68adf0524043410182022ef2085c10b1779040e0818bbc820b04145de410982122ef201bc147006d084e1098bc2876f00141db44f189e22f2a289c5131799146e28d8bcc8a3314645e645178a2e2f322b6c1610b59083e1078bc283e707cc5e0456b83da2f022b4c1ef178107c60f88bc08acf15b45e745658ace2f3a2b0c56b179d156e2b48bce8ab305643ce4361800e0d822abca2d1791153e2b78bce8a972abc5e5454795622f2a2a2c8011781150e3fe8bc08a832acc5e5453f82d62e5229ecb4f17a114ee5a48bd08a732aa45e5453396a22f42298cb4d17a114be5a58bd08a5b173c5e8452985fe2f12180c3011789149e0a486e08a2b22745e2450f91322f12286c0090cb108ee64b896e84332f2c5858473081d010602086a71781069e11d82191b2a365c6c68d8b0312069c10c8d951b1636343b541a7977a04ec6bb8d7d1ace353c0d342198432143428782191a9e069c6b48d51041a12540de8209033612bc1038ce717e233a2287c2191ac6359c6a781a68a1b35846b38d4f034d07ae0f58bc08a172f2452181fe8a130ee41dd813e8a0f2f3430d8bcd03220682282cbc3038a062c0ea4369977a1a841b44503979228b464b840c899f2f245e784cf0ad50c3e1878bca8a0329a44a2899e89fb12ac09f44fb801218e432c44af895e33ea116c22d208913e61169042843308646c141bd837a349a24ac4951a6913d60588347055913ce1488c19052913be5e48a4707a228bc4a5814089db254451744e99d3e06a474e44e79cda392c72944db9e5626b479644d3977a040c604810089a322ac44d44cf92a228b2266cb210b1a2f32034c06900ce0752263c61b01520ab2262c47917920c1c0ff4215842a2f0a261cb5f16b22f72258c61b05590cfe15d82b484671a5c4b541a991b20cfc5e241a38a2a2f320d0c59908f905f60a3868c82f705ec0be8bc0833f27244e28140832b116422a8bda821b2f245188c9b1459002e0d084b1032a068c0d28dbd0352002c6a7810d1aae08cc0c48d6a801708cc0c4819f1ade36140058d9e896306746f341a19bf637e42588de9034237aa258c1a51b720994138823f833a37920d2c23f096208646c281a5033e35c2258cd9b043236046bb8d991b1a30446c54219834a35b46a781a7832e354a0d2c197021a35620cbc2190962130c0d281a7095e065a261c1bd1a5112c624a8d36895f33dc35d8cf889433aac0038eac893b3b9c0028ee889372f2477a89511ded12267d88a711f650d4e1a98bcb202e2c3480a4353a02a0fb480b422d845a4104239903e845b2f2c1169041091240fa116c35317a10706830816b20c506d6834800920d5067e0868d5d036a12540cf8d3a821b08b40e081bd0219070624a8d38837b348c0de8bbd013634920cecddb0382376c0ce8bc50fc237720e0cbc11bba07045e741d99db607645e683991db112665e48307028225345164497830e086c10a44959a6202cc69944939e4a3ce479d8f2b1e5a3c7c6238f1689231a4c39d448f9296291c34a896a891b0e441dc837488d32f444e38468859729cc49542c5856a0ab4054814305960b145ed44098812122e0548142891317ac241c473179511fe2e98bd088fb0e5c288419983321f845e2447b93962f22239cb650bde2f42236c765028911ae1238249027d11a65b08a7f16a1119645b83231781118e3a08bbc88c32ffc1494453978206c4222cbc102e6086c0f84443857a05cc14a44398bea0b041484423979615e425484ea8843148c2928142883f0344069813e883b130425f813e883715d42be8bda882b2f1c4868a41138e2d8420941198eb604643ac441393ea2f1a208c5e7094e1762207caab179510365198bc888170af415a4409855a0acc0398407857e050a202c09902050ff6186832711350fee7fc8aed1ff50fc651b8bc887df0a3c5fc829287db15ec5e743eb979e15b4622856687d32f341c7852307cf146c60e851486c70fd41b143e594b6299c5ee43e3871e119c22443518c260d421efcbc913be28b2183c9df060d0f6e5e287dd10c2226a1ecc94902810f465e489dd07a10f5e823861f20910f464a48a2e807300e41a68bbc86a740fc820835316d22f1a1e5c8b311350f1e60d8212878b0bb444f43c39c2e38b21dece5f058639821dacbcf09660ece2c483a0876327f45e343af979e12cc1d6c58b07410dce5e48a4706e50bee17d8bc487572f0c10b8c1d04210ea656d8c9115bd0e9e3ee83a58f4e1e721d1cbcf0aca31542b443a18aca2f3a1cfd02902c240aa1c2cbc9148e0e121cecf7d08ba3dfa1cdcf4f1ec9057e7de815f1f7d0dc68258370872724345e5438d989617521c4c4a70b9d0e165e4894506690dfe1b98bc886fb227c5e24373928a28c21a7c34f20a90dc61a7905286b30d645e3436f95ce2b945ee436d96f62dd45ee436b824e04a44b44369977a22cc39e436586fa0d921b3cb7b11ae2e821b2c91117950d8e2f385d086bf17b41aec24b0ba50d6e1ab8bce86b3)) (q (ReplayFast.packedGroup 6 0x1a165e7858b0d09118e34e876508c50fae5e7857907d51a265e882530bda14b2300c601179d1a1e3508b0b12d5163e5de8a510d422ef437988c10b1d1a165e781c9074118060e485930741120e30084828d07186c0c884f48d032f2c32186508b370b1c2cd467f92be25642a0467d9156197c451467b947e292c1b74679899a164c4cb46778562306c159467586660852339c7af160214e2338cbc10ad630540f9466f978e0dec22b842e8cdb143c64085868cd70af40c282b68cd306dc09f4667816602c43ac4665919a235c1b7466382321d6c08b864287530ea45e6466186720c1232fc7df0fba0502252c69702f9128e25284a3027d19760c685708cb705b40d585708b372f340c8861b0a0e267c4cd83990b36144232cc15d05ad195e5e386eb16e605aa32ac7dd074905ae5e3890d02d5194e0a282a312322682328cbcb0a82151c48487af0289193e51e8a4506dd19365408a830281192e48085a28c9323fc2464637950218da115c6130c3e14ea112c22504560b5a323c25b02c9191609f846b02c9190e5748aeb02891906256849f09662f2c5b1852e8c7f2404246409d813a027e04f8bbc8c7b06a419c8586856f0ad460382b6878f2f0c1e382108c6f240c24644fd895213f2202cbbd063e1012199c33306922f6a317cbc70c4a174404a83588b53233445385a88c5b0e541ba462b82ea07c21afc35f17a118a61bc83748c4f233445285868c4b086c10f82d686570c441958586897b062c2b844bb897a12ec09f45d18436087c0a145bd8132109a2dbc339062206b418243e787ce2f322d9c47914a62f1a2d7c099178d13465438a8902810b3e7c58f8d073a3dc47a98f5c82d72f1c5208412821729140b588c3059d04165de810b17f6041225ccf071e3512867838f208937128424d44af9cca39e21d3ce651cfd099e1338e4e873f38ec7274241848238b20cec19d1c1109ce6f78e0884a3067470142099bde380a0ecc1d9041209441398ece83b307647844209873e08242de8e90873f0e042db8e7a87030e042d98e668703099c2d78e5084cf099c25c8e3c84cf09042578e2e8483072c1338e18839706741208e0482930524009827f0395067611a819d1be1073e0e48bc50362073c2688bc0810f0524068808f04ba021a1a9c159151221841d340618c82018213ec63f0701065e0cb85d0837b065c6be81bd073e364a11ac197046a09f46bf422d86a608b224ac495045917361a985cc8c4712542e646219fee401a30bcff5200d18567fb90048c173fd480246099fa63f92303cfd31fc518167d082768c073dec7c845ff9ef63e3a2fccf791f1d17ce7a78f668bdf3d447b245eb9e4e3cf22f2cf291e7917867948f3e8bbf09bc789449d893a3c4a0ebce8503ad177674381d68b873a1c2e145db9cb639ba2ebce5d1ce1175671a8e468017002c71245d38016388a2e8cd7d0469065e2e881971aa917466a88d68836b41640da4271a0ae06d2132d05920b908fe82b905c834b06947064207834a382a005c1a50016383a0d3c2071be506962e8823f04e209940d381a51b7517461038df68b9f081c6fa41b5a0b606d21a7d04d069d08b681e822c8b9b40ec11644f9a07213e22e4d03709f10d4e8098352892b40441a94489a01a125213cd00b04f109de7d7827684eb3eb413a415f9f56057c2448fb682bf057c7e1426f9daa09ba24eced704dd09ae769826a84ab3b4412a449b9d9a09420ecc2730936127476581d91db9127624e8eea8937126c77c41d79d32075a2e1ce9b03ad08de74b823689d33a5411b420d9d260832250ce8f041109ce2de827309423a342748ea08943128475745bd9cee16de73185b39c9a16be71c84b99c5612be70a82679c0209060ce8dec846b36440de419d873e067413382411b66363c11a419d833a377a1cfcd7b04fb35446b2419b99d2066a0e0cce7033506d613e81b50382419a0dac1b520dd09f613e839f038241921cfc1b520d90d4e1cf902706a640721cfc39f2061125624a902506a6406a24ac39f205d09e613c902306a6406213cc39f205909de13b84891f7509de0af8fc684eb09d42448fb884eb057c7e2426f84de09d40ec8ee484eb1274779426f89363c02135c26b04de0764771426f893a3bc2135c49b1dfd095612a826b03b23b82135c49d1ddd095624d8efc84a3094412a81d91dbd095624e8eec84a3126c77d41d783ae09442748ea884a3128475b423784f208dc2748ea6846f128475a420d84ee08342748ea4841b1284759420984ea08242748ea2841312847584207840e09bc0d38db704a9081e0ce8de2837b06f41358251046e36d20dec19d1bc1066e1068495037a08240cd8207095d12b625c8bcd095a2a145e545ada03e133481043c583520f12141cbd10c1e0a0a2d5cbd10c260a0a0b2c159038a062c0b2448d8002253448f88f888c30524046808688870004246440b91322f12201c2bd02e61184221436386c62f421d2c15907490dae0c2840a86cf052404783f7010d0b660ac81c3031a0592004c00906cd08ee5e88403050907a65e2830d05b104a600281e8824f049c094823b06d5076e42b81da85ff1144601844a85f728bc5e441ef978a0bec61382fe83db2f040f68c1303dd16a644e8bc48193056c06445a78baa2f422d2c5cd17a114462888bcc884f109c5e345a38002) (q (ReplayFast.packedGroup 6 0x20c23282d7032a08f43878bc912a2056428d85528e1f15a4014872d168e154e2a98bc88d4b05b431fc31f0519154e523857e862f252432542e78ac207145e14239847208f40ca423f978a1a742c388ad05ce1cba06ac3270519031e04e863b178a18c431a85b50b8216e42e385530a920c5c5e0863f0ae2031c04080850cd9031e5e48bc5032a15cc06a80c717961464366817b14fe0c3c3528bc901ea03cc4ee823e8d4b1a743368b37068a103c4a589110e3a292435240858d3a021439146a5968e15fa34ec1a90429020642c833f05760204148463f80ce11c228dcbc5168e0c1c3ef858488e305945e1423f97922524268823f032a031c084863f0a3511be5e5814109a21a7218ec31d17850c5e2ba816d032a0c5c15d8296863b019c0b242e7807e2ef204ec63b0c6218d42da85c10b8e0b9c2a98549013a2f140ac873108de174c238831d02da15c2238c72b05ad027631d8bc5178202745e4809906250c762ba8bc500ce065411c831d03e600fc5de88ad05760a4a237c37d03522f0c237818b042911be10e85d108e211bc20d42e78b82171c39e863b178a0b9c2e98bc1036e1c3a173cbc502b21cc404e8bc901322ef417386a10d4a16145e18bc103661ce239ec72b05ad0c4e5de86a106251cee53f8b7d16a51c3e5e084650e1d1ce610f81ec8e6f161c0d482168e6700b410a470f82da1c3a398c863168e02642778bbc8e5f22ac458856a8e5b0df40d482108e5705a40b28bc282ff06dc0b3857102fe2f0a1a0cb7d06822d4a142cbd104be0a12243c4870162111a236c76308d91ca65e182d7030e08541128227032907ae0f580750ad51c9e5e48945148e15ea09cc28d00ee0a4209bc13702722f6a1b3c0af06cd0e265e885e7071106e60dc81ea8277062411a813b1aed1c963ef86b509491c8e0d482b48e3f2f1c38f84248e432f1c04c843d0bfa1c7e62484268e3b2f1c1fa86058bda109a2e7ca690aad16b65e181870436084a11fc4d10c95069e2d68dff17862f046f586ad034e381c70d41c1838208fa24ac1c1092916ce2d9860484f3070413c415f8b66057a24dc5ad0b9d0766290849a833716b4290819b03b23c8212ac52104a90e062d6819b070239fa135c52104d5177e29085de840f16b4103471b8b5a069a0cec19b0b5a06720d2c5ad0349099e2d6819b04cd09460cd85ad04a11a6e0cd85ad070239e2120c5ad033609020e5c5ad0336072a11ac5ad033608d20c4c5ad033606222eac00b0ba9188e0e08622845b070411645cd83821732244c1c10911182634d86088c0f1a6c30342758b6609d213bc5b31f4609da38cc69b1f9d1c5e34d8fd08e2b295429f4365921e0d945e3418f831e15c2389cbc5067607a2388cbc913be155a387c1eb006207c20e3c1c3038e04fa386c1d103a604fa385c5611856153a384c3bd1cd50e66446888902890c865e08311037607aa084c3990641041e0848bef020d1c1e2c5818d03a9170e05e8142893b083c61482168417290c10542378a4216cc34d81c11c960ef41cf8e69074e3a0c11b85c304d6127478785eb1e460e6c79c85f91e9a18147b086071eea182c7c586231f3a0d3c13a86df1fa20dc47ef85c91fe24004244443d978e02642fe842486bb2f44309835c887710ec21e82ac8e0b36343b58d8a832f2f1c7aa839d032d1c0e30d8191055d1c065e281c906720c0237ed00120060fec7f48fec8df723042a146f9978a0cec06785288def066c2d682411bfd1bd64a586f1948215fa377c093057e0a52374c19104291b8e19c82fc8dc33c7c7818f0a8d8307047f986c10c42173424486dd869e17241b886de8a6f2bb429b8bcc8ba722cc04c8bbc801716b42e986e11bfa1afc36e800a8dc3081c00546bf8d5a37a234dcbcf1f9212b47e545ad9b5e05ec6d841c18b5a2f3a0cdc19b0d7e2ef435281c08a43148434d8bc68b673e9c7d285b314ae2ef236fd05f03691b760d381a48db72ef40698311007a040a36ccbcd072e162428846d7978200f42bc817903d501365a18b3d0b2d00e60268039006d06860d08bcc8dab2c0457f81448da711d423b8bda8c57086c315466f8d6219bc0a146d194e2299422846738ce62f2a367c38f08ae0bfa09dcd8d0276362a34ec901081d118e01e803682271d74089875888272ef43b2869d082631cc2c6441388c62ef2105c6f30825012e01c804b006d081610582050a311b3658683ed87da2f2a365cbc300b22f0c2cc8191038e0752364c42106111b1e3b7876d17b91b165e781bb0af2159203ec5110a320e3c03e81428d8715cc5ed42f9978a0ce417c46c1a002400c1aa8fe71fd908c670882311c2514965e681870a4a0c220decdff0411065e7ae8f711f0d06260cb818903791afe0e0804103351af67858f1e8d7338444268e128d6f3fe45808ffa8d67041c01781028d632f1c04a845b06b11ab670882231c251aae5e081430ba200fc33846a99fb63fb2353c5e90bb11a8e0bc84f082370ec408d84128d3f0e54288469b9d8e0d9476445b39f4a16cc7d345219d8e243c764451f8a42147a1f3c3e717991a6601f8142829f36346c5814f02aa050a34ac55902810f9e1ca83e68adb08bc2b646939ec21a467ba8f8a8d1f3e2c7ce42f983920be2346cfdf04e33fc4800423f8c4612241a785c9047e0dc4138451f8a3e2f6a345ce3f1ca5) (ReplayFast.packedGroup 6 0x2f322d9c0f90b65146e284813f09fa146a2decbc70bfa16f22e7c5cf179118ae3158bc08deb1bd45e446278c4e2f122d4c5a9178919265e88b6114fe2d2a0a4c9c50c910336006814880ab0154066423d93ba08f2387c4a907e60de422143c1896e0f0224ec49d17851c2e3858bce89f716441a184fa8cdb19b45e2470790aa1e943ee85588c6f271431b4273893609ca206cbc914861032299cb7d0a651bf65b385308df712d425b813e8de3216429746df883a0dd213acf9d04e916ce2d98bca806f016401b45b38c861ebc2d044638f5215620d7c5b30c0d033606681af08c513b61fd8bcc80930124027829084030d94100415f9f0e019638c8f9902bd017652084ec80b7016c032829080af015c02e82908d872f2c7ea8fdb1fe61884311834f0dbe0dc42e486fd091118b65e4865d03fe2904316468f9eea1a3c13a469d87ba3c5a346cf2b188e3cb232ec9cb0cb919ee086865d87ea2f1a316c3f5178d0f664a583d88ba72f442968c4d0b4d0d065e181c9068117065348758820f041c5de451f8a3e05340a984208b5f394c734456397821a8437d4517979a162c28b8c4308e104ee5de8d630275157638b868c892f125c5e141f5807e087c0fa420b96ce082a28ccbcb16c61502203c2bd080d14462f685d88177144405d85188a8b15dc361453f87ea184c20845359792274c53285028a370e441f98628882b2ef4460841489df2f244e386f088cb12d43164415977a291c350858c87a32f244e383cb948615fa1ccce5f073239821b4cbc1062215aa042cbc9010a155a01dc083062629042d74033806600ec08042438196033409f417f8e2e3f7a04dc0b1062d001e04d80070b6a17140bf83cb04860f440b8836902da2f021e8c17117950f2e2e085c707950da60bd8bc91616103c59a816903fd0d062c981d485ff22bc583853e82ff2f245a1850319322f245a185c50b6a001c04d857f02d329042d783be825b2f241e8857f12960d1204fc0990829026e0bf800702b218ec5e285b50b8216e42e385c5177a026c4318b4709dd026e04d8bcb02e2027a04dc09b013f05945e1409b81362cd45e48bbd148e07fa04dcbc9177a119417f8169178a2ef404d85870352019c04f815906822f34096851b0a6904b65a9812d177a2ba4575816d17822334236867b06d105a60b481428a6b05b45e043419786162c3998706863b2f342c5851085ff2f245e2809b0b0e06a45e1858500ce0564002839308e22bac17f8bc501362f2405b831d02b2146c0b68bc085ff0bfc088830706822d4c228812d14e2151420642ff8aba274c22882ff0a6a112a2aecb5316fa0ab422882ff0a691516466867a8a6b02cc538846d0ebd11c65e6858b0a310e4e29a8aed179905fe0bf84650b8a16d4003839302fd11965e48bbd1686154c64c8502887f2f1c1bd830e879705945e143c1838a19721dfca49148210aa1c9cb43179207fc5248a41178e0264215433f82f614e2121c365061e05c41c9417f84862ef40ac8bc902fe0c1c5e48a4703fd0c765e481ff0a1629242174317889a3104225430f978e10bc5fd8428848716d42e28bc9000e05fc1218159060e29040ff424382b22f1c2628bc7013210aa0bfc00702b22f242da85c501de05fc59a824302fe2cd437a8bc884872f1c4a584ef0afe2ef45248099085508fe5e2865f079505fe07980ef000e18ec5e285c70b8a16d42e0823f01de001c0ac85b50b8a2d1c1218bc9061e026437a894b02fe10aa187cbc90dea2f1a121c4ef177908fe1218bc10cbe16145e4823f138e1bd2040c0f301de02045e2423f91662ef45e385d3085208fc1b28068848705b40b28bc282ff29242bf406980d22f2a003cbc9000e2f1c4e38a4103fd027e0e28bc2813b2f2c5b08a7f00d1026e459816d1781020e04d809e80071b540018142810322ac32f858480d3168463c8540800f01a42ae809d0c762f1431886350b6a17042dc85c70102001c0c58bc2800f2f140ac8571000e2f240bf850314d1001e5e0816f17962d8c5e584cd17922f0c2c985830b162f344a28a7f032a001c121830714d21ad44cd837f001209f2040c08100ce0a34147808305ce2f0a040c57102da2f0418780810cda06a419f430f97860b9e2c1819484fb193c33f42439792173a0c0cb6316a505fe5e288ab0a35031e5e481fb14c202164a7849880d3031c04e863b0c6218d42da85c10b72171c1738563179205fc5e0818105ae0b9c4a8815900d22f245e288b30a36154a034c069005600d41e3406985ce05fc5e08bc912a21c3c18b846517822c2c5e4818105ae115c4a88159178a10fc18e806702f6144453f8069190222dc13e8a490afe2d1c183866d0d2e1a7404285450486065213ec30f178a1c7c08083650062103c34e8b370cd901a61878bc912a2005c0078159178a146c2bf8a490e3e0d94100840f04fa2cdc1e0866d077e06a40348bc2863b15c418e446588e22c2c5e48bc500ce05ec232866d168a2cdc5a3830f081e15fc52483650e3d1c3e5e5817108e111960d482ac80d3014c0344317979205645e28bbd047e146c5e489510b9d08fe455817101a908f65438316830306040b4857100e60a3a0c0cbc510b206042b880750d3a19b20bfc2e7047a2f1442c845702fe0b5c5e185d1031608fa11ecbc912a22f14352816d177a15c4147828d00e6)))) (q (q (ReplayFast.packedGroup 6 0x10ec286872882d70e9c10640e394d21dba06cc03f020103065e785670b162f0a055cbc9128a173a031cbc905e20bdc17a80df01c6018c5e180c117a22f3c0d1858b0d0a159c4a884ef01562f2417b8bc3179e068c342895101822f4417a858b09de159c03180e301be05ac06c40ab97960d64055841f07821374270842482d7137c271842481b32f2417b8bc3179e068c342895101822f4403180e301be03643ab83f90b9d03665e482f717862f3c0d1868512a203045e880d9150e2a242e782f7179e068c17a8bc30b162f24342895101822f4403180e301be0bc417589df00ce0c1c050841f031a196c3bd816a81b32f2417b8bc3179e068c34280c117a20bd42c585670d9a018c07180df05e203645e489510b9d05ae5e0865f0949036603383650142103c20f817b078103165e88b630de1030606980d105e20bdc06080d301a212ec3078bc317921a144a884ef178e0fd42f685d8818312ec3078bc3179216941fa8bc70d0a254419f40b994e22994224408982e21dc2033c3f9138e10b2031c3b10c36018c17582f5179e068c0338bc30756162c06082150a3a01ec05c4067979e019c2c58bc280cf0ec40398bcf0346022406c861b018a2f2417582f705ea159c1d0895108620bdc5e781a305ea2f241d089510326019c06982f102d606345e1416b85060d4c0b587250e8510c65e585450a1a29c40868bc705ae0eaa05cc0630172050c1d540c1818201fc0a143ab805600d41d543e3890a14321d8cbc305d60bc40c1433f9792290427782fb0cba16920c1c191056d046e26f84e3084d019e30d806681c301ec14a406781a2038417a82e105ee0bac17880d30f862f2c033811b179229a45e48503138e2f1c5e781830b162f0a0c1cbc10305068e25b84b5083d060e0318bc3092e174416b802b075505ae5348bc882372f2422b8467178e2d844e3890d0f29019e3e18bc100c62f245e884bb0b4a169c14184370862312432e8433086a120c0c18bc7179605ac4868a410762046c1f18143006a15ac0f986cd02f6019c19f85390006068a0c1c18302ce15c23e1cbc100c6128c33880350f86115c5e38723179213bc4a886c48f872f040a181eb0af22f3a37ecbd1138e1bf2399c1790ee11a363468f16854339642734225844a1ccc0ca429d854231a414e47c184a61c8a0b7c16f09791efe713824d1c511c267258e570e111ef60bf8ff08f7725344a781408cd32f4425386688f7301ec16b466997a2184c1b141bf837e19a23dbc4af03b1021e05783f7010d1ed62038143012e0a523d9cbcb15d201a2227c44f180e11423d5ce37077a38fc2d746a3894e17a435147a38c2613d211ac17102c904ee6a7823502751dce7208e530ee51e865e48a41033e0bea3cfca6913451e761938f228d472f2c2bc86a28f37184c1fa85ed05d231741af4799948e2ef23cbc85510ae0502382c4a70e4508d611a87048f2b2f1c52083b08f270724330479182f605e420741b9978200f40dc4785977a04d43c24487872e186c243478f841a39a473e43f387e604fa3c6c07b0285111e2238c4908911b3e16b86cf089a029c0a1420b84162f1a106c761041907663b081d889d31d8427445dd8ec217720ebc76103ad1e2e30d80a9089501c61c3837480df01c403781f08f13178c2ca4787978a18ec17c4785977a00fc08243f987f2272c5e34783979e12cc2b04781979e127c3bfc5790ac11df60c8851c808f011402384468ef71aec0ea405188a2014422345ef861619822aecf0b1e4a124c2f08f4d0bde3d842fc8f75035e3e2c30582750aba070216dcbd1138e0b6a230cbc914d229042bd440184b2100405684608ee317f4146453789062d8c1464393872614dc0a144ad895a2f3a17ccbc50e02302c17c45398a7232843b847759c2221447094773877a39a2001c537000514e64f889ef0a711dc64f889ef081d1dbe5e48a41128a0fc219dc0f101de031a001c39300050ace19d82b300e60ab22c4c5890a390a4e15e8292874b2a241d2476b979a064418e476585820aec5ed476397860ce40e482e48ec33a2c1918e88834b06946ff8e068ebf3d0c7a083f908f62f1a34ac4d10d291d6629c8ca1081d1d5e2418b6108551d563b88777028916c624185b10a79063e12384b7031d1d4e04c831f051a1d46618828a8e9f2f04020831f03e51d2e05b80b908591d2606080bf08591d1e5208a49077e02f42134745848603322d0cbcb0b42322c2a34221844208745ed40578286101c04b804980ae016c02480c883432f340d08599072e314c28943cb97920fd432e83cb178d168e47f819f0b451d0e5e483070aad198612286608e830264146473f87f22f1c39ec9c717911ce61498bff05291cce113822f05ad1cc65e489d314ca155a396cbc7085a2ffc217472b8bf61652391cbd10bd2174a2ebc5d71c96395a38bcbcb16c6103a371c3f90a0519d652089c714711996186866384a60c1232ccbc503921b8a239cf2b13763cb20fbc6811796190c2398c7b16e6152c0fb8911028a196421742e78b220b9a304c6650cc5181e5e1845908aa189433a452197960dbc5ee8b6d0b4109de13b852084ab09dc303420d841a0952103c2071c3d06960d28e208a431c5c304426f8e2e3f82135c26b0a4209bc78a471984d63c42193c26b1e1d0c8e1918bc1064e23245de407d80fa) (q (ReplayFast.packedGroup 6 0x2765e88bcb121a11a4324809d14fe2af42d18344833f2f2c5858a41121a08cc4e389c90c9a067a071c0e31791067e23d8bcb121a067a3fdc3230ff51de66c687791b1520065e8885905b508de72982368fff18641f14049880e01240a147fd8c361ff211ac24704691ff61cb877c88d704fc235823488e32f340c884708d37071409f805905c908a6114814282a7054c0a144939e16124c79284330bc23dd421286030d351fee3a880d48467252c11947f9800e14223bfca690f7604320e6c1b10efd058e0b18bdc838b07340e247f7832607520dec1bd0f5b1afc3bd47a1a0121222349cbcb0f5a2bac2a5468787b21a1a024c09300910d7605e8406833f2f2c585819f0f4e08641ae419f993627240cf83d9046518365e589c908f61a4c5e58b0b1936272423d8a2b12d61a5c3d087a70c191a4e08683d912961e9c306cbcb0a0e0ba4326821885d3092c30982e883f32b9457381f88ba718341f145ab8496174c2d5818b02ca09ec15b41c183820c9c34947f58c22064415645af91561e5c2c2436185a60d82278ce3f0b5e1b020dec273037a10c203fcbcb02ee0fbc03f84f08fe70af43f941c5838a04fa3f9c17707dd1fc642c88ab0b091fb64e38bc88fd714c4652852e856b2dcc3d484630de622b40c9828705691fa645685848fcf39a427447e5873e04ec1e1411d823a103a3cdc3270f351a4e7918692899b13345e747e38036006400e86aa8e7b3ce421243218c761cf45e84265978215e40bc8320836b09940da420d9c960832329c2a30ca61abc163468987ea1a223f0cb0315ca15020b6c16d02c91f6e38c8f228fb300fc0f646939e721a4a2ecc41d0bb10ca619487888a6f1b3424741b7836e14da3ebc5ed07ea0d423eac39b08661f123e9c7a90b411d566c687551b151f460c482088f373c8c3a2cf3908650a462f680990521177e5e48a610edd0b3e39282ce80073fe40018ffa8bbb004c00a87448b47252407b85a284d7177413541d783ae09aa224c5dd0bbd0d3e0eb85de84cb0d3c1324425884a1122392c4251ec510ce2128f60840f081c21941a5834a10ca274ce8309d110c670e8430818303045e646a38f362f422d9c0fb0b6510362068bc8853b0a745de44018d462f2a065c0cb08010c261848bcc895f251c392405f8d76017a0ecc4af03b11f3e2f68752800b36346c58005029d138e2718ffa8a5b17a429645ef835a17ba21dc43b03b11a6e0d78f8b0d351f36734816a8f97392c3b9438182f60a32106c38104191f2620185ed00ad1f1e2f385d28f8b17e47ba81af1f1609d40e0cfe7179a2f2c7ea83fb038112be13383bd095d1a4e212869304e91f063c282d68ad307c45f785688e5302cc3ae41a7834e10c221acf3708691a1633982a284070424101467188b61e2a1f4c3e90d55137e6c68d8b0e52053a0d5c10909bd05be0d5816e8c431f040ec4005800a1d522eac67103e605ec20744679fe2119c3108fdb1fae0fec342421d843a17523e1c26f1fe11f0627c84ae878737ac5e08bc31bfe1ab41e147379e3e1d820f2c3230e6d055e6c681571b150146227805103c91efe3e08bd082a3054428f47a39d0213a23cacff907263fea3bdce1b08610ae605482b88ec33cd421a475f97a22d9c42f852e8e5305743aa4643979229040ff41f983f2190a1e1c2090785096612b8259027d1c4e52082fa8e0325445e446f7978a033c38942af98620aba27ac247031613d2147c28f18260a42378c3c31c811b76059867689f30f0c1cf448b85ae122a239cf2b1e5a11cc4db8bdc86e313e41b846d59e6a10d47ae46c39ee2057a245c451089a0e2c24546c19cfa0832167cf750c060b3c0d7869b84ea182c0bf8ff10d0b400424483a68be70e441ba427184961e8a0e0c60b02fe09c40e044659ff20dfc7fd43ff87fe11922eac31b0ad517260a0817d8d6a05f226ec4dd027d0a0614086a687570eac5e542d19cbe0b44730457182e215c22d3c39b0bf206ba2aeca6f14be0dba158c407056114e65e282450e0114de0b6818e8a3b064c24e41e783ce37aa275c15b0289138e5778af117b9137e4ce8c6f134113761408442897717241b8440d937e299420643d78ebe0f5c2ae447987ae1b0a11bc75f07ae08da233c3d70d81117e3df8d4f0ded07061eb81c083371efc6a7876103350e066a787bf070111263af85f287371d7c1cd419d9a9e0672133cd4f0f7e099a128cd4f04a110ee6a787bf0d3509066a787bf0481072e6a781ca8313353c0c443c38f7e0f0a21bc7bf0ba9002e3df800b1c6a39221a7c3d7069d0dc61eb8370886b1d7c7a544338f7e38ca218c7bf1c6110963af8f4c87631ad44cb43ab82f217a427543a787ae173436e437f8726056c36a433f834614da16cc2d7178d079622f814283472d8404c8bc6831b0e4c289406380c6068c5e740c18c361daa031cbc30182056420f82f505ee0bac178833f1792018c1d389c7178e29a41bf84790e4e0fe45e782e10d0a162c050856701320404216842701b60632060c2f505ee0bac178833f1792018c1d389c7178e0b84534872706fe11e4060894513be27740a0872517822f0c3428bcf0b16125c04c8bc9138e2f1c080803f03ca0b5c16c80670142107a1d3cbc914d2140a19fcbd10c1e18b42d242838f7e353c12883c30d7e09020c6cbc30c361d8c0c8858b0052) (ReplayFast.packedGroup 6 0x29244e38bc713be06c442c862706ca1cbc0f5821f0c4a19bc1df81fd012a1dac05b85d0804b2f0c2c585c70c76161c0d482e503061fd43c1804f015e0094038420b9792082c5e389c7148207fa10ecbc914d2133a105cbcd0086022c1b2863b178a21642e28bc90c4e29a41c28bbd128a19d428183df0af62d0c4ee8b35149207f41bd86b1101e20845e141fd83fa28f452289dd128a29a45e587e10c9e14842a0867f0f52259c1638307022217220fec8d7059904865e58bc50fe21fbc053c7b10e2d029605385c50b6a16e42e38bc9014a048409f844d000e29c404a857b021a2924215410f85520504183848c820f2f244e3850a819b02540834047979229844e9850280872f0c087808b06ca00542e285b50b72171c5e4863118ba07f410580cd138e2d0c4ee89df178e011c5e38593036215845e485790aea1b345e5871702f61ea40a083d9028e15ec0568165062e010c1df40cd83fa140a023c593036217142dc85c70c6218d410e8c1b045a0c5c22d8225000e084c28483cf07a6011c066422d815e02a43fc421d9052164c0d881cd09160b5c1e983170a0a02bc2844043808604fa105c1fd1792274c28141fd979229a20e6c21b03f9043e04583650c762f1442c85c50b72171c5e48c5d177a1fa44568bc306fa06a4105821d1686274c523822d0e0215ec53888290e9a1634087830702b2142414480af039a1132116c593036214642b08bcb0d9a14dc11642c5891e08b638b87a9060d08765e48a4703fd082e5e389c7041507f60c28214839b061416b40ad9786164c0d888291786181c16b40a7814e02b4038412f978e2f244e38643178d04862e380a508b601c2045cbc90116271c52081fe814b02b42ee408b81162ef41c2408b978e17142da8bc9128a29a42bd8a490132109a038c007027d00560458015179a0ffc00a8c5d0b7202943b58bc2802b16d42e2882701162f2400a8a690e022f1c5e48373177a15ec5248099084d005662e863b178a16d42e288271056022c31a8631105a0c3c5e38bc3044a06c45e48945085e2cf45a18375072a01c40848859025e317431d8bc50b6a1714413808b105a0c3c5e38bc3000201c45e48015085e277c1ba83851ac6116c114894509b607f47b483951fce042478b8e731f26197c11684cd009a04840a0811114d219e2097c5850a1e22ac45788a5035204bc0d481b108aa16e42e386310c6a13342c1821d009a00fc0c982c4825f08540c985970b3e04bc0e68bcb06de193c52d857a845b2f1c1ce8f550276126c0d28dff1c0e1dec72283c31c823964273800b0bae1e8c13585eb073617e48048bc3039a2f2c7ea8f0307f606bc193860b1e463ce42198f751f1609d40bf8ff12002122411681b506e209e47fe8fed1fb601940cb87611e3e3c2c3e586c0843b152410e82e6885f2f24220842f084e02645e34441977a291c0ff442f979229240ff41fd9792274c220830f085e07f45de4015802e004400a84dc8a33164c0e6416396c61cea045c63b1056209c5e385c50b6a16e462e808b104e2f1c1c280991779022e1bc8bcb16c60ddc0458365178a21645e489450c4e0e1453485cf177a15ec5a18b3d148a28f41df845b08ba2f0c0d885d10ed61f840b188d70c9e1484034851902f61b342b4416397962d8c3f08a3d148a2f1442c8587059a193c0b185208c0f0614303473b93a61cea417c6cd0ac1058e43981629057209c5e3882b01322ef41c2482d977a0e12415c8270b8a16d42e386310c6a20ac5e3837706f22f2c1b282389057109c5e48a49128a15ec5344239979225141c28a690b9e2ef42bd8b43166a0efc18f845b02720a340a18791007e08e43668b0b0ad606c45e14829978606c42c9881089a72ef418f803f09a5209e5e489c70c85108e5e58179084520964e38a4103fd19d64a28674829b2ef404a8475029a040201bc1c7006d208e04a83be8b472f0c0d685a2837b126c5e18dff1c0e06f216ec323049a0b742c24133894a0502064c45b014e04cc0644821978215e40bc85d1036215a23bfc77f17911f2e09d849b1c0e1dec3e5421d843a2f0240fcbcd072a12d4060481da0020e9e24483a68bbf177c5e4481b9782087c01f85d490332f3c0d885830caf15d42ad443b9c9610ea271c4e31ff115a62b48bc088d713f4235464b979e127c2c585668adf2f1c4e48656863b247c325423189660c72048c0910add08a67088e13178608c411448178e7e115c187481585ae0c3a409c44d14e2265a36bcbc1063e1b5a408c21f00a60f1a0b1c4c302c51be65e2830d048a1be2407c65f0fe120265e88b61101120361a2822a813b2f2404e8bd1138e038a258c191096118fe0bc863e901705dc145480989a214ba402ca4107b20bea2efc9bf0bbd02765e4809d094e17a431682e9138e038a401ca8d0ab11fde45985848fdb06a43fb464d94fe2f32306c24d048a08fa11dc39b0bf1067e4e3823a825b2f2c3d38a83081d02765e5819f17a22d84306809d095a14bc5e48a41025908ce0c28142813b18345e5819f161624345e48a4104660274283460d833e2f444e38bc88b47088410a419f833e31745e485a301c5067e5e58bc91482067c5e88b610fda1834256812d0a5d18365e58b0b14822434119809d0a0d067e5e4860d09662f340cf80e28c1b168c53485028b472f2c48689c70c19))) (q (ReplayFast.packedGroup 6 0x271c5e3832508ee02940728bce814b271c5e385e308ee029404c871f0e7e10ac1928b3516862f3c00387890d9a092c11c40e581d603a407380e5000e15143c440a5938e2f1c0528bc10b6a001c5e745b5865215f45e745af8d3e2f32052c9c7178e11dc5a180a5064a1e240038bce814b02945e385e308ee03ac07480e701ca026438f8365014e15145e745ad8f621182040c9dd13be2f1432f80808883001c220459f93be277432f4597901e2f122cacff10c2a20722c6cdff040e06f472287088b07271c324456d978e3d541ce84928ac30f642bd422d88ee08b22a9cbc30c4a085a2a8c64f0fa5153e4e38bc8818b2f4453f80c48a9303bc1ec84a48a6f2f3c28486008a672f3c28483a0842f2f0c10a8bf7042d13ae35c84eb04510c5618a85948a5f0e3c225c457089503260648bd0838313a40e04105807a0412296c3f50a5d03262688b6301910ebe38083ae8a4f2c2c05345218af2192a28fc5830b222f6a28cc9ab058d00ce019842a8a2b2f444e388088a1f120c2da853c8a173f9c55d8fe889cf2f3424f86c8855f392c3b942ad855e0ab2053c0a717950d9e1b3851a894b1f7c25244dd8cbe2f0226cc2a9128a0f7a25ec7010a1215ec0438798891b2f1437c8c2b0ded12265e884a70c761efa138c19304e22f0a230cbc10cbe150a226c30b0cc511065e7858b0966159a217c859115a18f2004cb1b00110a665348674819b2ef414c80cd02850026537800888472f0c2c586e88457184c1158419860e2f420bacbc102ea086c2b442638dca1bfc293426184c2098c2844417848a0c3437742d9803e006439f89c705b20c5a209c52d17a1104607e80fb0ea910064128bc887ff0f645e443fd800e1042103c2071c22069438d8deb1bd230b470943ed979a18745bf42b590aa0ad211cc4190471082e1058bc282670f6409943cf8d362f0a120c2410f9500de0088036804b090401243cd900a2f2204bc097178d04be0978bca80e3218403843b390222f0a118c231179907360e68bc2863b2a0418e43ad8b321ff21d5c7f117890ba61748bd0865311dc19442478fc22f2a0b6c24702d90e365e8838d0b4903265e8853d193e14ba04ac095019108d62558234872b007400c822887072f0c1e783cd0716174410940418082040a1c0c6bb065a0b1a1bec3071019083e5e18225041d0c6e5e783a1184a153a173cbcb14fe2d8c34042cd97a22f3c3f5852f179a12b41d942c597a22f3c3f5852f179a12b41d6429194fe14ca144c215040a1e3211cc365082e0e0420740bd978e0264213842b027202f40244233979617f45e58379084508b62be872a843b0ce40d48514843305e42fe87510e6505a60b4853c83c321645b1853c82a3014c108414b8a3e05440a5842083bf07840ef8102841f2f0c0e485930672082e1e3821500a608ca102c215005a0752100cbc903fb29a408641eb9842083a04bc09708b610aa0e1c19303a906fe2fe821881032f1442c80810b5d060639f89c70e5905a636f813e825f1ec45b1854682433ddc30181af0c16188c0da84bb091240047f8817f04ea041e1ce8f8a81ab120c2f6853c814b2c3c1f640938d9a1592047c245038605c425e408d861a17b4129874081172ef4523841280ff0424492844a80e31f74401406194fe2f2a012c7cb0d81001e003802480bf020c04c831280ab061410a807b056d011e42c818080671acc16b4025979225142e740078c762f140038bc1168e2f244ee89df0cbe1fdc5de89c7178e026459a8b430b6a171c4a2802517962c2c2c28a690fe203542bd817b1492103c1b2871e804b18ec5e2800717822f244ee89df0cbe1fc431d8bc5000e2f045a38bc913ba277c32f87f7177a271c5e38099128a16d42e3802517921614534857b01aa2924270871e804b18ec5e2800717822d1c5e489dd13be197c3fb8bbd138e2f1c04c85b5002a25145e185c50b8e18c431a858514d20ff42bd80d502720a44524816900ae0aec38f8033032a0b9c26c856c802b271c5e3837b102d001e2da85c7000e011c5e58179002a2f1c0128bbd070900560038047179616d42e38055000e011c2008c5d179615e41d580bf002a16d42e38107177a01fc0498143011a06fc0238bcb00be05e42bc831f03ea2f0a02fc1071779015631f81071779011e5e489450b9e2f244e38bc7008e0d941c28bbd01321c745248a690af5013e22b838b0da1011e00385c50b6a171c31886351792271c5e38a69070a15ec5de80990e8e08e2021c7d90285009618f8740800f00542e285b50b8e18ec5e486310c6a022c1b280430416001c2bc8575184a1b342a48bcb16c625140238bbd009e022c1b280070af21b345e48945008e2ef40128bc2809f29a423085cf0af62f1c5a18a490e2e04840bd87a917860f041838147027e023c3a3842b040206541c1831b00c2206c02f85ad05ad011e5e58bc90aa62d0c16240259792001c4a28551008e005402a80a5025d001e1058043011618ec5e28859002a17142da85b9179231743138a69178606c42c5821d138e2d0c59a8bc7070a25145de857b004a0c8c455804f007a00fc003845b1045001e0218385177a2f244e38bc7166a277c5a1820b1786162c0d8808b06ca00542e285b50b7218ec5e28c5d000e04fc04787470ba2050c2b485ad092e18ac03c81fd0409013e5e288ab0646) (q (ReplayFast.packedGroup 6 0x28c5e790091aee2f1c04c871f01b60214033845b08ae06241758f03095e010c1f1820e81bf0f84228400185ee0bd45e18265009a047406880270ab6107c0518001179e034c20e903304b2018c7f38bc91f2607e46bb81890936069400581bd1c8a175c6ff900900be2f2c1fd8f691faa0bc417583450b062f1c7aa839d025a064c781850306e603ac4a283071ac629241a98bc11bd60f0c02186ad103215f472082af054213a4224832707ae392c056817701be019a096cbc90002140c0758a4917960d142c18bc7025a0adc14484570301037e06f8d8a8347120c0d18426809b2f3c12c806303f235dc8048f6900be0bdc2c9804c85272f3c132825900c62f0c0fc8d7720123da402f82f705ea0bac35d829303f21ad435d8bcf04ca034c08e80d1083a09640318bc91f2635dc0c4849b034a002c0de8e450bae2f0c804805f17963da47ea82f705ea0bac0c9806d083e000405183450b062f1c7aa839d1e06140c26d80eb060e29241a98bc10786390415782a109d2112419385e5073617e40d781c11e2e0d5c312818085270d0402681d485072f240ac806b09320c1c19f8863058901365e48f0306e60a644a28d63178e0e74026426586e62ef211bc0a905b105ae08e805f03f209647b48373177a034c0688bbd1aee06240de849b034a39145e58bc9095a16ec30f81e11c6e1c2423484ff1fce40cc7c9800b0bae40241fd8fd51c960ef43d584e904d605ac2dd8bcb1792187c2348bc7095a026411e850301d612bc5248307068a05642d8813f01461c7a0b5c3c3073e05ac38c8f030ad9085e5e4849901ea0df20fcc0cf06e62ef2098c1310eda07e2108c48517b5067e3078510823b2f0c5e482f705e204745e38a41128a067c1f8411d979e047417b86010772164c5e4894504222f0410b8bc900be2f2c175823d07be15ec32f8a47177a107c0ac81330d76141210bc68917a1084608e82f105ee09945e48bcf097a18020eec61f0c2614f20b8c1850436085a096c2bf056d047612c8f6900be2f2c17b82f505e20bac5e7900906e62ef46b180cf00c604ec5e48d770526251411e84ef0a0603ac1ef8bc714920e74781804d0742159c02184af0132197c3a1834502b20e9420f8193056e028410a82050f72019a021c6cd09360694005825900c62f340de8e450bae2f242778bc7073a03ac5248f5507be140c02f8bcb047a136c53f8f931e2e3da47ea82f705ea0bac5e083c31c820a8422485eb073617e40d781c1166a2d1c021811d179625844ac85c9081e05ec3d4808c823b267c35d86b504221d0c0ee81710119013609d849b034a002c5e681bd1c8a175c6ff84ef1eaa0f7c075850309b62f2c53f8fe71f263c5c7ea84cd052e26844d2895f12b2013409d849b034a002c72285d7179629fc1fd8fd50a4e1a4c0968e370eaa2cd472587091c7e0a0c8198236809b0f0c72082a1089217ac1cd85f9035e07040268b350239070681982af03810a5e5e484990f761ad433c429386e62ef406982f705d62f3c2d58bd080f71abc28c407780ee01ec0f841ab915a06aa133cbc30b32075212cc53504b20bdc1788bd10bbe2f1c309838c84cb062c32d4259979e096425f84c1083e2ef4133853504c9099e2068bc684cb2f3c17886a284b32f4429a420b8d7613340ea41ef8a8231ec2a541c38af632742bf41bb8f62201a0d9cbc9148e15820bbc267077a05aa0b8c4630385045e79c87d481d305dc14940b585120ada013c0b5004e04fa039c1930e0d017e02f8bcf095212ac20f83851779017e02f87010b9e2f241fc8073177a0e12039cbc914d203ac52480d105e20bdc08b8bc701d2017c013870105ea0b8404c85fd0e420de409f81590ae205c43a18297179e12bc0398bc104ca00fc33741ab8dda0a7209bc4cd0acd047e5e0865f16161ec42b1411780be1c0417b82f109de1c8a074c7c717a1038e112820a81572f0c10f815080bf03a45de82f70d8a2f0402f88ab17920bd41d184cd01262f3c0718bc705e203ac64b8bc30c0202ac2578117060e1cfc0ac87dd0f4a107c2a1862912c206aa08bcbd10c5a0e22075c0eb179103a65e48a470695017e5e482f505ee1b145e080930aca038c5e382f105c217f402f828d09c203a45de8721149203ae4a2833081d305ec5e486c5178222cc3508a4703fe150c3ee87df060e1c8a071c2f705e22f2407189cb138e104a073c1a90672102a072c5e70cdd029e0a185d1007e0da2052c3851ac5025e08c875b022e0512021c9c7178e2d0c59e8b470e7e035404b809908561c7c4ef89dd16862cd44e38bc7014a029c5e0831f08ae2f0c0d986250086271c5e3845713be27745a18b35014a029c0728bc5178620845e58bc10c4a06cc18f836508b2115404c8b3d168e035400385750d9a103c2a087911036175408f874f05ae0e4c01e830707fe25ac4b78111147a291451480e90b7e172c12c80a107ce0c6c30485910a3e04dc07340e986ca103c5e18239052e21ec03982d30b0e147c0d482888087111402140e7866e0d82072c9df13ba2d0c59a89c7178e02940538bc1063e0d9422b8099167a2d1c06a825303762f0c31280e50d9a1e4440d8407052d03965e0831f088a1a641b440a786ca116422a80070cbe06645e28bc304a60c340f7830101a603441a1832f083a065428f85670ae61b340538238814b) (ReplayFast.packedGroup 6 0x104e0d2800a84e7117c720413b827609ca207c13b093506260c48272848313645e440a7835a029a0bbc24102ed01a603485a0841b0904106432f865e2f32141c283179d083e4e9820e861f0c3c334429185222f42131c263179110362208bce846f274c11b41e183c22f4217fcb7105fd102e3828bd0864b149c5e5422d864a08b21ffc0f10a910fe62c18bd08387070c5e4431d92860c721f3c00114d22f220dec13b03790f0e5e088ab0b5906f66ff8207037a0f0c739858d07e10f36534800083af37fc10381a7078639cc0eb83e70f450b7e3af82df079909962eb826487e31e8c0eb426584ca075a1f3ce450e110f960c4849a87af2f240e4830d0c761984534800080d7392c1de806a834306440d043c3801639142eb41dd83ba186c32643b9938e2f221d2c2210ad10e861968bdd162a268212bc0990bda095c3524331866201921cfcbc708ae10fa119cbc1179608cc36b813e871b3f9c7f4850b158a26821c4c5910a190df62f685e9178e240c5e5437584961a9a1b4c32d07ca26821b0cbcb08c61ea455f8546869706a419c866c866f2f24522857a826304c41b743319ed2065a197c60f08f90b3e26d8f171e060c9c7918f39084a3da47858f1f0ec20b3a18dcbcb16c629fc1738145191616ca187c0070a7d0c064a289dd063901de5e6881f00ed0bd604c877085e31974175c73f17a10b863b084350d1a12e2104c34904110b665678ad3134101a65e587a700d20b4e4808140805300c4014849c8583164c5e742af977a1bb4189429d97a2200465286fc852f2f3437d86d88527026421c4289978203cc0778b0b0d2e11820cfc3f5033d07ae0f581d4850b05fc2ca42838b02195a133c643178d00de09f8509007a00da107c3f9138e083c22742658e121e8a0b8cbc3035a05c2131ca690e2109664ef8262842f218419c8bc4842b00a4016856a841f115c5e341f98c2607e2104c59d0ba507e61fa848a83df05c45e1405580aa2f0a0e0c00114d22f22023ca7f008d06ae2f085e50d1a3c8a010cbc706ee00820d1cbcf0b2614ca0b6c13b041105ae0c882668043008400e8815178d05a65e5890915d204720abce070ef504b605b844a823b07bc5e54117978e065418740df8bfa1fca04fcb630c362f3453f81dc80fb081403e82148107020c04f40db8eb22f2a050c3851ac5024e085832c80ef06dc09f406b9cae39aa022caf715f62f72013cf1709b61cda011c48108aa113a000c02300be2f2c0228a7f0002009c5e4807700d61c042ab857b0e7e29240498373177a068c05088610f4e195456185a081431c04257874281270dcc03580a1008a1c0401383df177a107c0ac80da80d701dc5e38023004e017c5e58bc9008a29fc0008bcf05ee0bc40358ac3157a0d4c1b98bbd01a6034404980db895e1262049c0ef10c6277c10b8b530a76120c1fa85d880db1dd4275406b8046009c02f8bcb008a29fc049806d06ca028c034806b06e62ef2036c093008a140c39f80770046009c02f8bcb179229fc0008bcf123e2f0c17b82f505e20b8406d80d301a2107406f80eb095e29241a283070506068c3d3806c80d7017c5e582f105c2107c035833e81bf2c2c5e540db86e62ef2049c027004601145e4850313be017c5e58a7f05ee0bd417882e10126036c5e48bcb06ca01a42a5817b0f4e0cfc24c848f1779036e02f80231796011453f82f705ea2f24049850313be1cfc03b8001179e2f0c084837501b6034c068841f0c8a05640bd87bb0a8e15ec52481a281b70dcc5de4077979219d4022406d8212151c2078abd06ca05a2021c41d0fad009e01380cf0e4e2ef2013c02706e62ef2013cbcf1f2637fc1038bc317821ab46f5871b1c0e1dec7228d7703120f0c72082a10016175c02f82591ed20bdc06880631c961dcc274826b201201dc5e38f55073a045c17b8bc1004601145e782e100be2f2c5e180d301a201dc5e3822d04b20e747aa90091bfe081c00586ad1bd61c6c703877b1c8a175c6bb8189078639041508e4b0ee613a413580631fce2f247c983fb1ed23f5417882eb083a40cc06f85cf0af61cfc013806d056e3c0c1608373064e124c6b1804302ee164c0ab87ff0b45009e52480d101a6107417b8bc105c22f1c1168259073a3d5480480631bfe081c0058bc30d5a37ac38d8e070ef639142eb8f6900be107c01380a309b6206439680ad1e2e3c0c06d41178fae05b481985371e060c9c02140df928a2f2203bcbc9128a0802022cbcf17a2011426084bf083e01da022c04505ee0a12022cbd107ea2f245e383f90edd008e17582f105ea00040848bcf179a2f0c0608bc309620114011400185ea0bc4175811d00022f345e184b1008a2f3c011c6fb00460b9206dcfd51c820a8422481c10bd6169a000cbcf023a00045e884c1097e107c03bc727177901be03b806f056d013623681aa80873f5478b84db1e4617ac08b4001978607e46bb818920122f3c08e825900be0bdc17a82eb02d6099406980d100c61074149804d0002056403681d5042a2f247c9849b034a002c0de8e450bae2f0c7b48fd51e06140c26d8299128a0fe41838bc71eaa12941ce8bc10786189472082af054213a422483270bca0e6c2fc81af03823c5c34e80de80030bdc17a8bc302d60994026811d01a2009c2ad8bc90002253c2bd8a4903f203c4077877f083e))))) (q (q (q (ReplayFast.packedGroup 6 0x5ac5e680c5058227744ef81d50cbe064c225869480bb2f2406f8bd110b2013c5e088ab0c7a1ec45b186bb179e1ad463782e506362f341628b3905922dec4ee89df060e197c33e8559119a2b4417f80eb128a1112027c0df17a22f245b1885920661aec0838bcf0b260174027859317a2216404f8b6303220e5c2908331046e277c16780e7022220a418d830709a206343e9404f979a03145e48859013e08dc1788bbd0a6a3d545e38f0320121ab47c98d63081e104c6ff83c71c0e18942e882a7062e013c212845103d6175c224836f1ce602043d18deb064e05b41cd812104de0f6c1f584cb073d041e06f8bd1179221645de83fd178e06f45e683fb02c603144ee89df0d6a0c1c5e7900901d6292408380990696165c1a983cd03bd041e7aa8d63081e104c6ff8e07054e10942eb84511e06112478b84db0bd60e6c5e48bd11c961ab47c98859177a37ac0b683cb0de2394c166810706220f343c9433197a2216406286410a0d0b3e35d816a83bf077c1f942cd978e0e747b485f91fce2f347aa8f0b04de3c7c19880c8837b037c3568bc917a221647c98b632066358c20786bb03222f3c2c586af0d6a31bc6ff876305ca084c7038e73037a0d2c10f82a71bd61194228900902da1e8c09081ab058a274c2908fd5059e0e8c7f442c58b9e1c04162405d97a2271c02e82cc88132f245e88bc70ade271c37a851487d32f3424f86b107d10ff65e88bc9138e190a06fc24b01bd0f6e7ea8f69073a1f121d1cbc9128a2d8c1d143a59792020428142a78f5a04ea0f5c2a5054e07aa17fca4505fd0a1e1fa82d7062d076e37581db050e1b7206fc0df179d0d7e1e88e5281bf2f2406f894504010bbe27283a481bf037c5e68bbd178e0ff45e088ab16161ec414483f50c260c3c23180db06ca0d7c1eb82ef07b613121fecbbd01be2f345e38bc9128a184c1fa8463061e1ad4637836f07fa21641d143fd81fe2f1a1d1ca7f04c6002431380eb0aa212621b7c0010b6d06ee4558b0b0375051632782ff06dd037e5e78611179212cc06f84b30fad037e5e380df0ede31ba093c145024e19421bfc21f06fd09865e4894509dd0526309814904c20e8a170c2e11eb903f6703845e809b03f402643f38d76064c24e42238d76088c1e341219c9604821e8c2730d7e1bc2006cbd110b20a745e3800d1796031404f823687971bc422043059ca60c121bec88d00050dc63b0843e867b22b45af87148663136c3b0431d8fb60cf2137cf0b00710486378831c807310e401c41079ce60c12064d0331eaa2f1c7ae8f77020e048413a8fd704ee09bc064833080933c2c13a8439009107865e88a7f03c109e61b8900904f10c6e5e881e10a62277c26840ff84961a8a07cc0f901f603fc18d43679cea070473943638c3e0dac20443519c960ef4310433d8dc210ca190c3bd09e10c767298305877a1e3a142cf750bfe3e2c0d78275050900960a7802485df0264302428185e22f2212cc2590b2d05d65e0857902e907d65e6858b09cd074e18f81790af206c40fa414987ea129c1fe836281cb2f045e3857902ea0392026c04d1779043e78684a081d303a40a48007177a2f2407980f501ee043c4a6837d07960d420a4c1d3151605245e441d383a62f2407b80f3178e13141fa80f5021e0d9418e85bd1795074e4ee8bc881d3129c5e583011791037e23d89c70b4902461fb83f2811f1c042bd4073978a0bf4615852880af162c3be40499f163dd401cc74508661a3478f4011802200345e38321179229040ff400d801a004417981c10e1e02442358bc2801b00341a68bbc801b0044179800d03820eec01c82e30bfa03a402b8bc90c762f4400a8bc914d2140a006cbc9001a29a4281400d83422f24008863b17a21c3c1768c2b0092051c4ef82a9060e003c00681c11786164c02c803703aa01cc5e04049869a2ef2008c01104ba096c28482ef1786164c1d14011809207045e480110776037c255808f178500465e481c10092004406f84ab011e2f0a06fc40b10b20684140829d178e024428d40118092070406f801103a6163c5e340df978217bc5e14011802200340e38bc28093070412283d1177a0c3423e8bc70e1e17f4048809901be0a4c38684f301120c1415d850906ce0cf41d180390b02012416b86d306f610f2140c4a70c260a0223ec40b1792271c52081fe87a32f24205847d178e25141e8447d848a0704387809103a60eec2358bc283a71c3c0e0824501221c345e185930745024605783f7012100e60e9803883432f3430d81a1178511b612f830e88172f44125840a831b2b040c6443181621a0c6188702827704ec2188dff02d9071e0e3830d0cc107ae0f58bc288d313e43e644678e921d2c289446389062d8c23f4461979624243d940e381c62f0a22fc77b0d7e0622137c26f08ce11e2071c45b08ae038a22cc4c306da14f21d8c0ef0f760ec2225cbc11616112a22ac8b309211146212870885d329fc5e8862d14fe12b42288bc717a217b41744451979229a44a2810c88971a5c1e14445947a0e82220ce4b077a394c3f341a183422f320c4c189086237fc3e84265886e09921f8c413084a175c38483f0833b0f940ce44339e7610ca21fcf3b0e4906ae38c81aa88731c647924327864e06aa103c2071c8510d61038e448017081c00541a5834a390a212c1a51c89) (ReplayFast.packedGroup 6 0x50c2e88215078d039638d84251bfe05b437882a10f460e747f4861b1ed20814172849705ae048c6bb802509ee1e2c3ca812100b900967f48f691ff2144c02e838f0049025e5b181b10c36162c23880ad03520d1c04b86bb0d5e1ad4088814109a21f4a04bc59b134a257c4ac8673012d02b630d84710322162c161807d0b36056c4af89590d09027639f8b63178206c40c8861b0b160e5c28383b3037a144c256854d072616840bd87a90ad20c1c3128147062e02bc14b408194d2140a032c2990509011e0238bc880a706c419982210845011e00b8bcb179e009c1428859032e00e6534858b093e149430d8bc10362064414c8bc7059a1b8c1f486b1064618f403e401797920a140728a7f10b22d8c5e78197002e011c0568bc702c602641d587dd033222ac3d880390512009c0c8858b0c7a0c1c53482cd0602081432084cf023609640fb4047802e0a141d587dd033222ac07287b100720a2453f8b63179e009c2c5809d178e02045e483070662011c0a48ac10b4100e60728017050a2f3c01381b110b20eac3ee87df007210341a581e3084500e606283071791005e1428bc910b2189c01c8bc101ca29fc5b18027179e0bfc0328bcf032e0a1442c80271792189c5e080e504c22f1c53f8b6302c6014c01c800914d20e14075894501be193c33f81550b1606c41d9861b076a0b0400b83d5091505560f08ad3159e268a032c04f14d203ac4a2815500ca19fc16340658362148201cc2851792216431380e5179e001c0f08b7b14fe0b2401382ff03460394013828517922f3c00381e1018a277c80482ff1ce637ac38d8859034e109438487a31bfe189c1f883f9178e0e745608b7b0e7e3d547258a7f059240cc7c98bc103621ab41fd8b630322186c0cb8f69072e121c16784731aee3f542d087d10f5e1ea409083d9035603ec1cd836d0bf22c0c0d781690eaa00e45e48859115a0f140d985530da100e66b181d91e1a00e47ba8f8b1e0601920d1ca69128a0cb416c404f979e06c40138285009e10bc1614155958a2aec2ae831881cb03941428bc914d20e92072cbcb02aa2f1c5e78bc10362009c2c5828510b2065c5e480e50c4e1e0438081a300a607b41648a6904c607920f6c16517922f1c5e081b10b16014c00482cd14d218bc19b8381078d07965468ac715920ec415441a38e021cfc2e74053978206c40ba8165093e064430d83970b1206f421086ab0ba2014c0f24165893e186c1c7852300ad05565e78bc10362009c2908285179e2164003829d179103261a680de804f0a1401380c9179104a648c89a5025102061428bcf000e03140408bc8819329a41d240ad85322f22013cbc9179e2f040d88bcd050a216431381ed16c629fc013800914d2251405681ed179a0a140cb8bcf178221643138261178e0b344a28a6909b600240138fd516c629fc0b1839d1eaa077417f83fb1ce63c0c6f5871b0826069c21285d7069e1ab47b48f930b9e0e141d180eb01f6358c35a864f1bfe05b480486f105421e8c193839b0bf206bc064859303620ecc00382c1167a005c1d4848b050e0f843f68666819340cc22c8e4b02422c0c785826f02aa1a4403240ad80b2001c15382c704fa03aa02cc94514d2002417f8a7f16c6216406281e105920cb416386b5060e1ea42d08ae5156e2af41b440178b2606c40c281ef0436084c02c80ad015e0a9420e8165002e068a056c1bd062e02b4141838307a6111a013c28503da2d8c42c8bcd14fe2f3c0cb8bc10c4e09845e38163073a3d540ee82ff07f639cc7818deb0e36104c0d384250bae0d3c3568fe71ed2039406281e1059211444ef8b7b0f460c9c6ff839b0bf20b3c1628a69128a0cb41639009069a1ad46b1816d02423c2c0138f9301910b3e5e08579036205d45e38593037a0ecc0a1848b073e121424085f10bee0bba0f6ce731e0637ac38d8413050a21640d384250bae0d3c3138bc10d5a3f9c5e68197179e3da45e58fd704c22f1c7aa839d01ca40cc00484db14d2251416686e303da3c5c2f5839b0bf23e4c1c2833701f606bc6b1900909c637fc305816d074e1bc480082a11fe21e8c0bf82c50d1d07b63588bc7178206c40ba85930b9e0ecc33781430be217dc1c5820f004612141f08221078d03965e38bc10af206c41fa85e7073e0b34072862f17de07b2166ca4901d50b167818f1709b61e6a0fbca6917962c2c4a2807b03ed01e603c8568823b2f2c174860902390b0e35d82e4823b25644af811c81cb2f040d887e301c90a165e88bcf050a03fc5e342c18afa0ca2142c28517910a9e1a6804e850b2514534810c840308044a28bc8846f2f2c58587dd0fbe11ba0f5c3470861077e2078e07054e09441e8830483ab048402e41cf8c320e220cbcbbd0699059e5de8313148e0ffc37382d30d0d059609f841d02ce05920aacd8d1b1610443bb815503ed03ee5e48a5d147a15ea032cfd51ed209d40bf84790c2a01941d3819720021d847f884a11fce07642438d76809b03ec026405d835601741cd828480bb3c5c3ed805c80ab015416b41bd8152116c18b407f80fe204a0b5c4a30b5d048e09186ce82c70a042964111979a06441e3837f0611041e73082c31cbd037e06f804f179e2f4442c81ce81cf2f34325849f09aa11c202ec4db0e89013e5e480df17a2216435d804f178222ac3d8863d00ba)) (q (ReplayFast.packedGroup 6 0x277432f8bcb16c621642578b0b06c20c1a010c021179a009442c8bcf000618ec5e4829d0022157c2aa82f705e60bb40e4808709fa012c53482cd01321b8c1ac805480432ef41c2400d979200945e68051179e000c0088859053a014c0328bcb018a027c1fd8fd517820c447aa90331bd61c6c20986ad1fce3c0c01c8003178207042f78003179e014c0288bcd001a07042c980250022216414e8065179603142568b6302c6021c19c8bc10622072417986390c66153403780a70716115c107802307920f842828357006e0884051802101ae0eda01cc3e7059a01640d38779084a114480485d7089237fc2f7871b08a20e747b482f3069a3e4c6b1816d079600e402e4065810e2f0418881c918aa05d43f184fd037229a416684c90dc619ba029c34d177901465e4800300a62f3c0128007000617bc5e0402597a200940018011179e12fc260841f18ba0ce40e48664804b2f240088bcf17a2129c5e580250f622ef445686130006097c19c8bcd095a01445e38b730c6e290c37984550f2e076c32f82b50281014e534800080a32f3c07f8bd0804b2f245e08bd100060ce40088bcf18ba07245348001089900465e7800303920044012804f861a19841f34025977a0d3200bcbbd02ce2c2c35082af082a1a043ee8115037500465e780030c762f445e48025002e141c4a28bcd16c60bb400881c914d203ac0564017979e000c5e4802505fe18ec5e88b6310b200440e481e1018a29fc5ba8b7b13be277400b87b1161608dc2a3836115ca2adc55e814107b219f422584a50d2e06ec11181250b260da200bcbcf00062f2431d8bd110b20a745e3839d004a03140f0861f1eaa0fec17f8f9320660bdc17982ed05c600447ea81c91ed22f046f586ad0e36104c4a28385034e358c804842508a2175c0278bcf00062f244a28bc10c762f4401280c50e7e07845bd8b750c3e216414e8bc705fe18cc31c82ed002207242c98a6901f602ac0e680e3002e122c04d8317027a23341ea80b302261d7441786c705cd013e02c8a6901d60b3407d87791bfe05b41e5826b007201747f386830586047416c40399ac61cfc72581771aee02c415987850f8203340968180802f2f3c001863b17a200945e48859053a2f1c00b8087018a1cfc0f08b7b14fe0bfc5b182f7002211640a282470b420d940bd84430c8e00da00bc385177900460088bc707fa00e4008804f178e2f3c0018017179a07241d784ee809f2f3c2448002802f000c5e7802500222f1c03280170a9e0f5c06240398022000c0128bcf0c762f4442c8408802300945e78003039211b45e8885916c6013c0ee80e7179200940018bcf08da03140f08bd113be277401c865f00062f3c00880250f62013c4a2846d17a229fc5b1885916160144001804f00be17ba028c44b023e0f0c34a80df159a2b4455f899d12ba2ad201cc003179e11b45e88859009e251401281e116f62dd45b18a7f02c60774008806503922f040ba8579062204dc3f182ff05ae032403f80b30162170453488cd0071013e0018bcf067207241798053179e000c5e4846d17a200940628b6310b20774319863905e60b8c032804f179e000c5e4846d17a203144ef89dd0cbe1ec4008894505fe07845bd8b7510b219f453488cd01f612bc03883a0809f11b45e8873f010e07245e081750fc615e40b782d7009e050c1bd801509ae13942f881b903e204fc110838700a2030c1db405380a62f32038cad10d2901965de838480a7162c0c88165098e02d2012c0251791011e12d816e80730cb42cd4025804a2f2c01c804f008e2f3c5e6858b0322186c0018339039201f2027ca690cea2f1c16686e30d61011e0128bcb00062f3c0088009128a29a419c88590cea2f1c2368047021612bc2e7826301f609044ee804f060d011e5e58003008e017c2f78bc0808f011c5e58bcf179a162c0c8861b000600e453480250672072433a850301d61cfc52486b100f9011e02380251796000c5e780110012001c534833910b2042c4a28503095e03ec13189dd060e0aa4027c67d0f4a01c416488cd07420cb422c8c911586166c582816110a60fca023c03900062f3c012800710b20a745e3808717960bcc0e48bc102de08ca01ccbbd0699009e2bb85f708ee0c52012c003179612245e74017800612245e74003850a2f240018a690749000e5e48285008e37ac38d8bcf178206c435680171fd2009c0c8858b10b2065c7398f691f26069c01c84251faa000c5e78197050a2164013801700723f546f5871b034e10947c98047178206c43568fe90322186c2c58e73000e40cc03284091eaa0e74040873f13be27746ff81d7013a2514534838501d6358c0b686f105421e8c80480970a9a03940d48347065635dc01284f70ce237ac38d842517821ab437882a10f46013c1ce8f69003a1e540ea404f8ba201e408840259bfe37ac5e086ad0b1639cc22980248007000c0c8861b0b1612cc118832f128a0424131823d14d203ac04b4003a066019420480811eaa0e7439f89df13ba37fc0eb80030e7e2d8c5e081b10322186c2c583970a0e0ecc0de80230a2612b41c985a102f61ea41838147052e02bc18b82d5088e189416b84850ad214ac2be80528007013c4a28a69070a03ac6b1809702da1bc415087a3201203940d483470232048402e8ff9000613dc33841119782) (q (ReplayFast.packedGroup 6 0x8bc08d4065800601945e2405584ea0084023404f80062f140328bc2808f1f0c07f86a901ca3ff413c81b48083010439a8334806f2f244a28144804f03fc08583fb1fd21aa2001c003178500867b4839d0d85007e13a800d835e013a001cbc900062f1c520806f17a2271c4a282fa800b2f240fe400397922f3c002806500ee019473a81271aee0f946f48189084a1c243d183f1004e0e747b4801f1c960ce47c980051fd22f345e781c900de2f447818327000600145e6861b010e064419c8bcf052e1b2a001cf1714d20b0c1c284db128a1e746b1814501be3d5404582c50d7a032413a82770006127c7ea8021001a013a001cde917822f3430d8191179e162c05d859b134a01b426f8002804f01bc5e88534803f00145e68191179e162c0328bcb004e127c00f8311008e00dc03d8639070a207c30d8517013a107c0a58104803f00145e68bcb06aa2f3c24f8fd706723fa40938d77039201bc0328e75178237a404881a102ca007c060814f02120b0c1f280550312109438487a300be3c5c1ce8f691f263c0c1c284db0a021e746b180df134a072c0d7806d0242044a048c06f17a214d203bc31100f60ce40e481e901a601da03dc0d1019900860d787450116032435e82750f1e013c0108ff91ff61adc57f875480f3026408b85f500f100165e4806f17a204f45e58a7f000a3d544e382de800b3e4c09e8bcb02560e747b483fb00de2f4407c8fd5024e35dc1f2805500ca39d4781834f1c960ce45e781c900f601bc0328e75024e35dc781813d179604ac04381510d5a2f3c2c98f93073a3da41fd8bd114fe2d8c07c8fd507ca01541a78339039237fc0b8811d01fa001438487a3064e08ec0d780911bfe047438487a317960fec5e88a7f1faa2c2c0978aed014902466f587d1024209bc0648275009e3f9c36586fb02922bb42d0817b0c8e14241e7809102a901ee78b8a69128a136c1c285eb00f604dc6b1823b002e06bc21287090f460b140648275009e01747f38051058606d4163804d134a03fc1cc805902be3dc436a86bd0f1e04641288dfe82ab20bc2f983650a8105465e583fb17a229fc5b180f91faa0f945e08de908c22c2c0c48755025e10943848aed0f4602967c9839d1ed20f9402a834f064e08ec0d78bcf1c9637fc0a48fe7009e09d4064826f014a077a0a4c3390d961bec1d6413d80de2f444a2814506722f3c0e480650279011e2558046828b271c389413d846a07a420f82cd06f21c8209bc411000a194c151818504160b1a096c3e107ba113a095c06f17a22d8c4e98290824f2f3c032848c824b09bc3c7809b0d15046e11381428227013c35e8112809f1ef402e804e81170e747b48371019209d413b86d50115028678b87db0235022e7b8815f0141013e07f804f011502863e1861700a206d402680ff02160284354412383521ca208fc7bd01fd02860508fd68017081c005411d81fa10d2024c78f0091015672583bd00a9044e1b881128237136c06f410f821e0b82001c1cb1c96005c09081771cea000c6fe4119802e0d7a08ac1110da9044e06482748223083421d8f0d0335018e2078063178503f65e183e501f9042e80187a0809f400402740ffa0021e82073cf0d0871012e804804a80a3402402840e5a012125206fc73d0bf1035e191830d0b0901060208bbc810302045e140b181622f0202fc26b00bd033e132805e819b097432c4017802e2f0a00fc01f00362f340c381f480fb2f0c5e6861b032202b403e40c99ed20e7434840b981721b8a010c0211ca5031619c8182814302847ea40c3851e10ac1ae8426816b00043c940b3867209143354037806e2f3a058c30b035a07ca056c61b048a0ce40c882bf057102ae3358142814f017430b83fb1fd102861aa84ec813f2ef41a6409d979a05ac09f409b814204ea04bc16d0141024e20780a0811701340da406f80ca01bc5e7407f8b3a01fa040c22502a20b5a03fc34307c501e65e381950da610b2038c0cf0605018e031813a80df2f1412f878680cb000c2ef80651792000c53089d3128a155a032cbcf004a2f1a031c6bf02ad005e0c486bf002d01667ed805880bf3c5c26d85ea80bb05fc30a405982fe3fca02ac4130bb5014e21b85da8017002c2eb4051a066188a027d0330b99013681984ba809740d43114045a06a12ea019c033178d00f630f818c80730d240e7403783621482013c633004d009607f8bd0804304ec1394017833a1dea008c39b0bfd003672f8e6105a20df2001cbcf00060044006801700422f2424f8bcb09662f442568325121a2f1c480890916c61ec42d08859096a12dc1558025158204ac0d488d7119a0fb45c080870ec60b2c1e786bb0406024c2804021979e0044256800d093e12cc5e8801717922ef45e58b0b067a0c944808b630f621684350804d082a022c01081270ed21d9c46b8044804b22ac2598bd110b2228c2cf864080432ef442c83130dce19f200bcbc9179e004400684b317a2216425682db178e000c5e0801700c60e1404386fb007a0b342024017870a2ef2006cbc9004a00345e389c704cd00365e4800d00422f3c00181c9009d00360128011095a00dc5e58b63001a00840648017179900de0088bcf006e000c02f80210952021c0e34037977a0d32010c00d004a2f3400884ad179e000c31d8bc900422f2c0f080c513be) (ReplayFast.packedGroup 6 0x29a4281404381fa39cc3c78e4b0d1501065e38f5501921b5402a4007979201f45e28007168e218c430808514d1001e04f8bc9000e251400f8bcd00fa2f145e4802301d2092c534810d0cf615ec04e8bc714922f042f68099148e134c06140079792001c0208945179101061ef8a68800f007c5e680e91792001c06580411792008c03e8bc5003e2f340188a7f04e20d4c2ac8bc102f61f3c5e3894509dd01063dd8141028e010c5e3810d14d100fe04f8bc900460ef4125807d178a3e4c00f8bcd006229fc1fd8e731fce001c5e18401178e17b404c803f178237a40208613061e1f5c1fa8209037a01244ef8b47166a277432f823f0696161406b8d6306d61fec0bd804f1faa3d545e3839d1ed238dc6ff820700d61e8c005826b1c9604ec345878f035608ec0d7860b09b605b425f85ed1786115c114814f06a2039c3a280c904ea016c0e280cb008e35dc08a802080b72f1c04c8bc30b262c2c040823908ee1c7a027c42906ca2c2c06d4049979225142e740419792274c5308502807f2f240118401178e02642f6824b063e20a412b84030f92010438083bb04fe1d1c04781c3007d0106011824b08022f1c04c85ed051e0aec18f88290526100c003822d178606c429a81f90506025a01fca7103f100c63098bcb094e001c31683748047013c04f401f849612cc003819f178e13bc4a28bc8801f0d145e8400d8e7e01e45e489d300ca2f1c046830d048a0bd45e5800f010e00345e489d30072019403c8bc7061a091439c82bd13be026414685fb05760bd414981c900461cfc00f8065178e0c341228bc9128a0bd40468099051a00fc0368a4901d5007e16b801f17922f2c5448bc7013201041b28067149203aa00fc05b01da11d40388bc700ca0c3412282f517962a24046800f0e720264146836500822f0401f801f080e0ddc20f401f810e2f2419c82450392026418680bd0cc2143c1b18a6906ee0dcc024400d860e051c09f807f103e0fec4ef87bb00723da439c82bd09b6026414685fb05763f5471b8e4b077a014c14980231e2e3d547818093034a01ac22485eb003e3c0c0328e37077a014c224807f178e0c3412282f51796207c1fd8039073a026414685fb0e720af415d8fd51f260ce40e4808d1eaa03b40388377070a12bc3da8dff0122003401884231fcd007e5ed808900ca38dc04981a500d63e4c19c81c9045e108c7f3801f058a1e8c73a84ae8113101c16b8377070e019c2278a4914e215ea03fc039178e0c340328099048a0a342fd873905760a4c0e4803f00b6101c076837700e1016e0448bc08073091431c803914e2016a036cbcb151203c400784831faa019471b8e4b077a014c5e38099061a024c0208069034a01ac03f83e71cea1e8c02f806c80ff1acc1c2406d9f262f247aa8bc7083e207c53483e701d60fec73a89590f460e3405840418f4e06fa011cbc9016a022c03c8bc700820b3406880d313a601940468099061a1cfc1228339082e1ce414685fb179e164c03f800f027e0e44011876501c6274c5e3873f030204b41bb806d06b5022e0e48bce80832f244ef89dd00f22f1c04c830d01762f3c0e480bd0f76030444b82cd049a0c3404582fd10c20102060c30d00f62f3a05ec86100f5022e18682170083010404540bb979e02d45e489d300ca01e45e3830d0e7e091439c833f01320c34059833903ba0d3416686b305ae04b418b829f068102d603c8bcb061a01945e3824505e900fe01f8bc081130884044407f8c3201fa03cc9c7179101c603c8bc680931b6c09f400d80ca38dc73a80710f4635dc19380fd04761a2c024800c81630b1400f4071861a01c204bc481042101de0328e371aee03f43458076812311d40a681530201022620d856880fb027c1298bc914d22f3c31d8bc300b70c3405a82f8802710ac359805b0b85003e5e48a6917a2003c4ef8502801f004c5e48a6917a2056406380850932277435a800f179205640018e37091a35dc1f281a500d60ef472580531cea1e8c1358f9301123d540488099061a01bc7ea8133178237ac78181b7064e04945e68fe707f6007a009c09117920b34007809902b20c341f3801301de03cc4a780410b91004e5e48a6917a205641838502801f0744007801317860ce403e800317a22f2471b8dff040e01ac04483bd1c96014c53f80971792000c186824f17860ce4166818b14d207440ac818f0ec6108c01680b101de021439f82b704f602f2058cbc902b20c1c05840979fce025c6ff820700d62f0c1de8e4b02b21e8c3f38e750d16225c07e81a71aee1f7c11584f4812f09ac05880c1179227744ef8dff077a392c71b80970cbe39d4246878f1aee02ea04bcdff17860ef47258e37178237ac0d386ad0d16025c23440c183563c0c1fd8bd100060c345e48e371bfe081c0358a6901123d541de8e4b012202640378fd502b203047c98bc917a203cc4a7833b003e09bc3d187e71cea1a2c04e81a681830c1c058407d979a1bec2c5807c817703f434540b1979229a428140a589b61d1200fcf6901920e7411d801e813b0f7c32f408981122f42048cbc701122f4203ac07501c10196032809e80c317f403080d480ff01fc06e84fa807f00fc10f80b0811705f40a04089979225140a24033870a2f244a285cf0e7e0b34019407b848a196203bc1070f1d01be127808880db)))) (q (q (ReplayFast.packedGroup 5 0xb34186809b001a040c0f38de8802325140338010803b027c6ff840701fa069c0318d771ac60d1c04a860d0155006e1cb861b08b606f405480b88033186c1fb8249015e14bc1584017848a0312000c09f00ca000402d8e4b1c6e2f3c4a280191f26024c0d2806b009e29a42e780eb070a00945e38f551492008c09a802f006a00ac6bb8029013e006c00e814f00ca0ef471b831f0362086441483c70b16005a014cbc1095e0164007803106961472011c09f01d629241c2800100b6008c04f8bcf01d629245348025128a0e142e7800100b601ec2578059001e00c41a580d703260404014402397820c7c06c4019928a008a000c001128a008a000c09f1e06392c0328e37077a014c5e780511bd21c6c0d2806b0892026c34587e7064e3e4c7b4803f179a007400c8bcb104225147f382351fae006c0a784db072a013c2578a69001203ac1c280fb004a2f1c7aa86e3066e292401d8d63001e01ec2fe839d084e035c11d83790d6606bc00082431ce616a46bb81251bfe138c088860b008100fe04f8191179e162c00e80191796208402784af14d22f1c166861b0e4200941bc800f06960ab405781c50409005e1f281a51e2e0e747b48d630206005c1f3868b1ce61f9c3c780cf063a02840648036804b009401f400d804a003203dc025013a2f42019c0250065019e012806680b7009402d4055804a0152027c025009d0026012800880f300940c08bd0802b009400a4049804a0122023c025008d010e012804280e300941754031804a00c202cc0250831003e012800e80470094011401f804a007a009c013004b08045e38025179d009e02c80a7004e001a037c179063e1d4431f4051813e074c5e540379faa09d412a8fe7179a2f2c7ea83fb006d00467aa8bc7073a0042025ce4b064100fe07980f501ee00fa01bc60b023e001a005c00b084d001e003804b00a100ce01b803317a101b603d8bc480c317b40308bd080cf2f240a28bd0809b0a04026405f800601ba026c36513ce1cb2003c007036901166ff8bc300ca38dc10340038006027a003c04d000e0112006c00d17a100de01b8bd08097001c0254025800e009202dc08317a101561318bd0809f0a645e8400980122f4200ac01517a101263ab8bd0808f14d45e840438e622f4201fc49917a100c61a98bd0804707ec5e8401f938e2f42009ca7f17a1001e0038bce801704e400940078a6a01f401f8007004638dc6ff800b1ce6081c6bb87090f46017c00f8bcd1e2e0ef41258f9300620fec7f38f69008e0ee45e38f55073a0c3c11d8fd5035e182c7ea8f551ce6081c38487a31f26136c021831d00823c0c35e40479792) (q (ReplayFast.packedGroup 4 0x2cc00682d7006605ec02681bf0fc900265e6858b0322186c01484671ce61e8c137804b0039001e04f802f013e3f547c98023002206bc0648275128a2f2c04c8001179e164c0278a690b9e03ac1c282cd01f600dc01386e3066e358c0c881eb0c360e5c00d801900421e5402e800701fe1ef47f48009013e01947398367061a0914006801704f6002a004c0090056101c61884570a5e0f0403c829b06ee0f3a015c09f128a03ac07d8a69066e0e146b1819100ca07ac30d809900122f2c0098025009e3d5402a8001077a392c7818e370056120c018809f06460c7c1348bc1056e01ec10e4031852a09340308dff007a2b4c56780770cfe043c3cf87b70d6a01a43f2402f9e2e3f547c98023002206bc0648275128a136c5e580991c963c0c5e7804f0b9e00dc0138f5503d600a40108e730daa1af403b8dfe8057027c04c83ef0ea60a2c26e82dc8013027c004804f1eaa136c36a8a690dc60264000802b080e09ec3a3402b813e35dc5348bcb00ca02641de8e4b1c6e00ac1df874705ae1174114815d02e604a46ff87551bd20442015c17b1796004c241826d0b4219dc15b8131024500a604f830d07ce02cc006801704f600ca011c09f1c96019471b83bd00a63c0c04981a500d611244a28099179e0c9c3d187e71ce60d9c34585cf070a) (ReplayFast.packedGroup 3 0x2f14001830d178614e4319803903920ce404c82450df6108c17280ad044a01d40168079028602dc05f8056800f027c0008bc5061a026402f8945048a01cc20f8379059a001439040019786011c0008bc7003e29040ff4001813e25140328007013217f40378bc10002013c53485cf059a12bc01286e300f60054007866f01ae101c4054007813e019404c80011e0638dc5e78945012606940358007009e29a42e782cd00aa3d5401286e30012027c5e58007070a358c0278f55128a0b342e780651c6e024c0d2806b013200041de8e4b1e062f3c009800b070a358c0318dfe80171a2c3f3826f00961f347398367061a))) (q (ReplayFast.packedGroup 2 0xc340368339000e2f2c29c86330c7203440e480990b26038c534800b021a15ec038800d14921cb4024817b009a10ac13d8017056e2f340c580db083e142436680a30e15001678b80a1000a29a416687db1eaa002c05280c9006e027c0008bc5061a2f0c03680d101a60022005c9450aad002630d809f0002) (q (ReplayFast.packedGroup 1 0xc1de8e371cea392c0298bc31bfe011419c806b0f4609ac5e7848d000e35dc7c980fd0086012c7b481ab073a001404f894500022f3c5e18bc5048a) (ReplayFast.packedGroup 0 0xbc900022f1c4a280668003027c4a28001178a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40004000000a0000040400084000000000000000480100000a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40004000000a0000040400084000000000000000480100000a0000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40004000000a0000040400084000000000000000480100000a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 76, 87, 90, 154, 159, 174, 182, 205, 207, 234, 250] 0x40004000000a0000040400084000000000000000480100000a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
