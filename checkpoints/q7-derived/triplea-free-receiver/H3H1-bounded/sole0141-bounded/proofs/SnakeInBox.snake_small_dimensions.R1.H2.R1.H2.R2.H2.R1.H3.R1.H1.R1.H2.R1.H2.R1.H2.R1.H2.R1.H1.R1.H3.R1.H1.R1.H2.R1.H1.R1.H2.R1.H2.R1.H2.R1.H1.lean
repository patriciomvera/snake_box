import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2981b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1de39c718c7)) (.fork (leaf 0x115189) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21b434851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c230450891) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x10117b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1a624c29813)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1822fc5b89f)) (.fork (leaf 0x380400610bc16028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15424845) (leaf 0x73)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1d232462849)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1c23746c861)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x15a29446885)) (.fork (leaf 0x1ea2d452895) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1be1842f81f) (leaf 0x11b886))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1c234464851)) (.fork (leaf 0xfa1d432835) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023fc708c1)) (.fork (leaf 0x1ca2b452885) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x19a31442845)) (.fork (leaf 0xf61b435863) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1121dd)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1762dc59833) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1822fc588a1)) (.fork (leaf 0xda19431845) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3dc3c0778ea1cc3385706e)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b859)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x28c1982b04e09011c21006) (leaf 0x11221404805)) (.fork (leaf 0x1da2b4558a5) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1d63346584b)) (.fork (leaf 0xfe1c437867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1d638c51863)) (.fork (leaf 0x3105209411021441004) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x158880)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 51, 3] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc217c2b84f) (leaf 0xb4561234))) (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23c4748e5)) (.fork (leaf 0x15a24446885) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1ca334648c5)) (.fork (leaf 0xf21c434829) (leaf 0xccd92242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c61ac33863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1f21e43b875) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1942682d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234450861)) (.fork (leaf 0x12621441803) (leaf 0x130830))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1822e450899)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1c21842f859) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a62cc4a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1e43b837) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x5a034)) (.fork (leaf 0x16e29c43827) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ce32463887)) (.fork (leaf 0xfa1c43686b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822e458841)) (.fork (leaf 0xee1bc33863) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23bc74871)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c899)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11e22c0780b)) (.fork (leaf 0x1622b44682d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1da374668c5)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c22844e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1ea394718a5)) (.fork (leaf 0x18e23c43883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x1c2374688cd)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1f23045c899)) (.fork (leaf 0xc217c2d84f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15626c4788b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1be33c6588f)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x400608be1782e058040)) (.fork (leaf 0xe21a432829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x2023c468871)) (.fork (leaf 0x1b22644a819) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c698cb)) (.fork (leaf 0x10a17b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13225c0c817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fe3045f89f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x11d80a))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2644a885) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0x106a0b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x7f07e)) (.fork (leaf 0x1d62b45588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b879)) (.fork (leaf 0x1ba2844e895) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c237450861)) (.fork (leaf 0x12622c42883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 120 [128, 104, 56] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x10915f) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x340580a012223044010) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b635469853)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x128820))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023c4708c1)) (.fork (leaf 0x10f1a5) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x19e32463847)) (.fork (leaf 0xde1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1fe3846f89f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc214424811) (leaf 0xe21a428849)) (.fork (leaf 0x1161b3) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1822fc50841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc768b1)) (.fork (leaf 0x16e2644b817) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235464899)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11e21c07807)) (.fork (leaf 0x1622b45288d) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1da374668cb)) (.fork (leaf 0xfe1c43784f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042882) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1762cc5589b)) (.fork (leaf 0xfe1842f84f) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23c474869)) (.fork (leaf 0x13a2344280d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c234466851)) (.fork (leaf 0xfa1e43a835) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x16a29451885) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca32462885)) (.fork (leaf 0x1d21c434829) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x13a26c4988b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1762d4598a3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea1a432863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1f21e43a869) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x109145) (leaf 0x10a20c02803)) (.fork (leaf 0x1622b45588d) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1c43786b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23d474879)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1d639471863)) (.fork (leaf 0x14a25444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023c4608b1)) (.fork (leaf 0x17e2dc59897) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [68, 74, 82] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc216428821) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x10712b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a626c49883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba354698c5)) (.fork (leaf 0xf21dc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x43)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1d2324638c5)) (.fork (leaf 0xfa1b43582d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x112a23)) (.fork (leaf 0x1ba2844e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1c237c6c8a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2d459835) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x202304588a1)) (.fork (leaf 0xce18c23827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1422644b895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x15e23c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc36869) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1c22844e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19224444885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x119802)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23045c8b5)) (.fork (leaf 0xf616c2981b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1ee39c718c7)) (.fork (leaf 0x15623c45883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e21c436851) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x400608be1782c050040)) (.fork (leaf 0xf21c434865) (leaf 0xca58d240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1b22844c895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x104a07) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1322540c815)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1822fc5b83f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e23b45686d)) (.fork (leaf 0x16a2744a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca12422805) (leaf 0x7c078)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1d232444849)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237468861)) (.fork (leaf 0x14621c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xea15429815) (leaf 0x16a2944a885)) (.fork (leaf 0x1ea2d452835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05402803) (leaf 0x1f62ec5589b)) (.fork (leaf 0x10115f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1560bc15823) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15e27c4780f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e238468851)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10113f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ca2d452885) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ae33c648c7)) (.fork (leaf 0xf61bc35863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1762744d81b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x19231c24847)) (.fork (leaf 0x1111b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1822fc58841)) (.fork (leaf 0xea19431845) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x114a27)) (.fork (leaf 0x16e2644b887) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23846c8d5)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x107147) (leaf 0x5a09406805)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23645c879)) (.fork (leaf 0x1be27c4d88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x105603262))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x16e2cc4b837) (leaf 0x18ff182b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 10, 18] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 85] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x17e2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a27446885) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1e43a865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x19a32462845)) (.fork (leaf 0xe21a424829) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d45a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1c628c31823)) (.fork (leaf 0x16e2d459893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c61ac31823) (leaf 0xc057923a))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x1aa2744a885) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1f21e43b859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1161ab) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1da1f43684d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744681d) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12a23442883) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x202384608a1)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a0940a805) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1c21842f851) (leaf 0x11c888))) (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x5d03a)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x19231c43847)) (.fork (leaf 0xe21b43582d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1ca38c32863)) (.fork (leaf 0x1ea2d459895) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822e450841)) (.fork (leaf 0xee19c31847) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23bc58871)) (.fork (leaf 0x16e25c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f236464899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12223c0880f)) (.fork (leaf 0x15a2944682d) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1da3746684d)) (.fork (leaf 0x108a0f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1c23045089d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19222443885) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x2023fc788ef)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 34] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xc217c2d81f) (leaf 0x11a884))) (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1962ac4788b) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219424829) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x14226444819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x14226410819)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c61ac32863) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x16a2644a885) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be35c69897)) (.fork (leaf 0xf21dc3a869) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1762ac5182b) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43284d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c236450861)) (.fork (leaf 0x11621441803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc217c2c851) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a626c4a893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1e43b867) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4e01c)) (.fork (leaf 0x16e29c51827) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ae32463887)) (.fork (leaf 0xd618c2582b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23dc5b877)) (.fork (leaf 0x17626c4581b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xfe1dc3785f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe218428811) (leaf 0xe21b42884d)) (.fork (leaf 0x1722d459895) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822e4588a1)) (.fork (leaf 0xee1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23bc748d1)) (.fork (leaf 0x16e25c49817) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da344668c5)) (.fork (leaf 0x1de1fc3886f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1c23045089f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1da394718a5)) (.fork (leaf 0x12e23c44887) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb215424819) (leaf 0x1a2334648c5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1762cc5583b)) (.fork (leaf 0xfe1842f81f) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x15a2344280d) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1e2384688c9)) (.fork (leaf 0x1ea1e43a835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c0380400680a) (leaf 0x1aa33462885)) (.fork (leaf 0x1d21e434829) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1141f5)) (.fork (leaf 0x13a26c4981b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459833) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431825) (leaf 0x11e88c))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b235c64899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xce15c23807) (leaf 0x5209404805)) (.fork (leaf 0x1622b45582d) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b63346584b)) (.fork (leaf 0xe21bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411822042804) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2dc59837) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 14, 22, 38, 70] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 3] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1fe3045f8bb)) (.fork (leaf 0x1c218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a62cc49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1dc33837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x64048)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d2364648c5)) (.fork (leaf 0xfa1c436865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c237c68861)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19231444885)) (.fork (leaf 0x1722d44a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x20230458841)) (.fork (leaf 0xf21c434867) (leaf 0x120810))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c476871)) (.fork (leaf 0x13225c4a819) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3205c0a813)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc34851) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x110a1f)) (.fork (leaf 0x1c230450899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239c718a7)) (.fork (leaf 0x19222442809) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xb0559232)) (leaf 0x1822e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 0 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822e45a899)) (.fork (leaf 0xb614c2581b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1de39c718a7)) (.fork (leaf 0x13623c45883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e21c436869) (leaf 0xde5b524c))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x400608be1702c050040)) (.fork (leaf 0xd219c24829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023c474871)) (.fork (leaf 0x1422644a889) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c698cb)) (.fork (leaf 0x102a03) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x420740c815)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0x380400610bc17028020) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13a25449885) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xf3)) (.fork (leaf 0x1762b45588b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d236464889)) (.fork (leaf 0xfa1c43684d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13a26c4681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c2374688a1)) (.fork (leaf 0x12621c42883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xea15429845) (leaf 0x19a31446885)) (.fork (leaf 0x16a2944a835) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03402803) (leaf 0x1f62ec5983b)) (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb7567236))) (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15e23c4580f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1e234464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e4788e1)) (.fork (leaf 0x15a29442825) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1ca35462885)) (.fork (leaf 0xda1ac3182b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xa213424845)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023045f8b1)) (.fork (leaf 0xda19431825) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1121ef)) (.fork (leaf 0x16e27c4c897) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12b826))) (.fork (.fork (leaf 0x104147) (leaf 0x3a05406805)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21bc3384f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023e46c879)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x104e02262))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1ee2dc59897) (leaf 0x158900)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 66] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 71 [69, 87, 7] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe1842f857) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x760b415823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32462885)) (.fork (leaf 0x1d21e438869) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13e2744d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1c23746d89d)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1c228430821)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c619c31823) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc7386f)) (.fork (leaf 0x16a2744a885) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee35c69897)) (.fork (leaf 0xf21dc34859) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xca15422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1131ab) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x20238450861)) (.fork (leaf 0x12a22442883) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1f23645c899)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09406805) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xc217c28821) (leaf 0x11c808))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c4b893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x5b036)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1ce32463847)) (.fork (leaf 0xe21b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x11519b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1b634c2d853)) (.fork (leaf 0x16a2cc52835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023045c8a1)) (.fork (leaf 0xde19c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23846c859)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x1da2c45682d) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da3746688d)) (.fork (leaf 0x10716f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1822844e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14e25c47887) (leaf 0x132834))) (.fork (.fork (leaf 0xc216424819) (leaf 0x2023e4788e9)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 66] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x17e2ec598ab)) (.fork (leaf 0xfe1842f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19626c4788b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a432829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x2023c458871)) (.fork (leaf 0x1b22844c889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1b634c6589b)) (.fork (leaf 0x10c17b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc216410819)) (.fork (leaf 0x1822c4578ad) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fe3045f83f)) (.fork (leaf 0x1c619c32863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2744c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x108177) (leaf 0xeadce252))) (.fork (.fork (leaf 0xca15426845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1d62b45582b) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1da1c43682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc748b9)) (.fork (leaf 0x1422744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1c236468861)) (.fork (leaf 0x14622c42883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1422744c895)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625c4a893) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa34c49853)) (.fork (leaf 0x10a175) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x42004)) (.fork (leaf 0x16e29c51887) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf61ac3182b) (leaf 0xd259d244))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17626c4981b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fe3846f85f)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1a218428849) (leaf 0x19a32c2684b)) (.fork (leaf 0x1722d4598a5) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2023045f841)) (.fork (leaf 0xde1a433863) (leaf 0xc458123c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23bc76871)) (.fork (leaf 0x1ae2644b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xb21240c809)) (.fork (leaf 0x1da2c4568a5) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1c43782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f899) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1da394718c5)) (.fork (leaf 0x11e22443883) (leaf 0x106605262))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 83 [81, 91, 67] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1be1842f84f) (leaf 0xb65652c8))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f23a464869)) (.fork (leaf 0x19a2b446885) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1e234466851)) (.fork (leaf 0x1ea1f43c875) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16a2b452885) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231442845)) (.fork (leaf 0xf21a424829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1111f5)) (.fork (leaf 0x1762744d893) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c23746689d)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xd219431845) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x1aa2d44a885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1f21e43a859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x10c145) (leaf 0x3205404805)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23d46c879)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ca38c51863)) (.fork (leaf 0x18a2944a885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1c21842c851) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x10b12b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a62cc4d893) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc3)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1422744d81d) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6c861)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xf21d434865)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822c450841)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23b474871)) (.fork (leaf 0x1b22644b895) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be3746d8d3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x19e23c2780f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc36851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1822844c891) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d239c718c7)) (.fork (leaf 0x19226444885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf216424819) (leaf 0x119882)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 20 0 5 (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f22e45a899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19623c45883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a432849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23a458871)) (.fork (leaf 0x1422644a819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6989b)) (.fork (leaf 0x10817b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc5588f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1fe3045f8af)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1da394668ad)) (.fork (leaf 0x16a25449885) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x105177) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a19424845) (leaf 0x7e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x1da1f43886d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1422744a88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x2023846e861)) (.fork (leaf 0x10e21441803) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 98] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x10615f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14224447889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1ae35469853)) (.fork (leaf 0xea1942a835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023e4708c1)) (.fork (leaf 0x3483905a0ac15029451024) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1ac3184b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3846f8cf)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xc216428849)) (.fork (leaf 0x1141b3) (leaf 0x173ee05be)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xea19431825) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x9a11406805)) (.fork (leaf 0x1da2b45582d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1da334658c5)) (.fork (leaf 0x1de1c437867) (leaf 0x12589a))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1d2394718a5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x105603404))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e4608b9)) (.fork (leaf 0x1ee2dc59837) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 114, 18] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1be1842f857) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19a27446885) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1e2384688cd)) (.fork (leaf 0xfa1e43a855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1aa32462885)) (.fork (leaf 0x1d21c434849) (leaf 0xce595242))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x15a2ac1682b)) (.fork (leaf 0x16e2d459833) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1121bf)) (.fork (leaf 0xda1a432863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a25442815) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d434859) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x1201c02803)) (.fork (leaf 0x1622b4558a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x19e3346584b)) (.fork (leaf 0x1da1f43682d) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023e47a879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2482903203405809411004) (leaf 0x1ce39471863)) (.fork (leaf 0x14a25442883) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1e23b4588ad)) (.fork (leaf 0x17e2dc598a7) (leaf 0x188f0a612)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(bitC h 30 1 2 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 22, 26, 2, 50, 82] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1c21842f821) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x10312b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a62cc4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc33837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x60040)) (.fork (leaf 0x1111a7) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b2324638c5)) (.fork (leaf 0xfa1b43584d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6e861)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ce38c33863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2023045c841)) (.fork (leaf 0xee19c31827) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f236464859)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1da2b45282d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x10a16f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19226444887) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x2023fc7c8f7)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(bitC h 20 0 1 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 31 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1be1842f85b) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434849) (leaf 0x121892))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b22844c819) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e2304588ad) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x1c619431823) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1aa2644a885) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf21dc3a859) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1d62ec5582b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43282d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1422744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x20238468861)) (.fork (leaf 0x14624c42883) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1722dc4c897)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a05406805) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc217c2c821) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1ae34c49853)) (.fork (leaf 0xfe1e43b857) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x5602c)) (.fork (leaf 0x1ce2dc53887) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ae32463847)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x1aa34c2a853)) (.fork (leaf 0x16a2cc52895) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c236464899)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd212414809)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1c43784f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1822844e899) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1ea394718c5)) (.fork (leaf 0x18e23c44887) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 18] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1be1fc3085f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1101e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234464891)) (.fork (leaf 0xfa1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc788c1)) (.fork (leaf 0x16a2b452825) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ca33462885)) (.fork (leaf 0xde1b435863) (leaf 0x122894))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d95b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1822fc5c841)) (.fork (leaf 0xea1b432863) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x111195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b899)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x9211404805)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1c43786b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023e474879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105209411821441004) (leaf 0x131832))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x16e2cc53897) (leaf 0x18c711620)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 21 [22, 5, 85] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1822fc5d83f)) (.fork (leaf 0x380400610b816028020) (leaf 0xbc571238))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x13225449885) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35469895)) (.fork (leaf 0x1ee1fc3b867) (leaf 0x129822))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x6604c)) (.fork (leaf 0x15a2ac5188b) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1d232462889)) (.fork (leaf 0xe21b43284d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ba2744d895) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c50861)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2e45a835) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x20230450841)) (.fork (leaf 0xe21a433829) (leaf 0x120890))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b468871)) (.fork (leaf 0x1b22844c897) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63746d8d3)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3a06c0a813)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e21c437851) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844c821) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb0d5a2b2)) (leaf 0x1f23045c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x331c0abcca702af32a40abcc9d02af32540abcc8502af31d40abcc6302af316c0abc1571659041e01b810786b2041e17c810786c2041e1b281078626041e1ad8107805e041e083836b82da0dae655836b98760dae662836b98a20dae66f836b98ca0dae660836b98ee0dae653836b990e325a01bc03706d70d6c64c4037806e0dae1898c88806f0d9401bc03718f10d961b0836586ca31a21b0c36106d70be4629436186b20d861b08c4086b30d5c1acc359184d0d5e60f835785ee30820b6c16d1999009e013835786b60d5e1898357806e0d5e1b2835785f20d5e1b0835799c20d5e6718357999a0d5e0178357998a0d5e083835799560d5e64c835799120d5e63c835798d20d5e6298357987e05b6619816d96da30d2083cccd020f3274083cb85193d00be666802f996600be5c48cb4804f009c017c365005f00dc017c35b005f0c4c017c2f9005f0d64017ccc9005f332c017ccb3005f32d4017c16d005f314c017cc69005f31e4017cc89005f3264017ccab005f32b4017cc9d005f325c017cc87005f31dc017cc65005f3144017c02f020f309c083cc3b020f041c619402f983e00be0178c2082db0d840b6c35902db30fc0b6cc4102db30d40b6cc2702db05b4610402786ae009e1ad80278626009e01b802786ca009e17c802786c2009e1ac802786aa009e65780279962009e64e80279932009e644802798f2009e633802798d2009e62d802798a6009e61f80279882009e61980279852009e013836b981630421b2c2f906cb0dac62a42f998920be617c8c4a86af0d6c1abc35719350d6e646835b8006323a1abc31306af0d5c645431398fa0c4e1898c7e86af00dc1abc35718f500de1b7803786d600de635803798da00de62d803798aa00de6248037806e312a1abc35706b70dbc637435786b60d5e1ab8c5886b70d941adc35b188d0d961b6836586ca30c21b6c37106db0db460e43719fe60dc67f88c0886df0d5c1b7c36b18ad0d5e1ad835786ae31121adc36506b70d6c617436586da0d961b28c1a86db3fc41b6cfef180d0dae1ab836b86c2310a1abc35b06af0d5c616435b86ca0d6e1ad8c1886cb3fbc1b2cfed18090d861ab836186b230aa1abc35b06af0d5c60b435b9fda0d6e7f58c0286b30d5c1acc35518290d5e7f583579fd230021aacfe906ab3f9c5ff434f9f5a0d3e5a08fa88017002c74a434d80163a4a1a5c00b1d210d1e0058e8e868b3a34005cb391d110026004800b9772002a1a0c00906832edc00540078012001e5da800a800b0014003cbb3000d0cee002833b9762001a19cc00506732ebc003432780120c9e5ca800a80070014001cb81000d0006000800396f6000a192c001064b2de4001432380020c8e5bb800286270004189cb7500050be600082f996e2000a17bc00105ef2da400142ed96860bb659d8b5485cb2d04172cb3916a50b6659d82d996862d42168cb3905a32d045a742c19466002a15fca3100150ae6517800a856b28b400542ad9452002a155ca2700150a96512800a8533288c00542839442002a13eca090015099e503800a84cb281400542639406002a130ca010015097e4ff800a84bb27f4005425b93f6002a12bc9f9001509564fb800a84a727a4005425193ce002a127c9e5001509164f1800a8487002c121c9df001108fe005823f93ba002211dc00b047727640044239801608e64eb800884672634003422d9316001a114c989000d08864c28006843f260c00342179302001a10ac97f000d08464be8006841f25ec003420d92a6001a105c951000d07f64a7800683ef253400341f59292001a0f9c945000d07c649f800683a724f400341cf9276001a0e6c939000d06e64998006836f001c0dbc92d000906b648580028357241c00141a9920a000a0d3c71100150696387800a83471c2c00541a18e12002a0cfc7050015067631e8006833718dc00341918c62001a0c6c62f000d05fe316800682f718ac00341798c1a000a0bbc609000505d6303800282e717cc00141718be2000a0b7c5ef000505b62f6800282d712a40044167894a00220adc4a300110566250800882a3127c004414f88ee00220a6c4730011052e2388008829311bc004413788da0022096c46b0011048e2318008823b1184004411788be002208ac45d0011040e22b800881fb002407ec455001503ee00480fb889a002a078c405000903be200800481cb0ffc00240d787b20012067c3d5000903261e98004818f0f4400240c5879e0012061c3cd000903061e58004817f0f2400240bd878a001205dc3c3000902e61e08004816f0efc00240b5877a0012059c00501670eec00340b1800a02c61dc8006815f0014057c3b7000d02b600280ad876a001a055c00501570ecc00340a987220002053c38d000102761c48000812f098c000409584c20002046c1ab0011022e0d480088113069c0044085834a0022040c1a3001101fe0cf800880f7067400440798336002203bc177000101d60ba800080e705cc000407182e20002037c16f000101960b6800080bf05ac000405d8192001202dc0c70009014e062800480a30304002404f81760012026c0b90009012e05a8000809302cc000404781620002022c07b0001010e03b8000806f01d4000403580e20002017c0510001008e0278000803b01340004019808e0002006c0450001) (ReplayFast.packedGroup 6 0xff459e42c5858a2cca1b9cb4506e72c641b94527807a2caa288c5111e5d143e2878f7a8a4b1444798451d8a223cca289c50f1ef91446795851186763cb2287cf770a1f0d047bc450d8f2a1f4a284cb2f0a1312f4284c4c70a130b94284c77b0a130d04283c74508f113fe280820489ef102c22244f5861213d659984f5861213d618084f5861e13d659a84f58f221fc224ec49d1e8513ce24e8f4489e312747a344ef9ea213be20f8f5289cf3e5c273c4ed1f31138e14a8b3089bf2d1c26fcb3109bf0a5c26fc2e70b2913765a384dd878e13762ca84db81e20b4226bc4e109af136417244d1907a2222266c82f16690b361668b3289970ce4265c517078d132659784c98ef213263c184c9855611e2260cb310983146414a44bf8922080a0b3cb4902cf16dc0b3c167097f138417244bb968e130a25ac39f088512ce35583ed8d5e0b621f1c3ed07c70f8c16844af906e2222256c3cf095b2b9c256c257095b284417644ab87d612ae1f082d0895315b45a344a7966e129e58d84a79086222205fcb49017f02fc253c0c30b7512965a284a595d6129654a84a38b2a2d1a250c77d165d127e597849f8e8e1df224ecf3f093b00147a0449986120cda247cb37091f064c19641678b6e059e0b385ba891b2bb45a24487880e121e14887c8890b06d4242c1dd0411120e5878b4888f31cf417644778f221f4223ac97108d511ce06f84738c9a11c60ae846f811e2caa236caeb08db2fdc573446b92ea11ae4bc846b967a11ae1d3843e88d31e443e84467810e119e03e8b4a84432d24110cb0b044308845884465800e11962638465898611964fa8465913e2cfa231c1ff08c70804231c07908c30534172445f92ce117e4ad82d888bb126c22dc06b03fd114e247845288b305ec16c44579666115e3f984578fda115e3ca845783ee0b6222ac9a305b1114e1d3850a88a32ccc228c79308a31cb43f9428f81be0a3e203828f851e1f22227c0db1659113617d844d862e0df2225c73f08971d241764441966e11060c9832c887717945954431955a10c65528431966610c62a18b48885f244459f442181b60a5220ac71d082b1c54176441180c610460708124881b15bc206caf91691084e109840d84360b92203c1c1080f1c7c597440592e610164b8840592da1016092840580d62cf2201c5bd169110061a082e487ff0fa41ffc3df05a10fd614d8b3087b716ec5a443d98c9a1f221ebcb3707af061c44043d583160f560c783d391022cda1e8cb2507a3062c59b43cf968a0f3e57683cf97e62baa1e6ca95079b149459843cb9fca3fd2000c0011e150f260008f08878b000478343c380023c12083c1071b9d0f060838dcc877f041c6e543bd820e37221ddc1071b8d009e0138d60820b04146a543b9820a35221dbc1051a8d0ed60828d4486cb0d9469243b386ca348a1d8c3651a410ea61b28d1e806f00dc688435986b233d21d2c35919e5055e0ab8cbe8743055c65e436b86d6328a1cec36b19410d6e1ad8c92872f0d6c64843138626320a1cac313190105560aa8c728137026c63043938136317a17cc2f9189d0e4617c8c4c86af0d5c612438f86ae308a1aac35518250e361aa8c1087173f9c5fe438996862a621c3cb410afd0e165a0854486bf2ce41af438383a60e0e4c882d8853f0a7c598438189f60e062d6844686ff2d241bfc41306ff16ec1bfc5b906ff030c1bfc4fb088d0df64448b3686f7010459543798f220de63ce837785962cca1bacb4506eb20041b9caa315d10dc621f8371817e110a19ecb3d067b0cf41b8c39b06cd0dbe26f836f89ce0b921b0cb3106c3036c14d40019e0200060008f02820f3704083c3251b8500de1ac803799f200de01b810686b3055c1acc36106b100de1b08037806e331a0abc36b02af055c652436182ae0d861b08ca886d732741b5cc9f01bf037c596435999860d6666c835999b60d660178cbc82af055c1acc35b1929055e0ab8359862632120abc15502af0d6463a4155813605560ab8c628137316c04dcc5d01272cb4049c0930137026c0aacb2b02ab18745974027820a009e0138d4c820b34fc082c3271a81009e0138105806e04161b081059a760416694810586da04160aa810599ba04166628105998e04166598105994e04160828c9c82ab0d940aac02702ab055c0aac35902ab0c4c0aac36102ab0d6c0aacd3b02ab0db40aacd3d02ab34940aacd0102ab34440aaccf702ab05541b5cc6306d731d41b5c36b06df32141b7cc9519510db6695836d9a520db65c68ccc86d7055c1b5c35906d70c4c1b5c35b06d734a41b5ccf706d733e41b5cce506d733641b5ccc306d705541b5cc6306d731d41b5cc8506d732541b5cca506d732741b5c1531659055667281559a52055662d815582aa2cb2013c365004f009c69343659a320d961918d1a804f009c1b2cd151a01041e0838cdc806f0d8401bc03719590d861b0836586b6325a1b0c36106cb0c4c643436186b20d861b28c76804f055c013435982ae0d661b08c6482af055c1acc2f918a1055e1ac815786ae055e1aa81579876055e61e81579866055e61a8157984a055e60881579816055e5b08c0c804f009c0abc36102af0d940abc03702af0d6c0abc31302af33f40abc10702af33740abccfb02af33940abcc6502af31dc0abcc8702af325c0abccad02af)) (q (ReplayFast.packedGroup 6 0x664198467f8cfe0cc2071c0e3168d1b463f88b328d9f2cd4367c6ab0d9f1e6c26646cd967e1b3644986cd8c3623f2365c2d10d9703242b346c986622cda071c2c101c70aac071c3af01c70e7c071c3a701c72cf4071cb2d01c7063c071c65301c70fdc071c62701c71114071cb3f01c71a74071c74501c71b1c071cb3501c723f4071c89301c72254071cb2b01c7038c364c0d90d931854364c0cf0d93018c09846c7965a1b1e04986c78c361b1e2c886c581b22caa071c0e309951ade59a86b7906e1ada13fc79704ff09fc59946c39f6e1b0e2998fb88ca72cb4329cb3f0ca70584329c1630ca7024c329cb630ca51b063e98b308d7f3f6c7ee46bd8a62158a35dc8ad0d7722942b746b9827a1ae60a383fe8d6f1e4426646b59f6e1ad62188fb88d673ebc359c3cd1f611ac65a486b18a361ac633486b1966e1ac642983308d4f1e44305455f968a157e1fb855e8d4b0bd459a468b81b61a2a351c32d166d076e0ef81db83b62d2a34bc69716891a8659a86a1862a1a8613f82f48d3f181c10345db8f9e176e2ed87d088e31f3c238c7d108e3037c238cbc508e1170e0f085c383de0b921d1c3a30b851a7659784c48d37133c172469996621a6620786998d361a6607686988d372cc434dc2950d370a7c34dc5230d3709bc168469981aa1a6631b869985a21a662078624852f035414bc163052f017414b46978a321572339cb2f098919a63398b488cab32cc32ac6691969125e04c86548927124c24bc4970d2f2d1434bca1b16791a565b181608d272cfc349c8fb0d272fb447c469187e61a2e03581248bbb1774595467f860219fe17d867f860619fe5a4867f966619ce551866c8ce32d24338c53b0cd919be17c809a8c672cb4319c08f0c6519b65888b488cc30fc421f4659966219660dd829c8caf3a5c32bc8a11d31195659f865581261956047865391fa193e4498b2a8c972cb4325cb350c971854325c6430c9715d4177464984d60a7a321cb2d0c8718543214645965a19161f386458c62190e168864381aa058a31fc4430c7f10fc31fc3e70c3918be31786288c7b0e9c31ec631087d18ee5a384c48c732cd431cc6150c730b4431cc27505dd18de06a863781da187231ac6610c6b199c16c46278c4e2d1a319c0e90b2118c61ee863187ce1852313c2ab0c4f0b04313c6270c632724318c9d10c6318a426146278c4e18c659784c48c5f2cfc317cbc3120118b63a7862d843a2cd2313c0930c4f2e4c313c7450c4f1d7c313cb350c4f2cb4313c5910c4f0584313cb7f0c4f050c313c6270c5b2cfc316c61b0c5b0364595462781be189e5c98627937e189e4e98627856a189e15f8627873e189e313862d81b618b6255862d89da18b6598862d889218b6064862d882618b6067862d969218b6586862d90b618b6190862d908618b62e487d28c572d24315caa3162518a647d8b3e8c4f2cdc313cb93065918965868b488c471644311c0e9165512ce59684b3867212ce05c84b38966058a310cb2d0c4303542fec13d02c50c8619085fc8c3f20f430fc8430c3f2cd430fc26b16651876205861d88260b4230ccb330c331fcc30ccbcf0fd50a7614e8b308c2f061c0b14615827618560a182d08c232d14308c9710c2310c4576460d922618365068a8c8c172ccc305c8370c171fe43f94609966a1826178860980ba0bd2303c1e90c0f077417246058efa18163bc8605856a10522eacb450bab1fe42eac5d50c0b2ccc301c5310abd1806598860184d60a722ffc8d50bff237c5a64321862e0c8641f8b34861f0c3c190c3210bff2cdc2fec845166517e65a485f9903617e63a285f9901617e658885f9953e0bb22f9cb370be70c2419745f1966e17c60c5832c8bdf212c2f7c8430bdf2ccc2f7c1dd0bdf09ec16645ed83c617b60f38b4a8bd720f444345e58c8e17963cd87ca8bbf2cb42efc15f0bbf2e0c0b045d9965617662f385d9977a177a29dc53b0bb32ad459945d7965a175e048815e85972ccc165c27f0595175640285d587ee2d122e9cb2d0ba7023c0ae457d883a2d2a29fc53f166515de2bb857d8afa2d222bbcaf90aef2d1c2bbc5771669174628b855c8b9f14ec2e7c5310b9b2bbc5a2453b886214ee29d8b448b97145c2b045c99666172616485c98f3a172613f8b348b8f2d142e3c9770b2517165738b448a9b163c2a6c54d0805170e48d8b3e8b7b049c2decb5b02550b261648b328b77210c2ddc83d0b772ccc2ddcb350b7709fc16445b58abe2d122d8c7910b631e5c2d7c2f3166916ae04985ab812216ae29a8b3e8a372d2428dcb1b0a372a8c28dc84316210f3628d83cd879a2d122d1cb2f0989166e4b1859b92ae0b622cccb2f0b3309642ccc0810b2f056c1724593968a164e50b8ae68b23057459644ed81ba13b606682d08487090c276c23909db13b42c8c57f16910d9e1b38b3c8b1f29442c7ca4d05d9161e28c85878a361f22163c2c7166515fe52d857f94ba0bb22bdcb370af72ca42bcc78f110112fe38f84be8ae31244100456f8f1615be3c68b4c8aaf224c2ee455386020cca2a6ca530a9b293c176454b9666152e19082c48a8b1d144184543861e150e1808543899a14fe3c88b348a6b2cbc29aca430a6b1e3c3bc452b836a14ae0e484d68a532cbc294ca3b0a531d143bd41158402045608a852988fe0b921fec97707fb) (ReplayFast.packedGroup 6 0x1784595430b86160db64298b3283f72d140fdc49b0ab90106595804183f201060fd804086cb2d141b2c4910ab90d5e59883578fa60d5e5ef87ca85f31de4597416d965e05b639e878082172cb4085c6210217058c082c14705a1026e0b68cd4804f009c01bc105006f0d5c01bc157006f0dac01bc35b006f0c4c01bc155006f026c01bc2f9006f0d5401bcc39006f30cc01bc037021734dc085cd2902170e84085c10b19650d5e1ab836586b20d9601b83659a6e0d961b68cd486af00dc1abcd3906af0ecc1abcd011a1905b60b68357805e0d5e1d08cd682db05b41abc35506af30e41abc2f906af026c1abc15506af0c4c1abc35b06af0dac1abc02f19710d561ab835586aa0d961c5836597f60d965fc8365871a0d96605836596b2303201bc365006f00dc68046d38da61b5659a86d58daa1b5e59b86d79cc61b5e1818e608da71b4c36bcb490daf398c36bc8511cc11b5673186d586423982369ce630da70c3c73046c39e421b0e19c8f228d6b3dbc35ac0071ee11ace7c086b389263dfa34ecf870d3b00247c446538ca61a7659a869d968e1a767e4869d881a3f1a329cfc90ca715dc7e3462d8d662d1a2decfb70b7b3ee42dec5bd0c4f14ec5a445bd8d6a16f63618b44892f09ac14d444185ca110626b844188fe142a20fcae9083f07f446542f589ae100a0aecb2d02bb05840aec15d05eb2dfc01fc43f007f110c01fc371007f02e401fc0ef05a100f601f803d96c600f2155c057169503de21880f795460f6a058cb2d016303dc058cb2f01631d14058cb35016302c4155c43905570e9c155cb3d05570e7c155c3af05570aac17ac2c105eb194c17ac14305eb04ec25542b183da0ac60f28b4a855f3a5c157c8951d31066675481999d56066645a819991522d320cbc209032f07fc0c7c4890c0d03de5a384c481c7018c0ff40bd81ee02f607c8b4a81630e9c058cb3d01630e7c058c3af01630aac058c2c101632d1c058c69d01631b34058cb2b01630e9c058cb3d01630e7c058cb3f01630b04058c3af01630aac058c0e301632d14058cb2d0163063c058c0b1017b065c05ecb31017b2a5405ec2bf017b2d1c05ec6c7017b23f405ec653017b1d1405ecb35017b04ec05ec73b017b08ec05ec23f017b112c05ec627017b111405ec071017b0e6405ec2b5017b066405ec2af017b110405ecb33017b146c05ec56d017b107c05ec61d017b02f4158c15d05630ac417ac06302490ac60c782b1968a0ac623a82b18df60ac637582b195ce0ac624682b191720ac621882b195460ac648682b1969a0ac617b82b188ce0ac627582b18632100a157c0e3055f2d14157c2bf055f0aac157c0b1055f2cc4157cb47055f1d14157cb35055f2cb4157c18f055f0e7c157c197055f2a54157c199055f0b04157c3af055f0e9c157cb3d055f194c157c13b055f1d2c157c627055f1114157c2b5055f125c157c7fb055f146c157c56d055f0c54157c61d055f0bd4157c6a1055f147c157c27b055f0abc158c2b10b7b1f3c2dec4d70b7b16f4316c6850c5b100c315caa30919125e16084978556125e1d78497873e125e1d38497967a125e596849781c6125e5a284978162125e5988497831e125e32984978e8a125e59a8497827e125e3138497888a125e0388497832e125e54a8497875a125e1cc8497892e18ae05e862b888218ae2f6862b80c618ae104862b824a18ae3438486892f0b0424bc2ab092f0ebc24bc39f092f0e9c24bcb3d092f2cb424bc2bf092f038c24bcb45092f02c424bcb31092f2d1c24bc18f092f194c24bc745092f2cd424bc13f092f04ec24bc627092f111424bc0ef092f065c24bca95092f0ad424bc61d092f0b4424bcb49092f105c24bc0cf092f189424bc317092f16f424bc0c9092f031c24bc071092f2cc424bcb45092f0eb424bc399092f002424bc23f092f11d424bc807092f11b424bc493092f17b424bc331092f09ec24bc4bd092f13ec24bc47b05c902c659680b1831e02c60cb80b181c602c65a280b1874e02c659e80b1873e02c61d780b18c4e02c615580b1856a02c616080b1857e02c65a380b18162125e32984978a46125e24b862b888a18ae077862b8c3a18ae168862b965618ae20b862b819e18ae064862b8c6618ae312862b8c5618b6597862d966618b63a2862d966a18b6135862d862e0b2224bcb3d092f2cfc24bc2ab092f0b0424bc893092f1b3424bc8fd092f2cbc24bc093092f18b424bc1bb04b102c615580b1858202c659680b1831e02c606a80b18162125e59a84978e8a125e5978497892e0572058c0b3016302c4369c0ad0c8519fe5a2867f967a19fe16c867f88be19fe574867f83fa232226ec6070401065e0718197968a065e1558197968e065e1d38197967a065e1cf8197875e065e1608197965a065e0c781978ca6065e2628197965e065e3a281978d9a065e59a81979656065e06c81978b22065e1cf8197967e065e1d38197967a065e1608197875e065e15581978126065e47e81979126065e5958197912a065e44781978c4e065e15a8197857e065e004819796c6065e09d8197832e1372220c8050881066615a8199857e066633f8b36832f16540cbc56d032f0b740cbc2e7032f12f40cbc199032f146c0cbcb33032f181c0cbc331032f065c222433196660cc6067833181920b0a0cccb370333))) (q (q (ReplayFast.packedGroup 6 0xe961d283b28a1f143c668415582aa3342189c15506251d7e7ec8fdc871730341c544f3981a13ca24ec49d1f250efe1df875e8ec70efc7ae4761877e3d5a1dec3bd1ea91d7e1de8f5882ab055465c409b82aa026a287c1550a1d194e7e28652869f3e941a744f19ed213c23aecf6709e10f0678c83c080033bfc00047559dfa00021e4cefb07911d4e77c83c8878b3bdc1e247519dea0f121e1cef307851d3e77883c280173a1c005474d9d0a002a1a6ce8306991d2e740834c869739f41a543479cf20d1a1a2ce7506890eee72783ba8e9339341dd439d9c960e723a0ce4907390e5e72383968e7f39141cb43959c860e52398ce4107290e4e71e83928da738943b246c39c461d9235ace210ecd1ace70f87668d3b38743b7466f9c361dba316ce190f0d16f670b87868a4b384c3c441079b7a041a28ecdbf020d0e466dd83908a2736e41c8438f9b6e0e3a288cdb5071d0dae6d8836a86b736b41ad43b99a6a0ee21dbcd33076d0ed669783b4876734341d943b19a160ec21d4cd090761055e68283a88137055c04d43a18742026a189ccd306270c4c65b450f862632ea1aac3550cdd0f2e7f083ca87172fe41c544f397f60e2a1a7c5bd069f0d3c31644f189e21d0224ec49d0d3913c62788748893b127435944f189e2144a24ec49d0a1d13c67b6874a893b3dac35a43c187821d321dfc3bf0e9d0ef61de877487830f0427843bf877e13ca1dec3bd09390f061e08f3c877f0efc79d43bd877a3ce21e0c3c10a390efe1df8524877b0ef428843c19e3e1d421dfcf1d0ea50ef678d86c287771d7c398439d8ec21d521cbc7630eb90e563bc877687271dfc3694107820e1cfa1c8c3c10ee10e3e1df877286d70ef43cf435b87761e8a0aac15506d50c4e189839c82ab05541ad4313871e0e5a0aac15506250e3e1ca838f98e20e3e1c9838f986e0e421c5c38f07170e2c6074699879a2d1a322c4170d3111c62388b3087bb0f74322450989621422384c2a90e1117e639e85f88e1b1c84386403f809e00fa2e9c6ff0ba5208e37f85908c2f185c59645d5900a1752302c605165d045608a8208895b12b45a24497892e2cc2181c301060517962f28b308b57023c2d545eb8bd62cda2edc5db166116ee19085ba904312bc59b43c786720f1a234c4691661197606f865c903f124c50e409f8126027a01ec03d165515762ae8b4485370a6c59840cb8006032a02ac2f700a90bc61788b34835f0c9c0d742c385862cca2dbc5b71691206e4198b349033221c59b47818f022cba3bdc77b165d1df63be8b2e902f222c59b480d910a2cda373c883166d0c8e19186e6901720ac59a4807905a2cd21b4c36916791fd62ae8b448fe72c2c5a4403b80762caa3f6c7ed16651fc65748b448fdf2bc45a247eb90622cd23f4c7f516651f9e3f98b328fa31f4459847cf8f9e2cc21c2c43107091f9647f8b3e8fc723e459f47e1801228d23eec8cb167916e62dc8b4885df0bbc59a45bf8b7e2d223ecc8fd167d1f5e4688b3c8fa7001c4fa432f865e2cda12cc259165d0cd619a8b368acb15945a245638ac62d12236c46d16891f365758b44865b0cb459b433386662cda3c1c783165d179e2f38b2a8bc7178c595416182c22cb23e5c7cb16611f263e48b3082c7058c596416582ca2cb23dec339078d057e0af8b2c807300e459547bb919e2cf23dbc8c916791ece4668b3c8f5b231c59e4263856a098a3d0c2710f431e8459947ab91ee2cfa2bbc91d151910362bb840d881a2cd236fc0f30dbf03fc168462786722502131c2630dbd10c621886268f5312440ff447b868211ea192c341064b11fc192c53d08f509a619282688f4f0e7c21f47a58e8a1e9651d878486ab0d5461c47a39ba237523cfcdd11bad1e267138e2c8f0f389c717477f9ca2395a3bcce511cb11b4e3698e668eef1b4c73446c38d863c923bacf491e951ad635a8f728d671acc7c1469d8d3a3e2a3b9cdd11bb11dc66e88dda8edf389c71847679c4e38ca3b2ce271c691d8e7288e5a8ec3394472e475f9ca2397a3aec6d31cd51d563698e6c8ea71b0c79347518d863ca23a7cf491e991d367a48f4e8e971ad47ba47498d663e123a0c69d1f191cfe6e88ddc8e631b4c73746538ca63f3201bc0371ab918b63168fb48b7b16f47de4027804e35da397c74b0e5f1d04176472589021c960f482068e3306cc38cc1c505c914ce06b8533818604aa218c533086310c45a24713968e1c4e2b685948e232d14388c9710e232004576470f965e1c3e04785988e1b2264386ca4113e91c2e035870b80da231a269cb2f09a51c2659a870981fe1c2615982f38c2a0bca383c12f0e0f0aa41044705879a1c1628c8ae68e072cb4381c14302c50a565988295852a1c0e2608703879a2b9a380c3af0db91be60318b2a8def2cc437bc0ed07e915862b08b448deb1c9437ac71905d91bce06c81248de32cc4378c7d10de306443e446ef900a0cb2374cb2f0dd30be4374c77d0dd3067c36d4623965a188e04986238c36188a372c1e904011b8e07382d08dc307fc370c1c508c50c0e17d830386061b865a486e196661b865518b0e8dbf068c17646dd832610fa36dc2b505d91b665a486d98ada2cd236bc19109991b560c186d581b604922f0c09305f1168606a82d08a771e443e9438d8b420e365a4838d8a760e361858b0e86db) (ReplayFast.packedGroup 6 0x2e21f800b8016110a083cb45020f2c6c083c83d020f225c083c415020f2a7c083c7f1020f0954336400b80e2002e048800b967e002e525800b82b2002e776800b810e002e79b800b968a002e01a800b9a9e002e694800b85d6002e173800b85d2002e0a2800b85ba002e318800b9c72002e673800b967a002e760800b874a002e157800b8772002e6ad800b8836002e6d3800b9b1a002e6bc800b9a9e002e01b800b9aea002e6c4800b9b3e002e289800b804e002e083800b9bbe002e6f6800b8ece002e7c8800b8126002e176800b8dd2002e225800b8e76002e160800b9f32002e358800b8332002e76c800b8ec6002e599800b9c1e002e303800b8542002e361800b9ac6002e6f9800b9ae2002e702800b9b0a002e359800b9b36002e3a0800b8a22002e00582f79bd60bde3a682f79c020bde3b982f78cde0bde39f82f7869a0bde75282f79d720bde76782f7803e0bde17b84e59d4613961a584e5866e39c200fc269003f13e400fc4e5003f081400fc2e5003f007c0d7441b953e106e50787f085ef0bb417bc44b05ef0b0417bc19905ef3b6417bceb505ef3b9417bcecb05ef1d4c17bcee105ef3c5417bc75105ef3c4c17bc3c105ef1d7417bcf6305ef1d8417bcf5305ef26c417bc41b05ef2d3417bc2f71695228659784c4844b1bfc112c6fd044b2cb4112cb45044b11d4112c875044b1644112c093044b058c112c407044b1bec112c6eb044b2d24112c569044b15b4112cb35044b220c112c867044b2214112c71b044b2cac112c5d3044b0244112cb3f044b2224112c897044b1054112c22511430e9c450c3af11432cf4450ca0f1143292c450c4ff11431284450c06d11431d0c450c73911431edc450c8b11143229c5a648979476225e3a284a09117283c445caa90f99222659a88898c0e22262e18889966622263c88889905e222630c88898e8a22265548414910b2cbc26248838ada220e59a88838ad2220e37f88838dfa220e5968883968a220e23a888390ea220e2c888838126220e0b18883880e220e5e88883910622162e98885965e22161128885874e22161d78885967a22162638885894222163a28885882a221650788858fe22216554888584ca22162808885966622163db88858c0e22160368204844b0244112cb3f044b2cbc112c087044b00d4112c093044b110c112c441044b1064112c5a5044b16a4112c41d044b076c112c885044b292c112c269044b089425048878e8a0bb2442cb2f110b1c6c442c091110b2cfc442c087110b024c442c407110b10fc442c443110b1064442c41d110b119c442c057110b292c442c4a1110b127c442c745110b1054442c341110b0b94442c877110b00f4442c1af110b02d4442c05d0c39220e59588838e36220e59784c4905f2cd4417c40d105f21144174881935a0b6243acb2d10eb131443acb2f10eb1c6c43ac0d91655169e42085a7908a169e41e85a79666169e59a85a78c0e169e22685a785ce169e19885a7888a169e06185a7818a0b0a060c3ad01830e64060c33b01831034060c569018315b4060c61d0183215c060cb350183030c060c0c10b4f03142d3c8750b4f1b3c2d3c5a711031f3c440c4cd11032a4c1f645a78f22169e3ce85a79666169e30385a78586169e18e85a78b4e22060378881864a2206172888190ee22060d78881808a22065a5888180ae015243bc04310ef003c5a548758ada21d659a8875907a21d618788758b6e13ea439c3a702b921a63cf82d890bf019c102485b9db2216e46e8ed6909f3aec427ceb7109f1dcc42748578c3a111242ac6af100d213e767884f9d96213e772884f9dc2213e3a9884f8ea2213e78a884f9e26213e3ba884f8ec2213e7b1875c909714e42da4845906e211642186d890171e7440548418ad221062b98833969220ce41e8b349063211c418c8390db120be3c887ea905b0e9c330482b8c0e081a0dcc7ab03731f640dcc1b91057084416c482992261eb2413c56b0f0d2096104882596de081a3d1cb330f471fa43d1c7ed0f471e443d1caa30db11e7e4d686248f13034c3c4c0eb05a11e1e30e877f87fe11122fac06b0beb12540ff436d967a0db62fa836d8f760db60b8836c82eb05c40bac1750add0a963f282a5854a1eaa3bccec51dbd1dde7628eda8e6f3a7475643939d3a3aca1a2c393068918b66fc862c8a4b37e4292435b86b63792394cd7d1b251c366be8d988cbf35546b443b59aaa35ba0abc157076911c62388b2c8a131314284446b94261c321aac97108d505561aa815481370d5404d458b86aa1de2287c3550a1d0c4e1aa83128b0b0d543bb43a186aa0e822c1cab91535160655c87368a932ae432f442b95fa1ca2194c3290b1510a621584288a8f15242a341d98a92076211bc585046d10962c1858086b3160c212409b81360d623bcc09b19dd1dde04d877887430e843bb450f8a1e33aa189c31319d505560aa8cea8ef3143c6784777862633c2329c6531fa90d3e7cf834e8ec73e741a744f189e23e523aec75d1f290f061e087628eeb0f047ad40019dd600023aaceeb0ea91dce77487548ee33afc769474d9d7a3b4a005c00b1d4d1b4e3a68ea687771b4c1dd47498da61d22361c6c30e911dbe6f78e088ecf37c470547659bde382a083cda3020d14766d281068767369428e4027804e362a1acc3590765)) (q (ReplayFast.packedGroup 6 0x108a016c6ff005b1bf4016cb2d005b2d14016c77f005b1314016cb2f005b1e3c016c475005b12f4016cbd1005b2184016c4c3005b2cfc016ca4b005b21e4016c159005b002c016c40d005b1934016c61b005b1dec016c179005b0f74016cb3d005b17ec016c893005b1774016c107005b00b4019c03306af0d5c2f4c3990bd313fc2f4c01f06990d5e0058357968a0d5e3bf8357898a0d5e59783578f1e0d5e20683578dfa0d5e37f835797a20d5e596835782b20d5e43c835790c20d5e25e835788ea0d5e326835789860d5e59f835794960d5e30d83578ef60d5e1ee8357967a0d5e44183578bf60d5e44983578bd20d5e0d3835782f20d5e2ee835780660d5e016835796c60d5e08383578b1a0d5e21f835788860d5e375835790e60d5e59a835786ae221629485f891072a44441ca1508c917e659e85f98bf2220e176888384c2220e50787dc90e703c4439c13b09550d5e59e8357968a0d5e3ea835786ae21ce5488873952621ce4398883966a220e3678883899a220e29488838d5e220e176888385b2220e507841e90e70b9c15046eb881a1bae2b686eb88321bae1a6820887bb2d141eecb2d07bb0e941eec3a707bb12541eec0e507bb10fc1eec37107bb142c1eec3e707bb22041eec5a507bb0b441eec00307bb1bac1eec0d507bb0f74439c10b10e7058c439c6b710e71334439c05d10e70144439cb3310e71ee4439c60710e71234439c431058d1bae5a486eb8f921bae36086eb95221bae54986eb834a1bae16c86eb8afe1e7a0bccb3f02f3186c0bcc6fd02f31bfc0bcc6eb02f305740bcc87302f30ebc0bccb3d02f317ec0bcc6cd02f3224c0bcc7bb02f305e4441c5e9110706ac441c1710add1dfe262877f965e1dfe005877f8dfe1dfe261877f898e1dfe59f877f8d8e0be2060cb45018302c4060c2ed01830d04060ca0f01830b94060c7f1018306d4060ca9f018303045a4404f965a013e37f804f87e2013e59e804f8bf6013e3bf804f9046013e0b0804f81e2013e02783fe91031694440cb4911032a84440c9af090521d63e488758faa21d639d8875838621d65cd82a090bf03b442fc56110bf032416848299ea220a634a8f528eff024c3bfc0990eff023c3bf46e98dd22caa3d2c7670f4b2cf43d2cb450f4b2cb43d2c4750f4b21cc3d2c4ad0f4b024c3d2c0990f4b1e9459f42578b8a095e12b848c8eff17743bfc893167d1d9e5a2876792ea164a39dc0df0e7703a43e446fb874e1bee1ee843e8dd317ec2ab4695935e2202330c0d7059918c63308b3c8ba70b442e9c3ff0ba7105c22244cb8276132e2e984cb87fe132e07584ca8ba704ec2e9c6150ba70ffc281c4450a0703242b2440787ce0b4217bc63105ed0e9622283a5974e110a17bc3a7087d041e59681078dfe041e34a8616801712f4005c6fd00171bfc005cb2d001721d4005c1630017002c083c591020f101c083c491020f041c17bc39905ef0bdc1d2c71b074b2cac1d2c01f074b0e9410344e584c618621d2c40d074b0d340ac413380e204ce099877e869b00d41a6c1e5069b181c1a6c139069b1adc59942f7965e1312083c491020f101c083c40d020f10fc083c371020f0fa4083c6b9020f1854083c6b7020f2ccc083c82b0961002e37f800b8dfa002e596800b90ea002e2c8800b8126002e0b1800b97a2002e5a2800b8016041e5928107820e0bde38d82f78f1e0bde59582f78ba60bde04882f7967e0bde17b834d887e141217bca4305ef1c6c17bcb2b05ef2d1417bc40705ef0fe417bc2f7069b10541a6c341069b282c1a6c7f1069b05641a6c503069b2aa41a6c25f069b0b941a6cb33069b18341a6c1dd069b217c59e42f794860bde25082f7912e0bde15a82f7966a0bde31882f7967a0bde50b82f792262a32161cb3d058725d4161cb3d0587224c161ca17058717ec41441ed827a07b635b81ec8563076c158c2b105c9089630381ed80ba07b602882c2820f2cbc262400b90ea002e5a2800b965a002e37f800b82c6002e2c8800b806a002e203800b881a002e23a800b8016041e4308107820e07b65a481ed844a07b638d81ed8eae07b659581ed810e07b617b81ed873207b628081ed803e07b641781ed900e07b659981ed827207b62f68206803f021c00fc035003f15cc00fc2e7003f0ba400fc135003f0b7400fc1e5003f13fc00fc01f0555079604381e583b6079617281e583da07960f2846685ef1d5c17bc86105ef21e417bcb4505ef03c417bcb2d05ef2f4417bc6ff05ef1bf417bc43f05ef0dc417bc2f7069b2cd41a6c7eb069b201c1a6c7b1069b04f41a6c48d069b0b441a6caa109650bde59682f781e20bde09d84aa844b2cbc26241078016041e430810790f2041e37f8107968a041e23a8107880e041e5e88107881a041e2b481078ada041e44281078eae041e44481078fd6041e3d881078b8a041e249820680171bfc005c6fd00172cb4005cb45001711d4005cfa1001721d4005c3cb00173efc005c16300171644005c0930017101c005cd0100171bec005cbd100171bac005c40d00170894005cb1b0017220c005c75f00172284005c71b00171c54005c71d00172cac005c5d300170244005cb3f00171634005ca4b00173f44005c4a10017194c005c10700172cd4005c00b05ef0e9c17bc0b105ef2cf417bc41b0829002e7af800b9e1a) (q (ReplayFast.packedGroup 6 0x5e607684da81831bf4060c00b01832cc4060cb2d01831bfc060c475018303040bcc51902f320b40bccb3d02f313140bcc4c302f3131c0bccb2f02f32cfc0bcc62302f312440bcc02d02f304cc0bcc3af02f307b40bccb3502f314a40bcc77b02f31cf40bcc0d302f305e4174cb3d05d317ec174c8930f5907b659681ed966207b628c81ed805a07b62ba81ed87fe07b622281ed803e073e0b181cf85ce0a6a0bccb2b02f303a40bcc1c309c504ce21f8133888604ce07283fe81832cb4060c00b01832cc4060c0c102672cac099c0e902671634099c1c309c5034e50780d281af09b414f40c18dfe030637e80c1965a030623a80c18016030659880c197a2030620680c18b1a030626280c18986030626380c1965e030659f80c18c36030617c80c18ef6030643c80c190c2030601680c180aa030659e80c18bf6030644980c1805203060b180c18536030607880c185ce030659a80c18a52030639e80c18f42030626680c18182035e1d780d7816a035e3d680d3942a0bb2060c05501832cf4060c43f0183110c060c37101830b44060c4b301832204060c41f0183124c2854055874a01561d3805581ca015621f805586e2101a016cb31005b2cb4016c0d5005b058c016c05d053500a606f802981d21772012c1a705d9007e07686ca8017007c005c58d00170564005c6fd00172cb4005c6ff001712f4005c02500170e64005c501001700b4005cb2b0017041c005c0f1001704cc005c00b005300fc014c78900531644014c07d00530794014c207005300a42b8403f87be140a005c00b007f163401fc01f007f1bf401fc6ff007f2cb401fc025007f140401fc02d007f2cac01fc107007f03c401fc133007f0e6401fc4bd007f056401fcbd1007f00fc02ac87500ab2b5c02acac300ab030402ac59100ab01f402ac1e500ab015410340c181e2030620680c18f12030606980c181d603062e980c18f0e03065a480c18906030643085a6807f002c01fc6fd007f1bfc01fcb2d007f007c01fc82d007f2cf401fc4c3007f2cfc01fc4c7007f10a401fc4c5007f009401fc501007f00b401fcb2b007f041c01fc0f1007f04cc01fc399007f12f401fc159007f2f4401fc40d007f037c01fc679007f164401fc093007f01f401fc1e5007f0be401fc77b007f218401fc03f01830154060c82b01832ccc060c7a30183098c28d4055805215c201fc4c7007f024c01fc07d007f03c401fc133007f12f401fc399007f056401fc1e5007f20b401fcb3d007f130c01fcb3f007f10a401fc501007f15b401fcb35007f142401fc1b5040d00b6012802d8a0200b637e802d875e00b6261802d967e00b6262802d965e00b637f802d965a00b600f802d905a00b659e802d898e00b62c6802d801600b65e8802d8c9a00b630d802d8bf600b6449802d8d9a00b62ee802d8f5600b643a802d842200b60e7802d933e00b64d0802d8b0600b6016803f8aba00fe1c4803f87f200fe12787ac805b11d4016cad90f59009637e80258dfe009600f802587ee10fa00fc159003f002c00fc6fd003f2cb400fcbd1003f1bfc00fc40d003f2d1400fc77f003f21e400fc861003f130c00fcb3f003f131400fcb2f003f292c00fc4bd003f11d400fc02d003f2cac00fc107003f00fc00fc3af003f0e6400fc501003f0e9c00fcb3d003f10a400fc687003f009400fc591003f024c00fc77b003f02c400fc055003f15b400fc01f01832d24060c1c301830d5c060c6c10183069417640558126015625e8055966a01561a680558a12015639e8055836a01561768055840a015603680b4804b1404012c4fb004b0e64012c3ad004b03c4012c4bd004b2d14012c159004b1e24012c0d3004b03a4012c73b004b03ac012c6c1004b2a4c012c0c1004b0ba4012c13f004b0b74012c135004b0ac4012c269004b2d2c012c057004b13fc012c1b5004b009402ac2e500ab0d7402ac47b00ab035c02a40c1867603061d380c1967a030620680c1966a030636780c18f32030616c80c18182215205acb3d016b2d1405aca0f016b1fc405ac2650f6d00fe016803f965600fe083803f8dfe00fe37e803f965a00fe5a2803f8efe00fe262803f965e00fe3c7803f88ea00fe25e803f97a200fe430803f898600fe59f803f949600fe43c803f82b200fe005803f881a00fe21f803f888600fe0ae803f807e02d604980b58ef602d605a817982f207b61ee81ed967a07b60f68429952210a650a841b91221f4a0f6cb4903db0d5c0f6cb2f03db292c0f6c09303db1dec0f6c1ed08372cd420dc52908f10d5e20d8b4483db03c40f6c13b095505e65a48179888605e65a281798ca205e6320817982f207b659e81ed83da0d5e193835786ae10a62498429942a10a628584298afe10a6440886886af2d241abcb4506af17141abc7f106af2a441abca9f06af2a841abc2ed06af0b641abc2b50f3d07b65a481ed85ca07b623f81ed8a1607b644081ed86de21a205acb2b016b021c05ac071016b103405ac56d016b16a405ac5a5016b106405ac441016b167c05acb35016b0d3405ac1b5016b1d1c05ac269016b07b405ac467016b21dc05ac61d016b015c05ac0b50a4d05e6221817980e205e61b8817981e205e624a81798c7a05e62858179815205e644081798b4a05e616c8179969205e61c38179935a05e62c480338852) (ReplayFast.packedGroup 6 0x2cc400fc519003f007c014c0db09c5007e005801f9662007e00f8029837600a60e3815c803f002c00fcb31003f035400fc519003f00a400fc6fd003f2cb400fc6ff003f2cbc00fc1bb003f00b400fc4c1003f03b400fc827003f2d2400fcb1f003f2cbc00fc055003f1bfc00fc6fd003f2cb400fc00b003f2cc400fc633003f2cac00fc0d5003f146400fc02d003f06ec00fc4c1003f007c027cb3d009f17ec027c0ed009f209c027cb49009f07b4027c029009f04cc027c3a3009f037c027c40d009f0744027c3f9009f0f7c027c04f013305e404cc093013302640cfcb3f033f224c0cfc2e9033f10ec0cfc493033f09440cfc1a1033f067c2b141d1888a0746072885e80ab1bf402ac6ff00ab002c02acb3100ab035402ac51900ab2cbc02ac02d00ab00a402ac63300ab2cac02a401f87e2007e1d2801f8936007e072801e833f163c33840d58052035600580d59662035637e80d5965a03565e880d58dfe03565a280d5964a03561cd80d583a203563c780d5838e035614b80d5879a035629080d58a4603563b380d5967a03561d280d5858603565a480d581aa067e12d819f949a067e203819f9656067e074819f8b22067e049819f8122067e59f819f9486067e3be819f833e0cc623a84ac84b72d2412dcb3104b72cb412dc40d04b7146c12dcb3304b7096c198c6450c49096e599825b81ca096e420825b907a096e30f825b8c0e096e59a825b8c86096e226833081ab1d9c06acb3d01ab2d1406acb3101ab2cb406ac63301ab2cac06ac3a701ab096c06ac0d5083d0b0e59882c3965a0b0e30e82c38c6e0b0e0b182c380ba0a7a14bc00b052f2cc414bc39b052f071c14bc029052f074414bcb45052f2c9414bc6fd052f2cb414bc6ff052f103414bc2970587138c161c0e9058703b4161cb2b05871c5c161c72105870b0c1f3cb4907cf163c1f3c51b07cf2ccc1f3c60107cf2cd41f3c29d07cf20f41f3c7a107cf19b41f3c7eb07cf2a7c44342c3968a0b0e30e82c3874a0b0e161842a83a300a40e8cb4503a32c940e8c00b03a31bf40e8cbd103a31bfc0e8c3e703a3074423cc3cd08f31d9c23cc3a71679074637e81d18dfe074600581d1805207465a281d1965e074659881d18c66074659581d1873607460e88479852e01562698055967e015602a82c2885712d459f44078e2e101e390858e87cf2cc41f3cb2f07cf18cc1f3cb2b07cf2d141f3c25b07cf00b41f3c3cd08550e6e203839b87360576005815d96620576014815d8dfe057637e815d87ce057659f815d8f1e057626a815d85f20576049815d873e05721f3c6230a690e6e014839b880e0e6e3c7839b968a0e6e592839b80160e6e598839b8dfa0e6e5e8839b8dfe0e6e1f3839b879a0e6e3b3839b967a0e6e1cd8479967e11e63118479948611e623c847b966a11ee3c2847b8e7a1e9223cc02908f31bf423cc6ff08f30f9c23ccbd108f32d1423ccb2508f30f3423cc76708f32cf423cc3a508f3039423cc00b08f31bec5984407880e1632215c76708572cf4215c3f3087d0e6e596839b81320e6e1cd815c883f058c20fcb31083f06ec20fc633083f2cac20fcb45083f096c20fc05d053d101e59783e7965a0f9e00583e796620f9e0dd83e781b6138a12dcb2d04b710fc12dc44304b70dc412dc15d04b7039412dc2d104b7026412dc3e704b70b0c59f41ed966207b630f86588173181c162403f95461b42014c00b00532cc4014c6fd00532cb4014c6ff00531034014c029007f02e401fcb45007f146401fc82d007f2cf401fc491007f071c01fc02d007f00fc0f6c69703db07b412dc4e304b70a7412dc13304b705e412dc3f904b70ffc12dcb3504b7037c12dc0e904b70ebc12dc39f04b7024c12dc56b04b71e8412dcb2b04b72cfc12dcb4904b717ec12dc2e904b7224c12dc61f04b7094412dc7bb04b710ec12dc25b080f0684203c2ed080f207c203ca1f080f10ac203c5450e4d0a5e5988297852e2cb205cc0290173002c05ccb3101732cb405cc0b9080f1464203c1c7080f036c27143dd8bfe1b321aec3af06bb0e7c1aec2e9167d02e637f80b9965a02e601480b9801602e659880b9881a02e62c680b9898a02e659780b9838e02e605c835d90c20d763ab835d81b60d76598835d85360d761ae83dd966a0f763d087ea81731bf405cc6ff01732f4405cc00b017300a405ccb2d017311d405cc58d0173130c05cc4c70173131405ccb2f017300b405cc05501732cf405ccb310173071c05ccb3f0173188c05cc77d017302e41eec3af07bb0f74203cb35080f041c203c2e9080f2cac203c0e909c50f760cf83dd96620f7659683dd8ada0f761ae83dd96920f7607483dd96360f761ab83dd96560f7605883dd8e420bb205cc6ff01731bf405cc00b017300b405cc43f0173110c05cc3710173039405cc2d1017302e427143898c6a0e2655586d086bb137c0b1434d965e0d3651d834d8e8a1df2083c19f020f1d1406940c1853e030610380c1810a1182014c0c100531bf4014c6ff00532cb4014cb45005320b4014cb3d0053002c014cb3100531464014c491005300b4014c03f00531a5c014c133005305e4014c3ff00530e7c014c093005303c4014cb3f0053185c014c10700532cac014c5fb0053224c0144179801605e65988179965a05e637f8179904605e60b0817981aa))))) (q (q (q (ReplayFast.packedGroup 6 0x22f638f88bd8e3622f637c81fe8de7018c37946db96621b6e36d82ec8967283c25948bb86120cd20aecddf02bb37840aec15d11771e7459a48b98f261f423cccd8f0f333634118c747046308c459a46db882a1b6e3cc87d084bf097c36dc6db0c49228e48888a2916f12443fa405380a60dda45acfa1116b139c3b148af9d5622be4578ea891672ccc459c7910fd122b617d833691572d14455c3df115714bc2da48a984de22a630e8166914b1cbc31c48a389862cfa44dcb491137210c5994869906e21a641e8869966621a62988b488d3712e434d416b810205aa2fec5fd1659213e249884f8ab21712338c30f0ce30c2440c45958b2a2d1a305c2591135147620584448a1f0e8c287c917087d0efe30583bf90d2213a1dcc8690773182c33843b390d20efa013c0270a3905b601383b282ab05b40aa43b582da143a189c16d06250e860b683a08397072c1da409b81360ee22c5c16d0b150f0643483c089e3182c278465f8396197a3aec60b0eb91276305849c8ec321a43b043bd90d20ef2450c1cb1ab122760e58d5a806f00dc6ba40e981d22cc244dc15b1137022c1724899819e226607284ec91132d1c2584887879a214620684a2865f2144197c83d065d051e596814782c2051e0a385908e731d0c39cc7391699221604885909107024c2c8488188622206551840290ef236c43bc8d3169911865a4846195461fca0b5c16b08c121d630b8b2a90e718d4439c2d910e72aac27a47a19db21e864708ed68f132cdc3c4c18306591dde3c487778f222cc20d8c1b10eef06fc17243c38e9e0f0e1e187778c661dda13bc2770f431e8459a4027806e009e6bc8026813705b404dc09b1a0118ce77686338c663bba434cf3510d30fe479b460b9f22131a01bc0370397182c0e5cb2b039735440e5c1cb1a9d182e3058869965e21a66a888698e46353a305cd4f0c1707046a8433f867e182e3058b3c839b074c0e6c1cd0bb9217e1fb87a690ab081c42acb6f04111c465518710904f01ac413c3f30261131e2638b4689b73a5c26dc3491d310bce1798b3489932cbc264c4c909b7136c3c140358b2200d601a8162903f08ac59a48078c2a0bc23e9c83711191e962ad85c485eb0bd45a445858e520d6a074c0e909c50e861d08585805e16123d1c9750fe106362f1818d831a1772217caa3085d1e7e1fc87a68d57339c355c6ab19c91e263d087898f220a7a3bfc77f166914ce5a285338a661e261f285b48eff141c3f5477588de1f9a39dc5cd0e772fbc24640d78366035a185c0591695094e187830a848b0914129472d8c2a1cb639782ee8e4f1aac26646ff8e16080237dc2b304011bae29b837689172aa43f841fb87f607ea240c48b09011b6611582f08d970d241b340999f32026604c8f968ce33aec338cecf0ce33b94338c7530ce31d54338cf150ce31dd4338c84f0ce31d74338cea10ce33d8c338c3470ce31d84338c7310ce33c4c338c5bd0ce31d44338cdfd0ce33b84338cde90ce33b2c338c36b0ce33ad4338cd970ce33aac338cea90ce322cc0e846599e1e19661d78f0c813302641b746459d5619165d28ea886a33a5c1a8c3511d31190e0688643853e190e029812a883f1cc420fcd97083f16f420fc41f1bf904066598101820232d2319ced90c672eac76b45d98bb218ce0d3877a8c4f2cc4313c1c309c5185e59f86178c3614d2305ce970c17226c74c460191321f4a240c48105c9160e035858284bf189412fc25f0905051e0a384ec8bd31e4c17645e187ce2cd22e9cb350ba70a7c2e9c2ef0ba701ec2e9c2310b93100439745bb8bc216422dbc61505dd169e19d83e68b070fec092457f8dbe04aa2aecaa30fcd11ee6b6847a8a8b2ccc2a2c6df0a8b0b242a2c54105a114d659f853592221152281c71b1655137e19d82d888d7001c23540e38386038a26ec06b09bb0f8c09244db8e5e136e59a84db84d61a9226ac0d50905134e283880689672a7c3f7430b86162d22237c73308dd11ee6c0847b9b2e0daa23ccaa705d910ee21d82d888e73594239c5c31ac511be39682ec88ab224c3d5444b87e61a2a21dc0d508772a84241427184e210ee13584cc885f2d24217c301166910ae095842b96d604ba20fc36b1bd1066e3f6819b83361f9a19fce97067f0cfc74c421d9b1e087610e8d8c8323064420fc17b0da107de59981f7955607de0fb87ec880f2ccc203cb35080f20bc203c791080f098c30542cb86f20b2e1658b3487cf2cb41f3c61502c50e6e2398b2c86bb135c1aec36f0a350cf616587d084a7094c2e2433195260cc64cb8331913a189a174ceab05d30664174c265038d0b0e24a82c389860b0e2178b3c852f019c19e425b9692096e18785b684a31724128c5bb03db0c3c5a441eb882a07ae3b581eb8eae07ae46c87e083a3363c0e8c72f1b19071e30781c788961dea0d0cb5d0343072426e418f8412063e0c781fe833f01b40cfc1b3033f07140cfc607022905e6326817988de2cb20b6cc3302db01b461a415d9bbe057613f8de0803f3b6400fced7003f007c0aec8d71699051641d814590921b62099cd65026707ac6b140ed837603b60e080ed837a03b63e480ed8c9a2caa06ac9a508a90266193857e80ab0e9c1ae404f8f02013e0b688868053339c014c14519c9007e76c801f91c63b5a005cb2d00170354005c00b003f) (ReplayFast.packedGroup 6 0x25062818620927f16fc49fc4fb0885243e48785c2927b2d1c49ec56b094524ee249893b89221712345c95b0d172584345c95f0d171a2c59e4939830e24e619588188fe31ffc3f8caab0fe124de1fc8937830a10fa197cb35065f0d5c197c32f0efd24d63ee8b3c926705f42be49318c3a1112497c7ff104124b60c2892a8f7b0fac3de492b888624ae21f892b87d6187220bc417040d0aa6154812e92530ff4095487580c621d6035887590ea2cf2493cb45124f126c2da492580d604a2491cb2f124706ec491c8251247181c25c4921966224861358921892e168637b85a0923f15ec597491b8316112248cc587168d24560d9891584e60a82487c00908dd2436303890d8b861f9a485c49103fd1dd63ba8b32921314c43684907965e241e58f89078bd6241e59a8907842609620a7c14f040d241676189058c8a3b02481c05d059124065a384c291ff2cf447fc16f11ff1f5c47fc8a70e7123f63c78b2e91f7124407142219692088659982218da2088622882218c6a08862c782209187126c0ff47b98c3618820cac699032b06543dc4833965e20ce31182f88f732d143dcc4911141188603586218c422cf2203c56d0cd1065634c8195832a128a173c4071665065634c8195832a0b9e59b82e791f20b9e5a382e795260b9e54882e78f8e0b9e3e282e78f720b9e3df82e681cf19dc073c0e710670344419c6df106712ac09346cf8ad61b3e2ba883282930a840a4c209029307fc0a4c1490d9f021417242e7898e0b9e0c382e789860b9e59f82e7965a0b9e06d82e78b220b9e04982e782c60b9e07882e788960b9e17386cf967a1b3e31086768d63131c358c4c505f119de0928677825e193e07984aa8c4301b4310c0630c43193c2ee42e7965a0b9e06d82e78b220b9e04982e782c60b9e07882e7881a0b9e59b82e796660b9e42282e78c420b9e2b682e796920b9e58d82e68c432ccc310cb2d0c43036c310c1630c432cd4310c6b70c431b3c310c6af0c43188433bc2d90cef12ac33bcaab0cef04ac203c6770da10b9e59982e7908a0b9e20682e796920b9e35882e7880e0b9e55182e785ce230e3f388c38542230e13188c291f32d1c47cc00b094523de15684828abb07bc2aec1e90ab923d603188db8c9e1c2a391cb47098506563918195832a0cb245bcb47116f221c45bc4a3113b15b43bf47238e4622765a384c48e4721ec391c1950e471f14391c4c70e470be4391c0930e471644391c0db16591c7e097871f818a1e622fccb470bf3002c25144079692101e35884079546101a1dcc2af0771132e0d285f885d30ba4597449d89962d121a7c49d069d00de01b8d888137026c44e41d58e46075659581d583aa1c7e38f8b30830f061c59641e580fa0792321c6431661071e0e38b2e86db0db4595404f809e2cba44bc0db11b510862108b308aa7154c59b440f881e2d12442c78f116d15e62bc8b3681af035c5984331910a2cb20fdc1fb168906ae4b2833082eb06ac0ba44e1912e2cba192c4e10649213e34c884e917722ec59b44f189e22d12479c27f0d4923c659a88f1860223c62b686a491df2d14477c57111df1244477c2bd0b69234e76388d39d92234e4698ec291db0fdc476c3f908d910b621685be8f6720f447045f38ff617ca0f9c7b303e707cc3d648eb8b7223ae5cf85be855f0cfc157c2af167d116e0dd845a91d32cdc474c6fd11cf2cdc473c837103117ce2f98b3291cb2cdc472c6fd11cb20241e940ed81da07fa471c7fd111923865a488e1861e0f6a46fcb3711bf1ff446fc84310311c463888b4491bb2d1446ecb2111bb2d1c46ecb4911bb146435e47e99bbe1fa613b8de0818b0494062c0c5025d02e605c8b3288b3083422cc4590fd1236e59888db81be236e06c88db8a061f222aac4310aab155424648d781a62bca46ac49311ab12442e248d39d82234e322873691a33b8c468c3c911a30f1432c48cf8afa233e1cc8b4a863f2d2418fc41d063f0c7c1ed44179666105e23784168afb142c2bec4430afb13ac2bec4e90af9233620c8b4a919710fc465c4431197102c1ff47dd8fba232e5f687b68cb322d432cc65911973c4c2a348c981262326047877a8abb157459948c7842e20d2461c1bb0ef51b5e0bf86d6917f124c45fc4910fe104f60b28105827a0412319c3c90c67151c319cf13078b1d441e2c3c50c6718cc76e48b7892a142a20bcb33082f20dc20bc6350fd1103e550840f92be1232001c417000500fe01f8b328007103c001c6950007000c16843d98e360f622bccb250af10a5e14b8b3c91432d14450c3f70fe91fbe45b8b448f3301441684773874e1dce1f9843e8e9f09843a7c2650cd916165978585917a1dea106c7e7041b08343f4416f8f5a05be0b787d689e31fbc278cbdf0fe105360a7814d829a100a1f1c6df07c70f8c09343c1875e10fa061c7f50187030c2b143b38ee60ece77283b38ea60ece78a83b39dc20ece3a883b39e260ece1e083b39dba0ece3a783b39e220ece1d984f189e216167b2858589de0ef223ec2e508fb11f42c2c52d0ac510060e884018f3210021cac731072b0e542c2ce390b0b14942c2c75d0b090ede1db88a08ebb363c3aec7471b19151e78a85478782151e3b0875c884f151c213435192b20d464b282d881d32cc4074c1c301d10cfe1a8833f867e2caa3aecf630eb9)) (q (ReplayFast.packedGroup 6 0x32e2c680cb8a32032e29180cb8526032e06580f78e122cb2065cb4501972014065c0cb01ef061c07bc1930bd5032e5a280cb87fa032e2028950817f003405fcb33017f163405fc519017f2d1405fc28b017f148c05fc293017f148405fc0bf0197032c07bc0f702170acc085c10b02d70ff40b5c6df02d705ac0bdc40509ed05ae402816b830e05ae205816b832605ae3d9881882171a94085c5af021705ac085c0950b8103de59980f7900a03de16480f783da03de33880f78d1e24a2065c0bf01970034065cb3301971464065cb4501972014065c29301970f34065c43101970af4065c5cf019701cc065c49301972cf4065c0cb01ef0ff449240bf801a02fe28c80bf851602fe14880bf8a4602fe1e680bf817e03de42a8b3c81970fe4065c97101970e9c065c3810a1502fe59980bf968a02fe40280bf80e602fe1fc80bf92da02fe21880bf86ee02fe16380bf83da012e27b86de801b1634006c519001b2d14006c805001b0a2c006c291001b148c006c293001b1484006c3cd001b012c006c181001b2cf4006c073001b10c4006caa3001b2d24006c00d017f20dc05fc30f017f254c05fc6a5017f220405fc16b017f02fc065c97501970fe409540bf968a02fe40280bf909e081a006c5c7001b1464006cb45001b0f34006c805001b0604006cb3d001b01cc006caa3001b2d24006caab001b2aa4006c431001b012c006c58d001b0a2c006c291001b148c006c293001b1484006c00d017f0fe405fc5c5017f213c05fca15017f03dc05fc881017f0bd405fc0bf01970c9c065c0d3019707fc065c2070197038c065c1db01970444065c90f01970774065c16b01970224065cb2b01971c6c065c6a501971e44065c8b30197141c065c7d5019705ec065c65b01972cb4065c2d90197042c065cafb01970b44065c77f0197185406540f783fe03de10380f781c603de00c80f7812e03de59580f783b603de07b82b791060ade15b82bb92820aee2618b3e856f191c15bc4c3056f2cfc15bc383056f130c15bc4c70a6903de03480f683b72cbc26240f782c603de01a80f780de233a006c519001b2d14006c3cd001b2014006c181001b2cf4006c073001b2a8c006cb49001b2aa4006c431001b012c006c58d001b0a44006c293001b1484006c00d01ef25d407bc5c501ef213c07bca1501ef03dc0edc94903b70f6c0edc88103b70bd40edc4e903b710740edc82303b707fc0edc20703b7011c0edc03503b503de0ff80f7840e03de00c80f7812e03de07b82b78dfa0ade41182b7808e0ade22282b782c60ade01a82b780e2233207bc2b701ef243c07bc81901ef0c0407bc8c301ef2cd407bc79101ef141c07bc94f01ef1dfc07bc81b01ef194407bc23308b101ce39d8b44801b0a4c006c523001b1464006cb45001b1634006c04b001b04ac006c125001b01cc006cb35001b2a8c006cb49001b10c4006c00d01ef058c07bc03501ef164407bc06501ef025407bc04701ef03dc15dc5bf05770c6415dc4e9169501ce28c8073968a01ce5518073886201ce1498073809601ce09580738b1a01ce291807380e60aee1ed82bb812a058a039c51900e72d14039c29300e7012c039c12b00e70604039cb3d00e71634039c80500e70a44039c52300e71484039c3cd00e701cc15dc2bb12af255c4acc5c512b325b44a849579546255e5a489578862255e09289578256255e40289578926255e50a8957840e255e487895780d2255e459895781ea255e30e89578b7e255e26c895789d2255e01a82b092ab08cc40d45c78302171e59e85c78096171e28c85c7968a171e40285c78a46171e14985c7879a171e3b385c78b8e25562c98955825625564b6895092a72d244a9c83712a70c3c4a9c8e112a702542d7495182c6254604a8444929b0ff44a6410b800a042e057810b8e06042e16c810b821625463ca881a910b0e9c442c449110b02540b14799874e1e661f9843e83030a442fa40cf874e2212025c2910097012c067cb3d019f1254067c06b03fd02560778095819e1e62025c51900972d14025c805009707b4025c18700971634025c28b00970a44025c3cd00972544025c2090097081c025c04b012b124c04ac5cd012b064c04ac8e7012b16bc04ac6a5012b016404ac181012b011404ac0f7012b220404ac0a9012b02545a549518a3225465a2895183da25460c389518b1a25464028951851625462908951879a25464a889538326254e5f7895391ce254e2e689538d4a254e0b5888092a314644a8cb4512a320144a8c1ed12a3061c4a8c58d12a30a2c4a8c52112a30f344a8c48d12a322044a8c16b12a31a944a8c8e712a3062c596494f8faa253e031850286570ddc195c207065710c4195c4930b9907b640281ed927207b619581ec929b01ac092494b8a0e20ba4a4c3371031244e2098444862f0c5c2d74853968a214e55188539636123218bc31710a70c3c429cb3310a7214c5a448c3965e1312217c469085d0f661ec8b308c63019c46143a3874618c648b8631922618c2155c7a905570e64155c3ad0555251e1fb86f2928b018c092494383060f5a3adc8830eb7188459f432b86561d6e0c3875b900a1d6e58d875b8bd61d6e49c875b966a1d6e429875b862e2cca2ebc4cd0baf1fac2ebc6af0baf08b42ebc2170baf1d642ebc75b0baf175c349494181c6) (ReplayFast.packedGroup 6 0x7de24a81f78a1607de25881f780d61b820cdc1f70337066c16c41d5968a07563ff8852838307040eac1d5165d171e03585c780da24d22e0cb370b8320642e0c8e70b8320fc1bb444b830a112a27bcb2f09ef1da427bc75709ef1dac2c24477832a2232232ca1708cb01ac59e444f8f1e0cb220fc093083f113c2c8441196621046070862688133ac4204c75108133b3477043fd965a0ff606c8590879b1fe423b4381968e12c218bcb45062f0fec493430782221bea17fcb3505ff38dc17fc75d083d0b2618382c985fe14fa15ec25d0c310aee18482bb90e62cca145cb350517141c145c9550efd07b614581ed83da0cb2149c40d052715b42664291881a2272145c1ed0517064c59b421b856a086e15687ea83db0034596404b966a012e5a2804b900a012e18b804b85de012e417804b8e8a012e283804b882a012e52382bc801b1464006cb45001b0034025cb2700972c6c025cb49009707b4025c04b0437107410dc17d043712d410dcb3f0437110c10dc2910437131c10dc4c50437163410dc4fb0437140410dcb2f043716fc10dc5b9043707fc10dcb9f04370c6c10dc21b166507b614981ed8a4607b628c81ed968a07b600681ed83da0a2e58d828b96920a2e592828b900a0a2e1cc828b89d20a2e20c828b8b1a0a2e2df828b88620a2e285828b89261292025c51900972d14025c00d00972c9c025cb1b00972d24025c52300970a4c025c04b0575083630a820d85be0dfa025c29100971464025cb4500970034025c20d00970824025c52300970a2c025cb1b00972d24025cb2700970b24025cb3300970b34025c1850097044402542cd96660b361668381973e0b1a164c2c9062f2cbc26242c985220b2610682c984120b2616483178436131a177c88b16890b2659f84c284372cd410dc3cd0437146410dc2c90437086c177c63b05df1dec177c1850c45086e3a2821a85931e44164cb4505932014164c7c3129d086e1e6821b8526086e291821b8522086e28c821b968a086e006821b83da086e402821b857a086e10d8b3c857b1cf415ecb45057b034c15ec429057b1f3415ecaa90a0d0836149820d841a0af60c28590841b1464106cb45041b0034106cb1b041b2d24106cb27041b12c4106c521041b181c106cb33041b0f34106c293041b148c106c805041b024c106c1e5041b2cac106c4c7041b1314106c58d041b2cbc106c71b041b0be4106c77b041b218c106c20d057b1e4415ecb350577061415dc3e7056f0f84489420d898a0836597820d8e360836303820d966608362e1820d921a083610682b78faa0ade56282b795520ade32682b78c8e0ade32d82b788ca0ade39782b782f60ade16c82b78a0e0ade1f082b7800a18e210dc495043701ac0ff4219806a2d2a0f6cb2703db0fe40f6c1ed04332cf410cc3a70433061421f41ed87f207b64ba817a83030fe40c0c185088905ee0c2817b92a204aa0b5c309102d043e5a4810f81fa043e2b482f482172cd4085c83702171e44085c6b702170afc40d40f7948e10a205fc37b017f2d7c01d400d801a02fe59980bf8a4202fe28c80bf968a02fe40280bf817e03de42780f7852203de10380f78c0e12c205fc10b017f146405fcb45017f02fc07bc00d01ef2ccc07bc80501ef0a4c07bc52101ef03dc087c96d021f2734087cb3d021f2534087c193021f15ec49140f78a3203de5a280f787fa03de05f80f7900a03de07b810f821e05ae21f8504821f061c087c19307a503de05f80f7801a03de59980f78a3203de5a280f7900a03de14580f7852203de29080f7879a03de3c780f7965e03de07b810f83da043e195810f8c0e12e207bc0bf01ef1e3c07bcb2f01ef042c07bc51901ef2d1407bc3fd01ef003407bcb3301ef163407bc80501ef0a2c07bc29101ef148c07bc29301ef148407bc3cd01ef253407bc12b01ef049407bc41101ef2cf407bc6df01ef01a407bcb2b01ef01cc07bc96701ef256c07bc00501ef13dc07bc2d901ef2d2407bca9f01ef03dc087c861021f043c0b5cb3502d705ac0bdc32b02f71a940bdc21b0c0d05ae59a816b8dbe05ae597816b862205ae222816b812a05ae204816b85de05ae10c80bc821f191c087cb49021f148c087c3cd021f1e6c087c7d5021f1bd4087caf5021f2934087c625021f000c22240f78a3203de5a280f787fa03de29180f7801a03de59980f7852603de08580f7825603de36f80f789ee03de5a480f7900a03de14880f78b1a03de14580f7888a03de04a80f7821e03de07b8336821f17ac087c819021f0c5c59a410b8a32042e5a2810b8216043e087847482170034085cb3302170a2c085c5210217042c0b5c2cd02d7181c258410b8a32042e5a2810b900a042e05f810b879a042e3b3810b967a042e4b8810b874e042e1fc810b83da10fa05fc0bf02170034085c51902172d14085c80502170a2c085c29102170a4c085c3cd0217042c0b5c2c902d710c40b5c07302d717d459e410b87fa042e0f6810b88ea04aa05fc00d017f2ccc05fc519017f2d1405fc291017f0a4c05fc0bf021707b4085c40501ef2d1407bc1ed01ef0ff407bc2b301ef10fc07bc2070a01032e23f8206817f003405fcb33017f146405fc28b017f0a4405fc3cd017f02fc065c2bd01972d14065c805065502fe14580bf801a02fe1bb80bf817e032e5a480cb9666))) (q (q (ReplayFast.packedGroup 6 0x18c60c583368af70cd42bdcb290af71bf42bdc9170af72f342bdc6510af719042bdc0df0af71c5c2bdcb470af716442bdc4370af715ec318cb450c6325c4318c9d50c630354318c3db0c631844318c699094515ee38b857b979a15ee326857b965615ee328857b8c8215ee37e857b8af618c65978631965218c640c8631837a18c626786318c621c8612c8721967a1c864b7872193aa1c8606a872196921c861ed87218a5a1c86434872184262cd238bc6fd0e2f2f3438bc179123d1c2625181168dc701ec371c07f0d491b6636c8b348a8f07042a3c1c30a8f1f2c2a3cbcd0fa1034606886e288131c84204c71705d90efe03a83bf9d760efe75b83bf9da20efe77283bf8ea60efe00083bf8a8e0efe1df84099e26102648284088df7181c33046f584d61bbe59886ef81b60a7a370c1890dc305f45a545a18b420fd2364c26b06c1198633083768d2310c4246462d80ea18b2319c3cd16610f0e3bc83c28c5b3b8c31944db966a136e13a84db966a136e09d85ae843b057410e433f81360cfe01b833f804e0cfe03a833f855e0cfe0ae833f8ede0cfe6cf833f8a260cfe6f6833f9c0a0cfe3a4833f8da60cfe3a6833f9af20cfe6b9833f9b0a0cfe6cd833f8a220cfe6f5833f9c020cfe35a833f8e820cfe3a5833f9d4a0cfe75c833f9d9e0cfe3aa833f83960cfe6c0833f9b2e0cfe1b5833f9bd20cfe6fe833f8d3a0cfe39f833f86960cfe751833f9d6a0cfe765833f9dce0cfe3a9833f8a8e0cfe789833f8ea20cfe771833f9d8e0cfe758833f9d420cfe1a3833f8e6208762de821d8c5a0876706821d86b60876099821d8cbe1ca20b6c50702db22c439c4027806e009e0b68027843a009e59a8027804e0cfe3ae8da8843b00dc10ec16d043b009c10ec21d1b4d00de04d80379af200da0aec15d067f1fa459842af855e0cfe59e833f867e136e26d8b3e82db367c0b646578e3a195e54887c8874b18741d2464580da07fa31cc97511ad026e04d86279a56189e0c38d2889b7195c26dc4db1655189642d86258f42189623c82d887db2cd41f6c0df07db19041f6c65107db058c1f6c3ed099917ce76585f39d6217ce77385f39d8e17ce00088d08b9f094c2e7c8370d9116ce0c5839a8b130e2c2c4c01b09e512de3578b3487fb14441fec38f07fb369c1fec21d1b2d0eae75d83ab9d9e0eae76883ab9d820eae3228eb486d310c42b2436782860d9e30e836785a20d9e29783da8687050c59a4297912606e20fbcb2f03ef131c0fbc4b703ef0be40fbc61b167d029e25880a7897a0b9203acf0f00eb0ebc786404d966e0136298804d90d20136599804d8ffa205a019c04d00672d24019c9cb00670a5c019c5f300672cf4019c06b006701d4019c0a7006700cc0fbc1c103fd00ce0c9803383ee00ce5988033809a00ce14b80338be600ce59e803380d600ce1f98033875600ce4e58033969200ce03a8033814e00ce1b4803386ce00ce019834387fa0d0e59683438f920d0e48d8343912e0d0e2d98343818e0d0e1f3834386862caa053c493014f126c2364075832601d62f98075967a01d65a380758d3201d60fd8075806601d64de8075939e01d6443807586060cda019c19300670134019cb4900672d1c019c5f300672cf4019c9bd0067273c019cb35006700cc03ac075014f1a64053c887014f07ec053cabd014f120c053c253014f20f41994075832601d60fb807587fa01d614b80758be601d659e807587e601d60198075892601d6596807580d601d61d5807586ce01d644b80758d2201d6413807587b201d6595807586862212019c1f700672cc4019c19300670134019cb4900670a5c019c5f300672cf4019c3f3006701ac019c3ab0067272c019c03300eb11b403ac5cf00eb126c03ac7c900eb2cb403ac36700eb037c03ac5b300eb246c03ac82700eb058c03acb2b00eb0d0c04a4033832600ce0268033968e00ce2f98033967a00ce1f9803380d600ce1d58033937a00ce34c8033892a00ce596803386d200ce48d8033818e00ce0538033910e00ce251803382b200ce072803389da00ce1c38033904e00ce2c4803380ea00ca2f9cb47114516ce06f85b38c9a1a422d6c4310b5b2a8c2da4297968e0a5e14b85ad967a16b648885ad967e130a14bc5ad052f0a5c2d9c3fd0b6707dc2d9cb310b67064c2d9c0ed0b671bbc2d9cb450b67173c2d9c4c70b670be42d9c871091d16b659f84ba87fb2cbc14bc4c5168d03b60c980ed812603b630d80ed87fa2caa026cb47009b0134076cb3d1145013624a804d809a03b65a380ed83ee03b659880ed832603b62ea80ed8c7203b659e80ed87e603b62f985ac809b07dc026cb47009b064c026c625009b18e4026cb3d009b0fcc026c3ab009b01ac026c627009b0d9c026c699009b02ec026c04d01db2cfc076c91701db2cb4076c50b01db246c076c5b3066d013659e804d852e0136224804d9656013630e804d81da0136348804d809a049a31cc9110c73130c59f4627968e189e0c986279146189e2518627967a189e1d586278892189e2d483368c4b1894313c495167918965a388a281db03b459845ad968a16b61d785ad892216b62da85ad8b5a189648b8625967e130a2d6c50b0b5b16b422440ed87b203b60768b2e8b9f070422e41f7968e07de26181f7967e07de48b81f7922207de59e81f7875e) (ReplayFast.packedGroup 6 0xcb2081cb49020704b4081c5b302072cbc081c0df0207062c081c5910207058c081c04d0207094c081c64d02072cac081cbcd02071944081c2fb02071c0c081c13b02072ccc081c25902070704081c7af02071f04081c71d0207040c110c3ff04431244110c5ad044308841034259831609662d586a280a70b64029c63500a504b6026812d979a04b659b812d864204b6096825997b209663438816844b1ebc112c651044b1904112c2d9044b0fb4112c229044b0854314417982c605e6381817982761e1a096cb37025b0c84096cbcd025b24e4096c37d025b0e6c47e41039666040e5a28103807e040e55181038cf60f3a029cab30da101360268053968a014e029810387a2040e592833280a72d1c029cbcd00a7014c081cb2f02070b8c081c32b0259014e0c2839a809b0bdc026c367009b024c026c179009b2cbc026ca43009b2d1c026c12d009b1934026cb2b009b2f34026c281009b0894026c18b009b0f44026cb37009b16ac026cb1f009b2f64026c1c1009b2d24026c817009b15a4026c56d009b15ac026c845009b2cd4026cb33009b127c026c04d00a7014c081c5610207158c081c10304b30ffc12cc25909010896096822585ee08961b3822582f208965978225968e089620682258c9a08965958225979a089606f822582c608961998225889e089659482258b5608965928225963e08963d78225969208962b68225844a0bfe43582ff899a0bfe35c82ff8bfa0bfe22282ff90ae0bfe2cf85ca844b2d1c112cb49044b15b4112cb35044b15a4112c0f1044b0a04112c817044b0134112c845044b2ccc112c053044b0d94112c563044b0ffc112c103044905760ae82fe855f0abc46943b38c4e0eda03ac07507650e560ae8394877305741dcc0750771055e31381568e430abc39b4393855e0e4a369c2af0da50d6e0ae835a804f009c390c15d0edd1c5e0ae8717804e1d92387c15d1bd11b661578ea08c6301d47884037806e367a04dc09b1ae5182e01b8da08b8305746f5459582ba37b22bdc2af1d4515e61578ea48a9b01d4789450580ea3c5225bc09b1ae10d9e06f8367968e0d9e2c8836783160d9e59b8367825a0d9e17b836797b20d9e0c38367979a0d9e58f836796920d9e2b68367966a0d9e40b8367908a0d9e02683678ad20d9e0af836781e20d9e1e8836780a60d9e2b083678ac60d9e081836680a72d24029c053096f124445543db8d320f6e28c87d086cf0ffc1b3c05101710bde09682f7979a0bde17b836782f20d9e597836785c60d9e5a3832b965e0cae140832b889e0cae19b83d285ef037c17bc1850b210b8e0c582e3966e0b8e3c783d480a72ccc029c51500a7145c029c0b900a7181c029c05305a10a060c3828180160cca0e4c1b50393072417241bd99ce06f601484b6826f015c104412d825a04de0c58336825b2d1c096c335025b1934096cb2b025b2f34096c0df025b131c096c12d026f2c7c09bcbd9026f2c9409bcb49026f128c09bc709026f2d1409bc517026f04dc0dec093037b05e40dec5ab037b12840decb2f037b07040dec71d037b1ebc0dec1bd0503061c140c6790503219c140c16305030d9c140cb350503127c140c50705030d04140c28105c710c4484428196920a06201828187b60a06054828182a20a0620e82818c3a0a060f2828185ca0a0600b828180ba06ba0decb2f037b12840decb49037b205c0dec1bd05032cd4140c04d0503127c140c507050320dc140c40305030f6c140c34105032ccc140c15105031874140c2e504b3181c12cc01704b30a040d741bd902a06f61b381bd85e206f636c81bd82b6172209bcb49026f208c09bc15f026f0d9c09bcb35026f013409bc817026f0f6c09bc837026f187409bc095120504b62bd812d866a04b6326812d965604b65e6812d81be04b6282812d968a04b60968137812604de0bc81378b5604de59781378e2a04de3e081378f1e04de2bc81378ece04de1eb81378d0a04de59e813782c604de256813789c204de17b8b34825b1414096cb45025b2d1c096c335025b1934096cb2b025b2f34096c0df025b208c096c15f025b15e4096cb2f025b06f4096c4cf025b0964096c2e3025b04b409bc213026f1c3c09bc60b026f2cd409bc825026f081c09bc5c1026f2cf409bc493026f10c43d1412d829a04b6103812d825a04de09b840285c72d14171c57905c70964171c5eb05c7237c171c90705c7128c171cb3505c72ccc171c1e905c71a64171c2e3065514162bd8505898e141619a85058c9a14165958505979a141606f85058b2a1416049850582f214162d58505965e141638e85058e2a14163c7850587ae14161be850587a6141625085058c621416282854d966a1536434854d8a0e15362a687178c1a1c5e4168b3c8a0b2d24282c1630a0b04ec282c8cb0a0918c60b186318f1e18c638a86318e3a18c641e86318b1e18c659a8631905a18c63818631827618c659e863187fe18c63068631887e18c605884148b2b037c2cac1850b210d9e5a4836782760d9a2bdc3350af719042bdc57b0b2b0e0c2cac5950c63062c19b4595867616565a385959652165637e8595979a165606f85958e2e16562c8859582be165621b85958b2a18c634c86318c621c863088721881e0f6a318c5170c631854318cb350c6317ac318c8190c6321a41ed457b8af6)) (q (ReplayFast.packedGroup 6 0x31e5a380c781be031e32680c7966e031e0db80c79636031e59080c7966a031e71c80c79052031e0c2802080571594015c4470057142c015c69500570324015c0a90057052c015c4230057109c1c24021968e008601e8021898600867768021870200867af80219f8200866bc80219a02008601480218b1600861d480218766008604d80219b0a00863058021879600867e880219ce2008632680219656008632880218c82008606f8021873600862c88021806a00860b180218e06008641680219b4e00860498021810e008609a80218276008659e80219d820086289802187fe00862ca80218d2e00862228021887e00861e080218e2e00866f9802187320086702802183ce00863a480219666008670680218da6008632a80218d660086010802b8e8200ae0ab802b8e9600ae0e5802b8af200ae6c0802b8ee200ae6ce802b87fa00ae2e0802b9c0200ae337802b8e7e00ae1a5802b8af600ae1d5802b8eaa00ae0bc802b8ebe00ae329802b8056031e28a80c78a2e031e15880c787ce031e6b180c78676031e06381d18cbe074616c81d19d52074638681d190b6074675a81d186d6074677281d19d96074638781d19bfa07460e883bd948e0ef644883bd8f560ef610887d880570e64015c1350057021c015c49d005712f4015c2b1005505e62b6817982f20ef628b84a2836f2cd40dbcb49036f12c40dbc56d036f1c240dbc4a3036f145c0dbc3bd036f0f140dbc189036f05f40dbc43d026f2cac09bc221026f142c09bc52b026f13ac09bc1b7026f119c09bc1e5026d0f165a483c587ce0f161ef83c58a5e0f1620983c588920f0e27d85be877b145c1decb35077b2d241dec18502f10ee617983b981160bc21d1c693074718a41d1c7e307472cf41d1c3af0745014e0298b32876f216c16c43a387e20e8e03386ca84532cd4114c83704531e44114c6af04531adc114c81b045308a41d1c21507471d6434941e78206079e0f181e783ce0e8e01883a382fa0e8e2f683a388ce0e8e09f815e80631644018c163006304d4233402b806200ae01584fe86f702041bdc0850d490d9e0d0882a86cb151c1b2c22106cb0d941b3c18506cf12c41b3c4bd06cf058c1b3c13506cf0794103436589620d9625e836584420d960af83658b220d9609a8365827e0d960c483658562081a1a7c067069f033c1a4c52b03fd0cae59b832b903a0cae408832b91920cae411881884cf119c2c841b782be06de0db8267827e2d2a00ec01d02bd090e368824384ce22ca0e8cfa103a316f40e8c73103a30d1c0e8c6d903a33ac40e8cec703a33b8c0e8c3c503a318b40e8c3c903a315340e8c76303a314140e8c76103a33e640e8cf9703a33d8c0e8c24303a30d3c0e8c1d106573d84195c72906570ef4195c35b065718c4195c52506570f0c195c3450e410bfe39f82ff87720bfe1a5857a85ef2cf417bcec105ef22bc2f9422f99ce08be0828ce4823b08bc08e41b7836e2caa00ecb2b003b159400ec439003b142c00ec4eb003b14ac00e404d809a0b62171c4eb04d10136599804d906e013215fccb3057f19ac65a42bb8a6216d2140c2f5050314b4172422588a608961f8822484b32e842df411d844e2d2a00ec17d003b2cac00ec4d9003b13a400ec467003b015c00ec209003b079400ec01d023b149c08e41b780ae06da112c5a5044b13ec223422189d208861cc850a80432cac010c31300430e2c010c063004300840ff41b7841206de00e837a825b142c096c4330b71040e103810396ba15c205fcb35017f09fc179405b817e2caa026cb33009b18d4026cab70da100f6326803d965600f65e6803d8ca200f6320803d81be00f6026803d825a00f60c5803d968e00f62d9803d866200f62c8803d82c600f6597803d812600f6521803d820600f6180803d861200f659a803d966600f63c8803d836e00f6110803d968a00f615d803d964600f6357803d8a8600f6443803d842a00f6114803d8a8e00f6314803d8d2600f63f1803d875e00f659e803d869200f631f803d80ce00f602d803c84430c24110cb3304430c04110cb3504432cbc110ca430443037c110c5910443024c110c64d04432cac110c3310443094c110cbcd04430e8c110c44f04430be4110c4e104430894110c41504432adc110c66709e906de18081b7966a06de18481b7966606de3c881b7965e06de52181b781be06de2c881b7812606de0b181b78c9a06de59581b7866206de12981b7979a06de32881b78c8206de0db8221968a088615d82218d5e08862a18221903608864438221842a088615f82218452088639e8221895a0886314822187f2143a0dbcb35036f2ccc0dbc791036f2cbc0dbca43036f037c0dbc591036f024c0dbc64d036f2cac0dbc331036f2f340dbc651036f0e8c0dbc44f036f0be40dbc4e1036f07040dbc71d036f08940dbc6a3036f12440dbc1b7082d040e09681038316040e5a481038206088658f86a282072d24081c12d020716cc081cb2f0207037c081c18b02071644081c09302071934081cb2b02072f34081c10304432cd4110c22104b3070412cc7c104b31c7412cc71504b3163c12ccb2f04b3290c12cc44f04b3128412cc4e104b3141c12cc60d04b32cf412cc06704b31ea412ccb4504b311d42564221825a088606f8221831608862c882218c9a088659582218b56) (q (ReplayFast.packedGroup 6 0x12f400ac473002b12dc00acd85002b182c00ac513002b165400acb2f002b1d7400acd9b002b144400ac5c1002b381c00ac717002b38dc00ac749002b1b4c00acec1002b088400ac4c3002b3bb400ac4ef002b2cdc00acb2b002b2ccc00ace0f002b181c00ac6b3002b1d0400ac74b002b15e400ac771002b004400ac3a9002b0ecc00acd6d002b360400acd97002b0dac00ac70f002b380c00ac66f002b1cfc00ac34b002b15ec00ac02b002b1b6400ac347002b057400acdf3002b070c1034011897a00463038011967a00462628011965e004659580118b1600461d0801199ce00466728011837a004627980118716004606380118d5a004609c801182820046354801185b200460088015814e0056220801589ae005619d80158d7600561928015875a00561af8015802a08361b1820d863a0836134820d846e08363a3823483cf2d140f3cb3d03cf25d40f3cec103cf13140f3cda703cf35e40f3cb4903cf12c40f3c4bd03cf11cc0f3c4b703cf36140f3c60b03cf144c0f3c59503cf2cbc0f3c75d03cf366c0f3c51103cf17040f3ce0703cf1c5c0f3c4c303cf131c0f3cfd103cf3efc0f3c3cb03cf1afc0f3c65303cf13bc0f3cb2b03cf00a40f3c56d03cf162c0f3c4a303cf0ea40f3c69903cf00340f3c3b303cf37cc0f3cd6d03cf38040f3cd8103cf1ad40f3cd9703cf0eec0f3c36b03cf1b4c0f3c70f03cf37f40f3c69d03cf0e740f3c74b03cf15e40f3c77103cf00bc0f3c79103cf0f340f3c2ef03cf151c0f3c75703cf1da40f3c41503cf079c106c04d041b2364106cafb041b231c34941e78c0e081a017cb49005f15b4017c4c3005f3bb4017c4bd005f11cc017c4c5005f369c017cb2f005f35e4017cb33005f383c017c315005f181c017c5bd005f0e5c017c34b005f15ec017c02b005f1b64017c347005f0e54017c65f005f055c017c01b005f00bc0f3c3b503cf031c0e8c0a703a314f417a405f8442017e261805f9dda017e262805f9b4e017e597805f897a017e258805f89de017e7af805f9a02017e595805f966a017e71c805f8052017e2b6805f8946017e006805f9be6017e0a5805f874e017e067805f80ce017e220805f89d6017e295805f8026017e102805f80b6017e0ef805f8102017e042805f83ca017e018805f80be1a920a5cd79029711cc0a5c4b7029736140a5c60b0297144c0a5c595029738140a5c58b02970ea40a5c3b3029735b40a5cd81029736740a5c3fd029717040a5ce0102971ad40a5c74102971d2c0a5c57902971c5c0a5c74902971b4c0a5cb3d02973b040a5c7710297005c0a5cd9702970dac0a5c70f029737f40a5c69d02971cfc0a5c34b029715ec0a5c02b02971b640a5c34702971cc40a5c5bd029708740a5ce0f029738340a5c157029719540a5c6070035005e6c780179b1a005e3ab80178456005e07b84008027005c009c00f0027004c0a5c6e10c7d0056595801589e600561c580158022005600a8b4a826f2cd409bc6d1026f013409bc243026f2aec09bc28b026f1c743e84001872600067668001855e00067738000818f162459540538692142a026cb33009b0e2416c401b9656006e189801b89e6006e1c5801b80360136031811480572cf4015c3ab00573e84015c4e700571d8c015ceb700570efc015c2f7076d0006000862c803b2d1c00ec01d00572cbc262402197d6205a00ecb47003b2cdc00ec64d003b2cac00ecbcd003b037c00ec01d0043061c010c67900431bf4010c8230043002c010c8790043219c010c39b0043024c010c7090043131c010c4b100431284010c2f900431ebc010c71d00430084015c50700570d9c1214021968e008625180218a2e008659b80218ca20086320802181be008659a80219c7200861e280219052008658d8020803b037c00ec64d003b190400ec651003b2f3400ec03d003b2d1c00ec0c7003b04dc00ecb37003b2cac00ec381003b0074015c69900571464015c51500570d9c015cb3300571e44015c837005711a4015c81700571d5c015c7eb0057206c015c233005718d4015c6d1005710c4015cac90abd00761c0801d826e007659b801d96560076251801d897a0076206801d86ce0076599801d8f22007641b801d905e007635b801d902e00763ab801d803a00ae58d802b964200ae029802b800a00ae2eb802b8d5e00ae59e802b82c600ae1d3802b87e200ae112802b82fa00aa00ecb33003b20dc00ec791003b128c00ecb2b003b2d2400ec93d003b052c00ecb3d003b175c00ec01d009b01340e8c63503a30fa40e8c77f03a31b440e8c0f706d1052e067814b87e2052e112814b8b3a052e5938564803b2d2400ecb33003b1adc00ec837003b1e4400ecb2b003b175c00ec2d9003b013400ec635003b0cec00ec77f003b1b4400ec2d1003b041400ec0f7003b10c400ec01d0bf904de59b8137965604de2618137870204de0a581378d3204de28c81378a2a04de28b813786ce04de59981378f2204de41b8137879a04de2a38137902e04de3b581378eae04de3b48137826e07465a481d18ada04b209bc053026f2bdc09bc835026f08b409bc217074504b6595812d969204b61e2812d831204b60be812d826e04b621e812d89f604b6106812d825a07460af81d18632074603e82aa8297128c0a5c2eb029706140b140c78c82031e32880c7807a) (ReplayFast.packedGroup 6 0xf409bcb47026f131c09bc011026f193409bcb2b026f2f3409bc0df026f0d9409bc7af065503de01e80f7968e03de59b80f7896203de25e80f78c9a03de59580f781be03de5a280f781ee04de190812d825a04de59a8137906e04de1b38b32825b2d24096c4b1025b12f4096cb2b025b15b4096c4a3025b0a04096c517025b06d4096c12d036d03de00880f7979a03de3438818803b2bd43bf4011966e0046008801d90c6007600e80f7968a03de58d80f7964e03de01d802e811b2cac046c067011b007c046c1b503fd00ee0c28798805f00f4017cb47005f1314017cda7005f35e4017cb49005f12c4017c4bd005f11cc017c4b7005f3614017c60b005f144c017c595005f1c5c017c4c3005f3bb4017cb2f005f131c017cb37005f0c84017cfd1005f3efc017c3cb005f1afc017c653005f3e84017c4e7005f1d8c017c4ef005f3d7c017cb45005f39c4017cd01005f1934017cb2b005f2f34017c651005f1904017c0df005f2cf4017cec1005f25d4017c061005f00ec017c837005f1d74017cb33005f383c017cd9b005f1444017c5c1005f381c017c6b3005f0eec017c6d3005f00bc046ce37011b1d04046c74b011b15e4046c771011b023407bc3a901ef0ecc07bcd6d01ef360407bcd9701ef0dac07bc70f01ef380c07bc66f01ef1cfc07bc34b01ef15ec07bc02b01ef1b6407bc34701ef057407bcdf301ef07b407bc7c301ef070c07bc2a101ef013c07bc26d01ef0d04053408d8b160236673808d90260236250808d812602360c28590805f1314017cda7005f35e4017cb49005f12c4017c4bd005f11cc017c4b7005f3614017c60b005f144c017c595005f2cbc017c75d005f366c017c511005f1704017ce07005f1c5c017c837005f383c017c6b3005f0eec017c6d3005f20e4017c83b005f3b04017cb3d005f131c017c4ef005f3d7c017cd01005f00a4017c56d005f2054017c58b005f128c017c4a1005f0ea4017c00d005f183c017c613005f0ecc017cdf3005f0664017cd6d005f3804017c74d005f3604017c66f005f365c017c39d005f0dac017c74b005f1c3c017c579005f37f4017403b968a00ee262803b965e00ee030803b9b4e00ee25b803b9b0a00ee305803b8a2600ee2ca803b8e2e00ee261803b9dda00ee5a4803b89de00ee7af803b966a00ee71c803b805200ee2b6803b8b1600ee251803b86fe00ee1d4803b8d3200ee006803b876600ee6f9803b9ada00ee702803b9b0200ee3a4803b9b3a00ee1fe803b8da600ee2e0803b9c0200ee35a803b8e8200ee3a5803b8af200ee3b8803b80760236599808d9c1a0236177808d8cde023617f808d8f420236176808d882a22e201dcb4900772cd401dc56d0077131401dc4c70077007c01dc6e3007709ec01dc6a500770bcc01dc22b0077023401dc0bb0077128401dc0930075018638e80f680b72d2402dcb3500b715b402dc01f00b71b8c02dc27b00b707fc02dc5af00b71a9402dc05700b7018402dc13f00b704d402dc2231695007e25e801f83a22d22009ce71002738dc009c02700272cd4009c75d002700dc009cd79002711cc009c4b700273614009cd9b00270e44009c59500273814009c74900271b4c009cec10027365c009c38f00271704009ce0100271ad4009c74100271d2c009c57900271dc4009c36b00271c3c009cdfd00271a74009c73f00270d2c009c57b002700ac009c6d900270d1c009c15d0027383c009ce0d00271e44009c607003d00463438011807a00465a38011898a00465978011897a004659b8011803a00465a28011963600465a480118962004659380118c9a00465958011979a004606f8011902e004611080118022004e1d38013819e004e03380138882004e27580138a56004e009805b840a016e02d813783be04de043813780fa04de49981e48023037c008c64d00231904008c651002300f4008cb4700232cdc008ce7100230074008cb4500232c9c008cb1b00232d24008cfd100233efc008c3cb00231afc008c65300232f34008c8170023017c008c22100231314008cb2f00231e34008c78b0023130c008c4c7002312c4008cf5f00233404008cb2b00232cf4008c9750023079c008c01500231e44008c04b002337cc008c011026f04dc09cc04d0273198c09cc6650273175c09cc229027321dc09cc2150273057c09cc0930d2500467388011898a00466d380119af2004625e801188e6004625b80119b0a004630580118a2600462ca8011965e00463ae80119b36004628880118b82004670380118e2e004671b80118e92004636980119d82004670080118d6a00463a080118e9600462bc80118ee2004626180119dda00462778011966e00463038011802204e600f8139875204e63878139876611ea025c1ed00971f1c025c04b0945007e32a801f967a007e4ba801f9d82007e3ae801f966e007e3c6801f8f16007e6bc801f9ce2007e6fe801f8d3a007e39f801f8696007e2bd801f8056007e1d5801f8db2007e3aa801f868e007e398801f843a007e0ab801f8036007e673801f99ca007e0de801f8d5a007e354801f85b2007e31a801f8332007e555801f8d76007e75a801f8fee007e765801f9dce007e3a9801f8cb2007e3a8801f9dc2007e3d0801f803e04e62fb81398e5604e606987dc802b39c400ac4c5002b369c00acd79002b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12dc017c975005f0184017c327005f031c017c5c5005f213c017c4f1005f1894017c3a1005f1f1c017c7c1005f2404017c4a3005f0ea4017cdf3005f131c017c4c5005f3bb4017c00b005f15b4017c3b3005f009c017cda7005f2064017c3d3005f2cd4017ce37005f35b4017c845005f0514017c831005f1e34017c75d005f361c017ce0f005f0ba4017cd79005f00dc017cd9b005f1b0c017cd81005f144c017c511005f1b4c017c15d005f1654017c5c1005f1d34017c347005f3814017ce01005f1b64017c6b3005f19bc017ceb1005f1d04017c73f005f3b1c017c74b005f0d2c017c579005f15ec017c3ab005f3ad4017cecb00e9004e5a38013965e1312007cb37001f003c009c01100271244009cb450027218c009cb2700270044009c495005d003e59b800f979a003e008800f8922003e5a2800f964e003e5a3800f8926003e328800f8c82003e06f800f801e004e0c380138d0a004e34180139046004e005801390f2004e0b180138126004e2518013894a004e24a80138d62004e2808013967a004e3d780138e3a004e1b88013887e004e3ee8013816e004e132801383fa004e30a8052801f2cdc007cbcd001f00f4007c011001f1244007cb45001f2c9c007cf5f001f3f44007c3cb001f1afc007cfbf001f194c007cb47001f12c4007c4ef001f39c4007cd01001f1934007cb2b001f1944007c641001f037c007c817001f35e4007c495001f11fc007c489001f11cc007c1c9001f2cf4007c2e5001f25d4007c0c7001f0e84007c3a9001f0ecc007cd6d001f3604007c08d001f003c009c04b002737cc009c4c50027130c009cda700273bb4009404b81be012e0f6804b80960266599809984da0a82007c4b1001f1224007c47f001f0b94007c1c9001f124c007c56d001f13e4007c4a5001f10c4007c403001f16fc007c31b001f0b6c007c319001f0b5c007c2df001f1064007c15f001f0794007c467001f003c0d7408d964e02367af808d89620236277808d966a023671c808d805202362b6808d898a0236261808d894602366d3808d9dda0236006808d9be6052a02fcb010efd016e5a2805b966a016e3c8805b85de016e555805385160b62022c52d008b14bc022c213100d010e59784c4802b2cd400ac615077100465a380118c9a00465958011966e004600a80118022010e421804380862cca00dcb450037383c00dcda7003735e400dc473003712dc00dcd850037182c00dc5130037165400dcd010037162c00dc3a900370ecc00dcd6d0037360400dcd9d00370ff400dc5c10037381c00dc6b300371d0400dc74b003715e400dc71700371b0c00dc6d300372ccc00dc6070037194400dc641003720a400dcb2f00372f3400dcb3d00373b0400dc9750037018400dc3570037005c00dc7710037365c00dc36b00371c3c00dce03003719bc00dc09900371d8c00dc01b008b103c022c48d008b0114029c2d900a72bfc029cb0300a709fc029c26b00a707ac3e8401b9a02006e2c5801b8752006e1d9801b9b4e006e597801b8ca2006e320801b8c9a006e3e3801b8f82006e6f9801b838e006e17f801b8332006e42d801b867e006e16c801b82ae006e15f801a808b2d14022c975008b1234022c43106ed010e2588043897a0d9a008c01100872f34021c6871031005659b8015807a00565a38015898a00565978015802200563268015965600565e6801581be00565a4801581ee00560db801586420056096801580b6005659a8015906e00565998015802a010e4b8804391ca010e1a780438442010e59e804380c2010e0218045881a01164438045901e011630880458a8e01163d980458806011618f804583fe011621b804589d6011602b826680872cf4021c911008700f4021cb4700870884021c4b1008712f4021c60700872cd4021c4c500872cbc021c64d00872cac021cbcd0087037c021c05f00870624021c17d008710f4021c4410087142c021c053008706d4021c4eb008701b4021c057008702d4021c46700872d2c021c5070087057c021c043008b0114046c141011b202c0d7405f966a017e5a3805f8c9a017e595805f979a017e06f805f8b22017e02f808d8382023603181fe80bf024c02fc4c500bf2cbc02fc4c700bf232402fc50900bf141c02fc1b500bf191405a4015966e00560db801580b6005659a8015906e005659980159fa2005601e8015968e00561e580158d7e005606f80158c9a005632080158ca200565e680158022005609680159f7e00563298015864200565a480159a0200567af8015802a017e1e9805f805e017e005808c802b2cd400ac4c5002b2cbc00ac4b1002b2cdc00acb2b002b0d3c00a405b968e016e5a4805b8ada016e251805b8d32016e09b805b807a016e5a3805b9692016e2b6805b8946016e34c805b81be016e326805b979a016e59b805b8022016e0db805b825a016e190805b81ee016e595805b80be016e4b8805b891a016e110805b86ca016e02d81d18fb62cca02fcfd100bf00f402fcb4700bf0f2c02fc6bf00bf037c02fc64d00bf190402fc65100bf2f3402fcb3700bf39c402fc01100bf06dc02fc12d00bf3efc02fc65300bf03dc02fcb4900bf017c0e8c3d503a300bc0e8c63d02c504b6190812d896204b625e812d825a2caa0dbc011036f2f340dbc687103104e60ef8204826f) (ReplayFast.packedGroup 6 0x383c000c13300030404000c6b3000312dc000c15500031d04000cd8500030ec4000c74b0003366c000c3b3000315e4000c511000335b4000c77100031704000cd8100033804000c15d000319bc000c34700031cfc000c6d900030d2c000c57b00030eac000ceb700030004037c34500df1494037c35b00df1ca4037c65f00df055c6804067928a019e46d812480b72d1402dc49111410036326800d96560036006805b967e016e06f805b830a0cc202bc18700af1bf4196405391e62cd2025c563009702dc2da403d966e00f637e803d9642237a01cc22b0d4100c62b1803185960f6a017c1ed0fa1006e05d803880271214009c18f00270454009c1f9034100465a48011897a00462588280801f0bc4007c08b0b5d0036006800f801e00460c5832c801b003c006cb47001b062c006c013001b2d14006c355001b0044006c0df001b1644006c093001b16cc006cb2f001b058c006cbcd001b1944006c641001b006c006c493001b213c006c495001b1714006c4a3001b2cf4006c7c1001b1ed4006ca91001b221c006c4c7001b0be4006c00d005f2d24017c031005f22b4197400d893200362b6800c8037003c00dcb470037062c00dc5b300372cbc00dc0110037004c00dcb4500370d5400dc01b005f00bc01ec381007b193401ecb2b007b131c01ec4bd007b00c401ec607007b06841034031801e00c65a38031831600c60098031968a00c61aa8031802200c606f80318b2200c63268031965600c65e68031966600c64298031954600c63e080318f6a00c65488031910e00c64648031908600c6272866c805f2d14017cbcd005f1264017cb33005f210c017c375005f214c017caa3005f1a64017c7b5005f2a44017c2bd116d006e5a3801b801e006e01e801b8702006e0c5801b8026006e5a2801b86aa006e008801b81be006e2c8801b8c9a006e595801b8126006e2d9801b965e006e0b1801b979a006e328801b8c82006e5a4801b8442006e24c801b898e006e25e801b803600be59a802f801a00be17c802f89c200be3e0802f84ae1052006cb33001b2cd4006c791001b2194006c04d001b1abc006c6b7001b0a4c006c81b001b221c006c4a3001b1d5c006c00d0fa1006e5a4801b8316006e2b6801b8946006e00d802f8d321a4200dcb490037058c00dc59100370c0400dc1350037100c00dc1e5003713ac00dc52b0037081400dc0570061004e01e8013968e004e00780138922004e06f80138316004e2c880138c9a004e595801382c6004e19b801380de004e25e80138702004e081801383ca004e1cc80138a16004e03184628023003c008c01100271244009cb4500272c6c009cb270027124c009c86b002721f4009c49500272cf4009cb4500272d1c009c00f002716cc009cb2f00270184009cb490027062c009c3550027037c009c5910027024c009c16300272f34009c65100271904009c4c700270be4009c7c1005d00460098011968a004658d8011964e0046007801190d6004643e80118316004601e80118022006e01e801b801e006e5a3801b9692006e258801b8316006e5a2801b86aa006e326801b9656006e06f801b8b22006e043801b8126006e2d9801b965e006e01a801b979a006e328801b8c82006e263801b897a006e17c801b8942006e0e0801b8f5e006e3e0801b8036012e59e804b874e012e033804b8afa012e09c844080371c7400dc4bd00372d2400dc4b100372d1400dc1630037006c017c7cd005f10c4017c02f0097016c025c499166500be5a4802f860200be2b6802f86fe00be201802f894600be30a802f89f600be05b843e8037070400dcac50037283c00dc1070037243400dc72f00372cd400dc20500370c0400dc05700370b8c0184013807a004e5a38013801e004e25e801381be004e0c580138b22004e32680139656004e0b18013866e004e1c0801380de004e008801383ca040a008c39900230884008c50b00232d24008c0a900232c84221400f968e003e0078011965e1312007cfd1001f0f2c007c00f00231d7c008cbcd002300f4008cb3700230044009c49100273efc009c65300272d14009c01300372d2400dcb470037124c00dce7100373e8400dc6510037190400dc495003711fc00dc48900372cf400dc9750037018400dc3750037171400dc84f003713c400dc3570037221c00dc9010037128c00dcaa10037131c00dc4c5003712c400dc0a700373bb400dc00b00370b6400dc3270037206400dc3d3003717ac00dc2ed00370c8400dc8470037212400dcb0300371e3400dcb35003738e400dc8d9003700a400dc7e10037006c017c759005f3d7c017c3830d25004e00780139692004e0088013966e004e58d801389222d12007c00f0027004c017c02f00972cbc31d402f802200be5a3802f892200be017804b892a2cf2017cb45005f124c017cbcd005f25d4017c061005f1714017c84f005f13c4017c357005f1ed4017c4a3005f2c1c1484013801e004e59b80138022004e58d801389222d12007c03d001f0f2c007c011001f3f44007c6bf001f004c007c491001f003c017cfbf005f194c017c8b5005f2f34017cb37005f0044017c491005f2d14017cb47005f12c4017c493005f39c4017cd01005f1944017c641005f1934017c495005f11fc017c489005f11cc017cb3d005f3b04017c2e5005f)) (q (ReplayFast.packedGroup 6 0x206204dc2c501372e74163406f954601ca009c063002500e65a28039805600e62e88614806f016401bc0f9025d00c659f80318c8e0a5a017c42b005f014426e402380b2008e094802380460802015c3e500570fbc30a40298eda13da000c1850001009e07d810e80032d1c000c4c500032cdc000c001004f2c9c013cb45004f2c84013c491004f009c014c1c100532f14014cb2b0053018c0ff402781be009e013802990de00a626385ba804f2d1c013cb49004f12c4013c00d004f2d14013c491004f037c013c533004f009c014c02900571a64015c1ed0057145c015c63300572cd41f34029801a00a606f80298a6600a65a38029968a00a625180298fea00a620680298ad600a62b6802987de00a616880298bfa1ada013cb45004f2ccc013c531004f0aec013c563004f1454013c3db004f181c013c031004f0c54013c307004f2cd4013c79d0599005e36382f880032d1c000c4c500030034000c02f00032f14000cb2b00031f0c000c7c100032cdc000cb47000300ac000cb1b00032d24000c017000300a4000c3cb00031afc000cfd10003037c000c03b00032cf4000c03900033efc000c65300030614000cd7900031bcc000cb2f00030034000c18500030adc000c03b00032cf4000cf5f000339c4000cb3700030fe4000c3eb000308bc000c001004f009c01bc037167d00be5a3802f898a00be59b802f968e00be015802f963600be5a4802f802e00be014802f879600be35f802f9fa200be06f802f801a00be01d802f967a00be01c802f9f7e00be329802f830a00be15b802f900a00be6bc802f9ebe00be738802f965e00be04d802f8f4e00be222802f887e00be59f802f883a00be20c802f80de00be3c8802f805e02a659b80a9906e02a63c880a9830a02a659f80a98d8e02a659e80a980c202a621f80a9875e02a606f80a9894602a626380a98d6202a620680a9905e02a614880a9852602a63c680a98dae02a650780a98bfa02a60b180a990ae02a611480a98d5202a61e380a988be02a644a88fe80df2cbc037c18500df1b1c037cb3d00df0184037c3ad00df0ebc037cd7900df037c037cb3300df01bc054c03501531424054c501015317b4054c1b3040d026e006809b9ce2026e59b809b87d6026e117809b8002026e3c8809b906e026e04d802f8d3200ba04dc1850137037c04dc93d0137128c04dc4ab01370a4c2fe400187d600066d38001965e0006258800196660006000809b9be6026e0f6809b927a026e25e809b8956026e36f809b8c0e024613782cc8053037c014c02b00530614014cb1b00532d24014c2b7005312c4014c80500531314014c56d00532cbc014c4c70053130c014c4bd0053128c014cb3f00531a64014c1ed00531b1c014c02901231f44048c81d0ef500e60c2803987ee00e642f803995be00e65718039887e00e659f8039875e019a015c00d0057037c015cb450057016c015c3f70057145c0bd4017966a005e5a380178796005e0c280179ce2005e59b801781be005e15b80178ada005e0488017968a005e7df8017900a005e58d8017898a005e35f80179fa2005e25180178962005e38480178ca6005e00b8029838200a65e28029965600a60318029805200ae222802b887e00ae20e802b883200ae1d6802b89fe00ae158802b83ca00ae09f816880530614014c0df00530fac1f34017965e005e0c280178986005e59f80178d8e005e5a280178076005e59e801780c2005e776801783da005e34c8017898e005e6d38017966a005e2b68017856e005e3e880178ef6005e17c801784fe005e00b8029807200a659980299c1a00a604c80298de200a62778029966a00a6014802b9c7200ae6bc802b801a00ae01d802b9ebe00ae666802b81be00ae0bd802b9a0200ae19c802a81332cd404cc3f901330fac04cc2ef0e5900e659a80398ada00e618a80398072007a048c1850123037c0bc408d8562081a015c58b00570ea4015c3b30057026c015cd850057182c015c51300571654015c71700571b0c015c6d300573b04015cd9b00571444015c5c10057381c015c6b300571d04015c74b005715e4015c771005737cc015c7d100573804015c66f00571cfc015c34b005715ec015c02b011b1b64046c347011b1cc4046c5bd011b37f4046c70f011b0dac046cd97011b3604046cd6d011b072c046cd65011b055c046c7df011b32d40aa408b830a022e20e844480eb181c104406f965e01be59e806f80c201be006806f830a01be59a806f9be601be6d3806f81be01be000806f99ca01be355806f837a01be117806f824a01be379806f867201be036806f965601be16c806f978a01be449806f8c3601be0f9806f8a5201be569806f941e1b6a01bcb45006f201401bcb35006f037c01bc3cd006f0bbc01bc71b006f105401bcb2b006f042c01bc0910279009e59a8027906e009e3c88027968a009e0308027900a009e006802781be009e1e6802785de009e38d8027882a009e14580278efe009e59580279476009e08580278572009e0bf8027820a009e0b280278126009e04880278d26009e0e98027933e009e32e80278a922682000c58b00033e84000c4e700031d8c000c4ef00033b04000cb3d000338dc000c02700032cd4000c75d000300dc000c51300031654000ce0500031d24000c6d300033334000cb330003) (ReplayFast.packedGroup 6 0x10c403bc44100ef059c03bc2f500ef01dc0efc09d03bf0c640efc3e703bf16440efc03503bf03140efc049061504d659f8135898e04d6598813581b604d65958135910604d609a81df8c0e077e29181df8402077e03681df80d6077e43a81df967a077e4c881df932e077e44981df87ce077e0c684de83b718542e941039662040e0dd8103965e040e06d81039106040e0e081038f1e040e17c84c6812f2cc404bc0db012f101404bcb47012f006404bcb35012f05e404bc4c1012f108404bc29f012f07f404bc699012f148404bcb33012f1ffc04bc1d5012f123404bcb49012f10c404bc56d012f0bd404bc2d302c5006600c8097966e025e0c1832c80332cc400cc0db00332d1c00cc0970033060c00cc40500330064081c1c10207070c081c1b302070714081cb2b0207220c081c10303b72ccc0edc7ff03b720dc0edc1db03bf131c0efc33703bf12c40efc4c303bf029c0efc50903bf2cfc0efc47f03bf227c0efc21903bf1a640efc24f03bf0fd40efc27703bf0b5c0efc1df044f160c113cac3044f2cf4113c90d044f228c37f41df967e077e41b81df86e6077e0ef82279692089e2208227875e089e3d582278272089e44382278e4e058a10ccb310433131c10cc1070433112c59e41db9662076e0dd81db965e076e0c181db81b6076e44181db8382076e3c781db898e0be2081cb3102072d1c081c019020706ec081cb2f0207025c081c1830207036c081c1c302072cac081c88302070714081c1b302070704081c4c702070be4081c86502071264081c22702072d24081c4b10207130c081c0a70207181c081cb3f02070d04081c47f02070804081c06b020721d4081c62102072cf4081c0fb0207221c11b40199662006606d8019812e00660c18019880a00665a3801982060066599801882072cc4081cb470207036c081c0d70205025e598809781b6025e5a38097812e076e20281db92da076e0c381db967a076e07c81db80d6076e59981db81ae076e24a81db8dca029a04bcb31012f036c04bcb47012f08cc04bcb33012f1ffc04bc0f9012f20dc04bc37d012f061c04bc019012f070404bc1c3012f06ec04bc1b3012f071404bcb2f012f220c04bc78f012f131c04bc0a7012f12c404bc4c3012f142404bc47f012f025c0edc50b03b711040edc36f03b7118c0edc46103b726d443a40979656025e59f8097913e025e1d7809793921eaa00cc83700331ffc00ccb310033036c00cc4c10033108400cc77700330a5400cc6990033148400cc84f0033123400cc2570033075400cc207003307fc00cc22d003310c400ccb490033006404bc06b012f01a404bc465012f2cf404bc1db012f285404bc4d7012f0a4404bc50b012f220404bc5bf012f025c10cc0770433027410c4233966208ce06d8233968e08ce06b8233846608d60e08235838608d60dd8235965608d65978235898e08d60538235896208d6261823583d208d659f8235822a08d630d823580d608d643a82358a1208d659e823597e208d644f8234846f2cbc11bc77b046f041c2834235942a1c2a081c103014d08ce5988233968e08ce06d8233884208ce290823381ae08ce258823385ca08ce303823388fe081a048cb33012303cc048416d8dfa05b64048818821f05b4087c8a70a0d013e597804f967a013e087804f88d6013a087cb3d021f2834087422f8dfa238a116cb31045b06cc116c29f04570214103422983060cda022c045166905460a88462844f060c45642258306088a0b3cb4902cf135c0b3c25902cd016602c8124827b2cdc09ec187027b04f44a1422386020cda082cb2d020b04140b1410182022cda110c699116d08763a284ca828b0514598417b82f62cb210bcbe3085d08562d08b30841b2c9c46e417982f22cc20fec6491661057e188815e83f324bc59b40f981f22cda0fbc649166107ce32b8b3083d712e40fb41e78f7e11da0f1c9191661077e3f88b4483af25b449b41d18382075a0e5c699090d026e04d8b32839323ac5a441c7864224e20d5c65b035506fe255857e837b1bd459841b787f204920dac187036b060c37341af966206be30f836083432d240d0caa3034323dc2304137826e2cc20ccc2770333187c01f418f9666063e303818f8dd60b920bfcb4902ff2bd40bf41898ae6181a0bfcb4902ff2134334417d8d8e2cfa0a3c7fb0c5502ee59780bb966a02ee28380bb8ef602ee40d80bb8126051a055c0ab017701ac05dc0bb02fb03341f14179836605e6139829e815b024c2ef40ab815602b6056817981ba13720b2cb3302cb1a940b2c2f302cb056c37d415f83c6057e113826882bb07040aec88305f1055e38d86c482ab12cc5a2414b8506052e14c851a828b036c0a2c1c3028b018c0a2c209028b0aa43774141965e05063be814197821e0209ecbe1101904e64c88139932e0b62027c409009d043e0878b3c826f06ec21041358d922cc207dc1d301f71b5c07dc0fb026b2a841c1413381de058a096c45b165d04a65a28129941e122a087c91d021f15dc087c26102171f5c085cbbd0f6d041e50a8600820707a4065406f968a01be3ff806e82032cc4080c29b0203187c40c40fb969203ee36b84d481f31ffc47340f7830e03de0c18818818f0804063c1ff018f06fc30340bb885602ee07984dc816b12ac09240a9966e02a642180a98ff2))) (q (q (ReplayFast.packedGroup 6 0x2ccc09ac0db026b2cc409ac521026b12c4065401d966200765a3801d8242007606d801d801e00760c2801d9106007659a801d84de007613b801d8a320076291801d8a42007634c801d8ad60076496801d8c3a007626b801d875e00761cf801d8392007659f801d8c3e00760aa801d898e007647a801d846e007650a801d803a1022090cb2f02432d1c262402585820092001c3eb0005046e30e816681f706340dc40cb81ae032e30380cb81960b92061c73d01871d5c061c5070187034c20d403d88fa2d12007c00f007b00f4061cb4901872c84061cb370187060c196405794c2015e39a80578b02298a01ecb31007b2d1c01ec057007b03ec01ecb45007b12c401ec491007b030c01ec563007b030401ec215007b14b401ec03d02371c6411540fb801e03ee59380fb966e03ee0c1832c818315ac25140579662015e5a38057801e015e28c8057968a015e5938788809b1364060400f9662003e5a3800f801e01365a2804d8a32016a01ec52d014d00665248019947a0bb2007c789001f00f4007c183001f2404007c03d001f0134007cb35001f22b4007cb31001f2d1c007c00f003300f400cc0e900332cac00cc05700332cfc00cc61b0033006407dc0fb0237200408dc9710237013408dc11b02432d24090caa3024322fc090c8430243036c090c42102430a6c090c1c102430714090c27702430664090c619024319f4090c4b10243170c090c6210401046e1128b34822705742714057801e015e09b8b2e807b013401ecb35007b006401ec0fb007b2d1c01ec03d00af2d2402bc56d00af128c007c04d001f2cd4007c019001f03ec007c801001f2cc4007cb47001f1a64007c519001f1484007c611001f1c44007cb49001f15b4007c057001f0c04007c337001f0bd4007c00f0227054c0bc40579662015e5a380578032015e07d80579002015e02680578d32015e28c80578c22015e3888057966a015e5a4805780ae044e2b681138a46044e59b81139032044e5a481139662044e190811391c2044e26d861c80af061c02bc6fd0aa5013600c804d81f60136400804d91d201360c1804d8032013607d804d90020136089804d91d20136598804d968e013602b804d898e01362e7804d866e013608d804d81d20136595804d9202013659f804d8c36013606d804d8842013614d804d838201360d9804d838a013613b804d85ae0136153804d89620136284804d814e013644f804d88fe0136080804d8f5601364c8804d932e0136251804d809a04860b18121881a1c9a080cb3f02030ebc080cbf10203142c080c87508c5015e00c805781f6015e40080578226015e02b810182021e2208dc019023703ec08dc801023723a408dc183023703ec08dcb3102372d1c08dc5190237006408dc69902371c4408dc8010237184408dc9710237213c08dc1130237015c08dc32d0237040408dc121023706cc08dc22d0237046c0ff412196920486290812189ae04862c681218a16048621a85be82272cbc089cb47098904063c787d281f703ec080cb370203060c19640fb966603ee00c80fb968e03ee59880fb901203ee09080fb81f6040659a81018aea04062b981018202044e0d98113838a044e0898135864204d617d816c82272ccc089c60702272cc4089c26b0227063c089c37702271984089c61102271a644904101837a2cca07dcb3301f7006407dc6fd01f7202407dcb3101f704d407dc1bb01f72cbc07dc10101f719c407dcb4901f70c8407dc1c701f7131c07dcb4701f7048407dc2e101f7070c07dcb2b01f7071407dc1b301f7070407dc40d01f7036c07dc88301f7240407dc50901f72cfc07dc15901f7227c07dc19f01f7040c07dc5dd01f703ec43a41018032040637e8101901204065988101826a04065a38101824204062c68101838a04060d981019666040606d8101845204060b681018202044e42081139692044e38c81138c0e044e08181138a7a044e089854a826b108409ac019026b202409acb31026b2ccc09ac971026b2d1c09ac521026b213c09ac381026b181c1034121966204865998121826a048659a812184d604860b281218dee04820b2cb3102cb2d1c0b2c52302432ccc090cb31024304d4090cb35024309ac090c12102cb00640b2c09702cb0c840b2c2fb02d904d62518135966204d60908135837604d600c8135901204d60e28135968e04d628c81358d3204d6308813592e204d612b8135851a04d60e18135965604d60d98135838204d65998135826a05960e38165910605962638165846e059659e816580d605961c08102826b08a409ac2f5026b20f40b64121966604860908135837a2cd2090c42102432ccc090c01902432024090cb3102432d1c090c51902431a64090c611024325c4090c84f02431484090c6fd02431bbc090c1ff0243081c090c121026b181c09ac2a3026b252409ac83d004d045617c81159286220a00cc1850031040e3038114812f2cc404bc1c502c9006600c832c80ef1a6403bc51903a90066598801981b600662028019968e006600c8077966a01de0bc8077812e01de0e08077838601de0dd8077838a01de5978077820601de2588077814e01de261807788fe01de09a8077966601de3ff807780ee073e25181ce80ef12c403bc69900ef146403bc52300ef163403bc1d500ef123403bcb4900ef) (ReplayFast.packedGroup 6 0x123403bc43100ef02bc03bc09700ef01dc061cb490187131c061c58d0187135c061c77b018724fc061c0cf0187104c061c40b01872cf4061ca15018708dc452409780be025e4048097968e025e09080978986025e59f80978d32025e59880978a32025e12b80978e0a025e00e80978186025e59e8097812e1632061c00f0f31025e59880978376025e5a38097851a025e0e180979656025e44180978382025e0078097898e025e3bd80979666025e4048097850a025e29180978d32025e2fd8097942a025e4498097846e025e39780978bc6025e59a8097812e030e32580c3834e030e45680c38642030e1b880c385da030e058881881671a64059cb490167135c059c0cf01671634059cb3d0167131c059c01f016708dc059c315166902be34c80af966202be5a380af8a3202be02f80af901202be12b80af824202be00e80af851a02be44180af850a02be0dd80af838202be05780b380ee02ce5a480b385f202ce3c180b3848a02ce28380b38e5e02ce59a80b391e202ce2b680b386fa02ce19086a4815f1a64057cb31015f2d1c057c519015f017c057c809015f1234057c431015f095c057c121015f0074057c28d015f220c057c285015f0714057c1bb015f0704057cb33015f0be4057c783015f0914057c507015f2cd4057c44d015f1324057c18906ed017e598805f968e017e090805f803a017e146805f9106017e142805f8a32017e291805f8d32017e0d9805f838a017e0dd805f8382017e007805f8896017e59e805f80be02be38280af84ae02be50a80af815e02ce03b80b3969202ce26380b38b1a02ce28480b3856e02ce3bd80b383b62cd2057cb47015f2cc4057c44b015f2cf4057c285015f0a34057c523015f1a64057c1c3015f2cac057c1c5015f06ec057c1c1015f2ccc057c0af0b19017e34c805f9662017e5a3805f8a32017e007805f8896017e59e805f803a017e142805f851a017e291805f8386017e595805f838a017e0dd805f8382017e090805f8ffe017e599805f80be02ce0aa80b38b1a02be44180af898e02be08380af8ef602be11b80af8ba602be59a80af828602be09d81be80bf2ccc02fc28500bf148c02fc1b300bf071402fcb4900bf12c402fc60700bf040c02fc2cd00bf024402fc1111261007600e8420809b2144241401d9662007606d801d830a0076196801d801e007600e804d8f322cf200ecb47003b2cc400ec521003b0074026cb49009b01dc026cb33009b12c4065401d968e0076598801d8a460076290801d853e0076026801d96360076258801d803a017e13a805f82f2017e30e805f85ca017e0b3805f88fe053a00ec29f003b007402fc05d02c5007659a801d968e0076598801d8a42007609a801d809a0076258801d81960076599801d906e007614f801d84ee007600e805f8926017e562805f921a081a00ec00f003b2d1c00ecb31003b048400ec135003b007402fc52300bf187402fc4b500bf2cfc02fc44300bf0e6402fc3af00bf0e9402fcb3500bf148402fc04d00bf2c6c02fc4b100bf032c02fcb3300bf20dc02fc51900bf1a6402fc2ef00bf0a7c02fc27700bf1f3402fc05500bf10c402fcb2b00bf0f0c02fc40d00bf0a4402fc00b00bf1fac02fc23b00bf291c02fc89100bf164402fc0c300bf1eb402fc81700bf01b402fc33700bf0c3402fc1e504110136598804d968e013614f804d826a013628c804d8a460136290804d8d320136246804d88620136026805f84ea017e0fb805f82f2017e30e805f9666017e03b8166809b1a64026cb31009b2d1c026c519009b04d4026c48d009b10c4026c705009b2854026c257009b213c026c29f009b09dc026c121009b148c026c521009b2cd4026c05f009b02cc026cb33009b02bc026c837009b104c026c291009b01342df40b3966202ce13b80b38a4602ce29080b381ae02ce13780b389ae02ce30e80b280bf2c1c02f40b384b602ce14881c8803b2cc400ecb47003b148c00ec521003b003c00ec29f003b0074059cb1b01672d24059c4b1016702cc08dc275023705e408dc92d0237187408dc2e50237140408dc14f02cd02ce59880b3968e02ce28c80b3826a02ce22580b3967a02ce34c80b38a4202ce09b80b3803a02ce58d80b3823602ce59980b3896202ce14f80b384ee02ce59a80b3906e02ce0598145886205163e68145921a0516249820681672d1c059c00f01672d24059c4b101670514059c0b302a715ac0a9c40b02a70f0c4964145966205165a381458a4205162918145801e05165a48145856e051614f814585a2051613c81458c86051626b81458b1a05162168440823712c4065401d8d320076598801d968e007628c801d826a0076007801d8896007659e801d853e007613b801d8a460076290801d82420076382801d891a007612b801d942a0076218801d803a046e599811b80ee046e5a4811b856e046e057811b84ea046e0bc811a815f2cd4057c507015f20dc057c81b02090076598801d8896007659e801d826a00765a3801d8e0a007650a801d8a32007634c801d84ae007614f801d84ee0076291801d824200760de801d81ae0076137801d828a0076383801d966a00760df801d96560076283801d815e007600e81539692054e30f81539036041200ec63b003904de5928592826b17c409acb31026b2d1c09ac7ff026b)) (q (ReplayFast.packedGroup 6 0xc840b54199831622b20c8c32103230c0440b418f968e1312003c007040d06263ca81898c8e1b02003c5c3000f001c23741798dc6081a0bbc1b1105505c6352817180a605c614387d082db2cac0b6c64702db1f540b6c19d0bcd0546285815182460542059c3f90167256c059c3c101672514059411b898a00b200ecb35003b14dc00ec01d0237084c08d4025804a1dea0b3c56d105d059604a812a82bb038c0aec15502bb1ea40aec7b916550566477812682ab07040aac71b02ab1be43d44153832214320a7cb2b029f1c6c0a7c61b0dd1026e088809a82871c940a1c143040d05162c18145851e11720a1cb2f0287133c2cc413f89da15fa09bc00f026f037c09bc00d026f2f1409bc9451655020e0418137827e05a209ac093026b093417c41218ff214ea08dcb9d05e1044e1248206821716ac085c0d90b2103ee3538b32816302c421f40e982162cf2073c27f1669035e18c805281931e4423840bb8f221f3a05acaab016b1e5416c40b380622caa04bcb3f012f186c22a400f801e025e5a280978922025e04b80b3801e228204bc00f012f2d1404bcb31012f14645a340778bfe1f6202fcb4500bf0f7c02fc5b500bf0324222401d966a007629b801d8a72007610985b6801f0614007c077001f017c007c00f003b007404bc3f9012f2cc404bc43f012f1e7c04bc355012f1a2c04bc3af012f0e9c04bcb3f012f2cf404bc623012f036c04bc0e9012f108404bcb2b012f049404bc1c1012f224c04bc06d012f131c07d4077968e01de59784c480bf2d1c02fc58d00bf123c02fc4a300bf061402fc05f00ef2d2403bcb1b00ef2cc403bcb4700ef146403bc52300ef1a6403bc01d00ef003c03bc18100ef0fe403bc43f00ef0d5403bc3a700ef2cf403bc0db00ef01bc03bcb3300ef15fc099405f830a017e00e805f801e017e5a3805f8302017e598805f8a46017e31b805f87f2017e1aa817a80af2c6c037405592022cfa023cb49008f2cd4023c01f008f0c5400a402d898e00b6261802d90662cfa00ec5f1003b2cc400ec01d005b070c016cb2b005b06cc016c1c5005b06ec016c1c1005b0484016cb47005b011c016cb1b005b2c94016cb49005b135c016c901005b2cfc016c61b005b01dc016c0cf005b030c016cb3d005b036c016c1850059011e0c280479662011e06d804780ae011e40480479662011e5a38047803a011e02a80479692011e02f80478386011e0d980478376011e14d804784ee011e30f804791f2011e25180479202011e4a480478962011e0538047881a011e16a804788fe011e2ae80478402011e2c88047808e025e0b18097806a025e0788097813e025e1c38097884a028202bc12100af025c02bc78f00af1e2c02bcb3100af2d1c02bc01d00af015402bcb4900af017c02bc1b300af071402bc1bb00af070402bc44b00af036c02bc41f00af06bc02bc29b00af09dc02bc4a300af240402bc4c700af12c402bc0a700af103402bcb3f00af1dec02bc34100af02cc02bcb3300af1ffc02bcaa300af146c02bc35d00af00fc02bc55d00af120c02bc7e700af0ad402bc1ad00af05cc02bc1a300ad02ce59880b3803a02ce0e180b3965602ce59e80b3912602ce02f80b381b602ce14d80b384ee02ce09080b3883e02ce0d980b3838a02ce0e080b3892e02ce08180b384e202ce59a80b38efe02ce03680b382ee02ce50a80b38bc602ce49a80b391ea02ce0d480b382e202ce0b180b38d5215ba057c8870905025e02f80979662025e00e80978376025e04b8b3080ab2cc402ac01d00ab06cc02ac1c500ab048402acb4700ab02bc02ac78f00ab135c02ac0cf00ab2cf402ac0c300ab036c016c05f005b2cc4016c01d005b070c016cb2b005b0484016cb47005b0a6c016c277005b02cc016cb33005b00b402ac055016b128c05aca0f016b285405ac40d016b211444e402d816600b6599802d966200b602f802d968e00b614d802d84ee00b600e802d801e00b61cf802d967e00b61d7802d836600b60dd802d838200b615b802d894600b649e802d898e00b6053802d908a00b62b6802d868200b605d802d942a00b647a802d805a02d2059cb3101672d1c059c01d0167070c059cb2b0167220c059c05f01670a6c059c1b301670704059c497016709bc059cb35016702cc06bc05501af285428440c389621102059c05f01672cc4059c01d016706cc059c1c10167003c059cb47016724ac059c3af01670e7c059cb3f016724f4059c5090167039c059ca1511e902be02f80af966202be00e80af8376025e06d80978226131a02fc5f100bf061402f401f9692007e2b6801f862a007a02fcb3100bf007402fc28d00bf2d1c02fc69900bf070c02fcb2b00bf06cc02fc1c500bf06ec02fc1c100bf048402fc88300bf017c04bcbe7012f2c6c04bcb25012f2d2404bc4d7012f12c404bc719012f0d0404bc47f012f01dc04bc863012f02cc04bc0cf012f130c04bc50b012f2cf404bcb3f012f0ebc04bc4c7012f224c04bc6cd012f1dec04bc107012f1eac04bc2c1012f0bb404bc211012f068c04bc5d9012f069404bc1d308b101de17c84c680bf2cc402fcb4700bf048402fc01d00bf0a3402fc1c300bf2cac02fc88300bf146402fc52300bf1a6402fc1b300bf071402fc1bb00bf070402fc00f00bf017c03bc80900ef1c1403bc25700ef) (q (ReplayFast.packedGroup 6 0x25e1fb809787d6025e1f0809780ba025e476809786ae025e0828097966a025e50a84d280132014004c71b00130554004cb2b0013015c004c07300132ccc004ca9f0013004c004c0090829020e5a38083965e131202ec18500bb0fac02ec3e10379008e27681628017003c005c01500172014005c1850017002c011c02300bb213c02ec3f900bb10fc28040238016008e0c2802380ba008e280843e80172d1c005c00f00170054005c80500170614005c1590017002c011c699004707b4011c8970047033c011c445004710fc011c09d00471074011c09700472cd4011c56d0047131c011c08300471e9c011c3ad00472cfc011c8bd00471b1c011c1a900471f44011c77b00470034011c02301af00d406bc11d01af035c5a54083968e020e25c80828037006c30a4097812e03be5a380ef801e03be00a80ef82b203be00580ef8d3203be0f680ef879a03be01481f8812f061404bcb47012f033c04bc51d012f003c04bc00b012f07b404bc699012f056404bc2b7012f005404bc805012f2ccc04bc131012f025c077cb3501df045c077c17701df2ccc077c31501df003c077c80501df2d1c077c07301df10c4077c4b101df181c077c8bd0679025e0c28097801e025e00a8097900a025e5a38097856e025e0ac80978016025e06780978a3a025e59980978262025e34c8097912e025e07780978e12025e0998097812e05de3b98b3c812f131c04bc43f012f0ebc04bc699012f025c0bbc97502ef256c0bbc94502ef2cac0bbc71b02ef220c0bbc1a902ef130c01840978b8a025e12b8097942a025e04b81778f4e05f2098c00f02631a64098c89702632d1c098c1ed0263145c098c13f02631b7c098c3d902631be40984133849604ce25c869e81df2d1c077c00b0b19033e00780cf802a033e40280cf82b2033e00580cf8d32033e1fc80cf87ee033e1f580cf87e6033e2e280cf84ae033e59e80cf942a033e00780cf900a033e34c80cf912e033e5a380cf830a033e15b80cf898e033e26280cf8986033e59f80cf8d8e033e04b80cf966a0f9a04bc5070b09002e007800b82b2002e5a3800b830a002e15b800b802a002e402800b8946002e060800b8ada002e263800b89da002e59a800b80ba002e222800b887e002e2d2800b8b3e002e1d7800b9202002e59f800b8d8e002e04b800b81f2002e0fc800b8016033e0b380cf8052033e06780ef824a03be05880ef8e7a03be0d680ef967a03be06980ef816623d204bcb47012f240404bc567012f0ebc04bc4a3012f15b404bcb35012f15a404bc0c1012f061404bc00f012f2ccc04bc18f012f131c04bcb3f012f1b1c04bc0ef012f033c04b40ef81de0be202ecb4700bb128c02ec18500bb0adc02ec0c100bb13b402ec56900bb0fac02ec4ab00bb04cc02ecb3300bb1b7c02ec4bd00bb181c02ec2cd00bb01740b14083968e020e2678083966a020e041817782ee07160ff81c580d202320bbc2470b210566597863a82672d1c099c18502670adc099c00f02671034099c56d02671adc0824129968e12c204bc4c7012f2cbc04bc8bd012f2cf404bcb3f012f201404bc013012f048c04bcb2b012f01b404bc09702531b34094c61b0253224c094c5e302530734094c211025314a4094c58502530634094c1a70253034c33f40ef838203be38d80ef965603be03180ef826203be10180ef8dbe03be30380ef86a61ef205fc06d017f1a34092405f966a017e094894a802b005402fc4911689005605f8015830a00565a38015968a00561fb8015801e005600a805f9006017e3fc805f9666017e2ea805f928e017e5a4805f9656017e58f805f8002017e262805f8986017e01d805f82b2017e597805f967e017e59e805f80da017e0aa805f8d8e155a00ac0bf002b05dc00acb47002b2d1400ac185002b0fdc00ac445002b003c00ac8a1002b145c00ac515002b163400ac55f002b017c00ac01501df2f64077c00101df1314010c4f7035100560108015902e00565a480158642005643480158c3a00562968015802a03be2cb8608817f2d1405fc491017f003c05fc1c5017f2cbc05fcb47017f2d1405fc185017f0fdc05fc445017f02fc077c80301df1fe4077c7f501df017c077cb3301df145c077c94701df04fc077cb2b01df03bc099c71b026702b4099c3810267130c099c12302672cfc099c6210267037c09940bf801e02fe0e280bf965e02fe0bb80bf968e02fe5a280bf830a02fe40c80bf864202fe45080bf8abe02fe0aa80bf80be02fe28b80bf8b1a02fe43480bf817e0f6a0e2c4c5168d070e049859082ef131c0bbc18502ef2d1c0bbcb4502ef003c0bbc4c502ef130c0bbcb2f02ef2cfc0bbc177038721b40e1c155002d05de0078177968e05de2628177965e05de0c28177968a05de1fb8177887e05de280817782aa05de45081778d3205de28b81778b0e05de44b8177801a05ea09bc699026f2d1c09bc00f026f067409bc1370799011629b8176803b0c8400ec869003b0074022c045113506f627683e68373049c0dcc899024906c634c81b183da1f3a091c1ff02470804091c1230c0d06be25e81af8c0e15c200ecb35003b14e400ec6150039002e5a3800b8016128a0d6c121035b1e440d6c1950fa906a634c81a983da1f22010c02107a5068e5a384bc833f1034203419d8d3206760f680ba82d7) (ReplayFast.packedGroup 6 0x2d1404bc869012f0fdc2da408b8ff20672043c803010f1bf440c4083968a020e1f2884a804700ac011c3e5004501f6597807d898601f659f807d896201f6263807d8f1a01f6009807d965601f638d807d8c3601f63bd807d8a5201f603e8083967a020e030807080fb01ac03ec495024501c659e807192da01c645180718e7a01c659e8071821e01c606980e880df0334037c0dd0a89009e5a280278922228200dcb330037009c00dc2f50037181c00dc0b900370ddc00dc1090037044400dc07f0e0d00564108015906e00565ea881680172c842684003968e000e0078003830a000e00a8003900a000e001800b964a002e58d800b9692002e01d800b8962002e15b800b967a002e000800b898a002e261800b897a002e597800b967e002e363800b80c2002e005801b80de006e599801b803601c60d480718c4201c60608071894601c627680718ada01c659a8071824201c628480718366052200dc00f0037201400dcb4900372d1c00dc18500370adc00dc03b00372cf400dc4c500372cbc00dc4c300372cfc00dc06f00372ccc00dc4b1003712f400dc1c100371c6c00dc75700372cac00dc1670037036400dc0630037128c00dc19d00372cd400dc01b00e301c403ec3eb07cd01c60318071830a01c621f8071811601c61cc807183ca13fa037cb4700df0614037c6c700df12c4037c00f00df004c037cb2b00df053c037c71b00df06a4037c62100df0304037c4ed0ced002e007800b802a002e001800b9636002e5a4800b964a002e000800b898e002e5a3800b898a002e261800b967e002e0c2800b965e002e363800b8076002e59e800b80c2002e25e800b856e002e258800b900a002e17c800b8efa002e0e0800b8e36002e595800b81b2002e031800b80ea002e599800b801601be104806f921e01be033806f966a01be2b6806f894601be0d8806f803601be3cb806f80fa01be043806f80de01c621f8071811601c61cc82b080df0fdc04c40679666019e2838067955203ea00dc01b02d1002e5a3800b802a002e001800b801e002e58d800b9692002e25e800b8962002e261800b967e002e0c2800b898a002e597800b8d8e002e263800b85f2002e0e0800b8e36002e595800b80c6002e03a800b9666002e06c800b900a002e34c800b9576002e3d8800b910e002e251800b8ada002e422800b8d6e002e486800b89fe002e2fe892c8007003c001c01500072014001cb4700070614001c00b00072d24001c083000700ec001cb3d0007131c001c4c50007130c001cb3f00071b1c001c06100070274001c77b0007000c033cb3300cf2a8c033c84300cf02a4033c05d00cf225c033c06f00cf0fdc033c0bf00cf02c4033c06700e315c4038c12500e3114431c4067830a019e59f806787ee019e1e08067801e019e03180678c42019e5958067801a019e44980678166019e03380718bc601c60d380d280bb2d2402ecb3300bb210c02ecaa300bb201402eca9300bb221c02ec51b00bb120c02ec26300bb115c02ec21f00bb083c3494003968e000e2628003801e000e0418003830a000e2618003967e000e3638003898e000e00a80038016000e5a480038076000e59e8003900a000e25e80038962000e04b8003813a000e3bd80038006017644b805d81420176091805d80e201762f5805c8143003c050c80501432354050c50103ad01c60078071900a01c644b8071968e01c601d8071967a01c62618071967e01c62588071898e01c62628071830a01c63638071802601c65958071912601c65a48071813a01c63bd807180c201c603680718c4201c60b68071801a01c603880a18166028625180a183da02863e880a1843a017659a805d8e060172001c00f00070054001c8050007002c001cb490007020c001c4c700072d1c001c4c5000712f4001c4b100070614001c4c300072cfc001c6c70007025c001c013000700ec001cb3d00070274001c77b00070184001c69900072a4c001c8870007128c001c00301432064050c5eb01431b3c050cb3501430174050c1230143040c050c501014317bc050c64f087d01760c2805d801e0176034805d8c42017606f805d801a017601a805d80ba028621f80a1825602861cc80a189f602860af80bc80072d1c001c03b00072cf4001c4c300072cfc001cb2b0007224c001c4b1000712f4001c4c500072d24001c18500072184001c0a10007048c001c10300071404001c327000710fc001c4430007000c12f40a1967e02865a480a1830a028603680a180d2028631080a1831a02862f180a181be02860d380a182c602862c880a1806a028612f80a181e2028604f80a18d2a028605280a1888a028619480a180ba0e1a04ecb47013b12c404ec4bd013b003c04ec805013b070404ec71b013b002404ecb2b013b1ec404ec063013b01d404ecb33013b2a8c04ec843013b243404ec205013b13fc04ec1d7117d025e253809785f2025e59980978382025e38d80978df201d2038c00f00e30034038c80500e3225c038cb4700e31034038c03b00e32cf4038cb4900e30614038c86100e3058c038c59100e300d4038c0f100e319dc038c06900e3018c038cb2b00e3196c038c09700e310fc038c44500e31e9c038c12b00e30e64038c69500e301c404ec09f013b03fc04ec423013b0d640504097912e025e0c2809787f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2f601e804681732cdc05cc00101732c9c00140b3900a02a2058c43b169100fe3f3803f82e600fa023c047168902a60548b2c815b025c5a440a98002011602280a9801e2cb2050c19301431b74050c443014303942554045900a01165a280458922011640180458ff20116402804590e201160508045968e01165a28045966601162da8045965a01160c180458de601165958045898e011602280a9965e02a638d80a985f202a630d80a989762cfa050c80501430fdc5a2409b825201d204bcb33012f026c04bc09701430284054cb2701532cb4054c01f0153062c24c40a587ee159a050c8bb1665026e04d80a189222d1204dcb330137026c050cb3701430c2419a409b9666026e593809b965a026e001809b8306126204ccb470985025e35e8b4480970f84025c93d009712ac025c0d1009502060b3808181021faa041cb4701070d34262408184ee0a72029c18700a7064c40b404f8812013e20a804f88222caa013c447004f2e2c22140218042009a025c26f0541011e24888a0807b14645a3403984da22a2015c1650889009e11885c880431d1c40f401f80062cda00ec1c1003b2d1400ec84f03fd0046007801180020046402881880030004008c491168900060018001968e00060078001807a0006008800196520006590800197aa0006000801d898a007625e801d89620076597801d803a007e013801f803e008659980218ff200860108816803f003c00fcb47003f2d1400fc517003f2d2400fc56d003f020c00fc047003f007c015c315005714c4015c1dd005709ec015c08b06ed009e01e80278022009e00180279642009e5a380279692009e2b684a2803b2d1c00ecb49003b15b400ecb45003b003c00ec321003b217400ec281003b0074013c1a9004f06c4013c811004f0dec043401d8e262d22008c03d00232d14008cb470023003c008c02700232ccc008c7f900232284008c699002307b4008c58d0023145c008c01d002300e4008cb2f002313dc008c897002318cc008c3db002306a4008c00d00230044015c0f70055004619080119086004602980118022012e0408178807313145a3401d968a0076013801d96660076450801d8d320076007801d968e00760f6801d8b1a007628b801d822e00763fc801d807a0076001801d86fa007609e801d87a6007637e801d803a00e65978039912e00ae29983e6803b0c8400ec00f003b1fe400ecb45003b0074015c471005716d4015c02b0b61009e01e8027968a009e5a38027801e009e04180278072009e013804b822e012e28b804b8096013e0278097965e025e04b809989ee02661c08099898602660918099815a026659f80998c42026606f8099830a0f9a04bc4c7012f003c04bc80d012f061c04bc5df012f058c04bc1570269013e5a2804f8972013e303804f8402013e02780979032025e3fc8097808a025e04d85b4809f2d14027c187009f058c027c119009f01142da404b968a012e5a3804b804e012e08b804b8b1a012e01e804b8106012e01c804b801e012e190804b812e012e2d7804b85e2012e13f804b8096013e027809990b2026627b83da809f2cbc027c15b009f181c027c4c7009f021c027c1350bbd012e099804b8482012e11e814280472d1c011c4a3004715d4011403d968a00f6001803d968e00f6007803d966a00f6027803d965200f6590803d800200f65a4803d898a00f6261803d897a00f6258803d965e00f659f803d809600f6599803d811600f60aa803d824200f60ae803d836600f2025cb470097000c025c04f00972ca4025c4c500972cbc025c4b1009712f4025cb2100972d24025c00f00970004025cb3500972d14025c5310097180c025c20d0097158c025c04b01331a6404cc08b0133181c04cc087013306a404cc7cb0133217404cc79d01330264050c10d058d013e59a804f968a013e5a3804f801e013e02780a1966602863fc80a1906e028607b80a19142028641b80a18ff202861be80a18f22028634c80a183da02861ed80a1819213da027cb45009f2cd4027cb47009f025c027c8a1009f045c027c517009f013c050c1850133003c04ccb4501332d1c04cc4c501332cbc04cc4b10133181c04cc0870133130c04ccb3f0133020c04cc4c70133000c04cc6c701330be404cc77b013315c404cc7430133004c04cc101013301b404cc06b013321d404cc62101332cac04ccb3d0133074c04cc9910133037c04cc1050133191c04cc59b0133224c04cc2d901331eec04cc1f501331aec04cc20b01331bb419140878e36021e37c84be809f2d1c027cb35009f2d14027c097009f013c043c187010f2034043c78f010f2cbc043c4b9010f031c043c045010f047c2da404f968e013e5a2804f809e021e3c78087965e021e022855e809f2284027cb35009f2d14027cb47009f145c027c117009f003c027c1ed009f1a64027c083009f025c027c003009f021c027c4c7009f0264027c54f009f0114027c13f009f1bcc027cb2f009f0014027cb2b009f22f4027c1eb009f0504027c5e5009f048c027c745009f01ac027c04f0143166c59e4099800602660078099968e026626380998b6a026618b809987f2026604c80a1965e028645e80a1821602863c080a1965602863a2804e813312e404cc0c7013320ac04cc1190133091c2c84045899e011625c8044812f) (ReplayFast.packedGroup 6 0x8c2514029801e00a643d802990f200a64368029800200a646a8029967e00a624a8029967a00a6030802990c200a63d8822080332cb400cc0f100332ccc00ccb470033002400cc00f00330064014c029007f1d5c01fc167094500a600c802981c600a643d8029965a00a6000802981e200a65998029955200a65a38029801200a6007802990da00a625180238952008e0b38023966a008e23480239522141a00cc0f100332ccc00cc18700331bf400cc6990033038c00ccb2d0033036400cc0630033003c00cc6f30033031400cc029003302dc00cc3cd0bc1002643d80099692002659680098002002600c80098012008e55180239666008e1c08012801303bc004cb2d0013003c004c87b00130004004c0c900130064004c18700130364004c33100132cfc004c061001301dc004c0e30013018c004c6ed00132d24004c86d001321e4004c86100131e2c004c78d001303c4004c02300130704004c76900131dac004c1550013002401fc7b1007f081401fc03f015f03a4057c775015f17fc057c9b50d25008e599802390da008e430802381ca008e43d8023965a008e0c380238002008e37e802390da008e43c802390c2008e5968023968e008e00780239692008e01180af952602be06a80ae80472cb4011c0ab0047003c011c07300470f34011c6f30047008c59a40ab8d3202ae03980ab8ab61bca00cc0ef00332cb400ccb470033032400cc87b0033000400cc96d0033003c00cc6fd00332d2400cc86d003321e400cc8610033061c00ccb2b00331c6c00cc01901571a64055c1ed015706a4055c89701571f44055c6f10157196c055c88301570354055c0b10157031c055ca15015702ac07fc48301ff1fcc07fc2ad01ff131c07fc4c501ff0bb407fc1a50ef502ae43680ab81de02ae59680ab803202ae34c80ab912e02ae43d80ab830e02ae5a380ab819202ae00080ab92da02ae00780ab965602ae38d80ab835202ae32d80ab969202ae0f680ab8de202ae0b180ab914602ae44180ab8dda02ae37e80ab954202ae55180ab85b202ae59980ab800a02ae05580ff81fe040e05b81038e3e040e036810381ae130a07fc87b01ff03bc07fcb2d01ff000407fcb4901ff2a8c07fcb3301ff1bf407fc18701ff003c07fcb2b01ff21b407fcb4701ff1c6c07fc01901ff06a407fc65b01ff07b407fc69901ff1bc407fcaa101ff0b6407fc00501ff02ac07fc89701ff032407fc96d01ff228c07fc88301ff1bb407fc0bf01ff130c06bcb2b01af2cfc06bc89301af04e406bc5e301af1eec06bc1750fc9031e34c80c795e6031e23680c79542031e55180c78ab6031e28b80c785b2031e59980c7800a15fa058ca9f0163283c5794019965600660778019965a00665a380198192006643d8019800200664b6801996920066436801990f200660268019803202c61a080b1941e02c61ab80b1920202c645180b1967e02c647a80b1921602c62b880b180f2029a026c61b00a900665a38019809a006606b8019809a00660778019965a006600780199656006638d8019968e0066064801990f60066000801992da006637e801996920066436801990f200664308019830e00665998019803202c646280b1918202c605880c7831a031e32d80c781aa033a00cc87b003303bc00ccb2d0033000400ccb4900332ccc00ccaa3003301ac00ccb470033032400cc96d0033003c00cc6ed00331bf400cc86d003321e400cc8610033061c00cc78b00331e3400cc37300332bcc00cc3fb003315c400cca910033240400cc8a30033049c00cc0c70033114400cc675003102c646280b191821772026c0ef009b2cb4026c077009b0324026c87b009b0004026c6ed009b21b4026c879009b2184026c78b009b1e34026c0b1009b2d24026cb33009b2a8c026cb2b009b2d1c026c96d009b003c026c901009b228c026cb3f009b0184026c1ab009b03fc026c647009b035402640ff965603fe59f80ff912603fe00780ff8e3603fe31080ff86da03fe00c80ff88a2080200ccb3f00330bb400cc01907b902c607780b1965a02c600780b1965602c638d80b180ee02c65a380b1819202c643d80b1800202c643c80b190c202c648080b1967e02c605880ff8c4203fe10080ff83fe03fe03c80ff83d2029a058c00f01632cac058cb3f016306ac058cb470163191c058c4a30163131c058c40d0163185c058c991016101de0778077965a01de5a38077819201de43d8077800201de4b68077801e01de3768077969201de436807790f201de3c580778f1a01de2498077892201de23f8077891201de24a807791aa01de1b9807786ae01de5488077966601de0788077965601de258807785ca01de193807785da01de4808077803201de59f8077912601de48880778c3601de0b7807681e32d1c078c013096103be43d80ef803e2cb2074c71d01d32d24074cb3301d32a8c074c46101d30684074c41501d31dd4074c25501d31ec42e640e5966603960a98b3081932cf4064c06b01931e3c064c49501930324072c3a702a103760c48b3081af125406bc06b01af080406bc1e901af077405340cf9692033e55180cf819e035e24180d7910e0512067cb49019f2a8c067c0af028d03262fa8b3c818f21b4063cb47018f2d24063cb33018f2a8c063c861018f1fb4063c1e1018f07bc05340bd968a)) (q (ReplayFast.packedGroup 6 0x2ccc012cb2d004b007c012cb47004b060c012c021004b058c012c337004b1e64012cb3d004b003c012c0b3004b000c012c05b004b2404012c4a3004b2cfc012c2dd004b0184012c05f004b1244012402f965a00be00f802f968e00be0c1802f82c600be34c802f8c6600be59a802f827600be180802f8e0600be255802f969200be015802f8a2e0752012cb33004b2cb4012c01f004b2d1c012c183004b0084012c163004b0cdc012c799004b2cf4012c00f004b000c012c05b004b128c012c061004b0b74012c82f004b2cd4012c067004b00bc2834021965a00865a38021803e00860c180218f32008659e8021801e0086059802181be008606d8021912e008606c8021819a008603e80218d32008654880218e4600865958021831e00862518021967e008638d8021809a008626380218962008625e80218142008631080218d8200863bd80218a020086100802182460086010802583fe009603c80259666009602e80258a1200963cb88f0804700942f140038006008e0598023801e2cb2002c06b000b1254002400380e2000a002c3a70045000e59e8003800600164b68005817a001659e8005800600164b68005968a0016248800580ee00161fc8005966200160aa8005806200163f780058d3200160f180058de200162cd8005800a011e06f8047968a011e5a380478a2e011e59680478306011e29980478256011e168804780a2058a018cb3d0063000c018c96d006300045964003800600c60078b2c800702b4001c07700070fe4001c00300632d1c018cb450063011c018c5170063037c0bd4003967a000e056800392b6000e03b800381be000e1fc8003800600c65958031928a00c60c28b2c8007037c001c3f900072cb4001c0030063062c018c79f00631c04018c4c70063220c01840ad815a02c659880b1965a02c603b80b187f202c600180b1831602c637980b1968e02c63d380b1965602c659f80b18e3602c60c080b18d8e02c631080b1835202c60dc84a2815b01dc056c3f9015b02b4058cb2d0163003c058c0030163062c057c6f30a0502b603b80ad87f202b659680ad800602b60c580ad81b602b636a80ad8f4e1d6a055cb31015705543e4407d80fa2d1203bc68900ef01dc055cb3d015725d4055cb4500fb011c03ec03d00fb078c03ec155166101de3c78077874e01de0358077892a008a038c78f00e30e9c038c49500e301ac011403f901202a2014cb1b0159008e0a881fe8033102c221400990f600260048019803e2cb2004c009003321b400cc879003321ec00cc18700331bf400cc6ed00332cb400cc00f0033000400ccb4700330064011c0230053036c014c1ed00530654014c40500532404014c48d00530514014cb3f005323ec014cb3d00532cac014c911005100be399802f84fa00be12e802f8b8e0802011c01900470024011cb2d00472d1c011c87b00470004011c00f00471bb4011c6fd004721b4011c8610047061c011c02f00472404011c18f0047128c011cb3f004712a4011c40d00472cd4011c07d00472ccc011c16700471adc011c79100471d5c011c6c100471f44011c023007f039401fc0df007f07c401fc163007f1abc01fc351007f0b6401fc0fb007f0b9c01fc27d007f097401fc5c7025d00be00c802f965a00be5a3802f90da00be0c3802f8d3200be44b802f82c600be01f802f966600be01784c2807f1a6401fcb2d007f2d1c01fc87b007f000401fc00f007f1bb401fc6fd007f21b401fc879007f061c01fc405007f123401fc55b007f145c01fc57f007f131401fc07d068500be34c802f805e00fe59f803f965a00fe43d803f830e00fe436803f8d3200fe44b803f838600fe00c803f968e00fe000803f801e00fe376803f8dfa00fe43c803f967a00fe4b6803f922200fe055803f80e600fe595803f8ab600fe0aa803f8a2e00fe09b803f81ba00fe05f803f966a00fe2d380d6805f2cb4017c187005f21b4017c897005f0064017c00f005f1bf4017c879005f01ac017c145005f1234017c3f9024900660048019965a00665a3801990f600660008019801e006637e801990da00660c38019803200be595802f896200be4e8802f807e00be035802f892a00be0178071898e01c62618071824601c65998071955601c65548070805f2d1c017cb2d005f003c017c0db005f07b4017c163005f03040174071967e01c630d8071835601c638d8071968e01c606e8071804601c609c807185b201c625180718c5e01c63d580718d3201c646c8071913e01c62f485da807f274401fc87b007f2cb401fcb47007f002401fc00f007f006401fcb2b007f1c6c01fc001007f1bb401fc86d007f061c01fcb3d007f00a401fc699007f07b401fc897007f1bc401fc7d1007f220c01fc4c7007f130c01fc4c5007f1b3401fc77b007f0b0401fc107007f131c01fc4c3007f131401fc617007f1dec01fcb3f007f04e401fc1a508f100a659e8029801e00a638d8029968e00a63c68029920200a60268029831e00a62518029967e00a62638029895200a603080298d9a00a63bd8029966a00a616080708033002400ccb2d00332d1c00cc87b0033000400cc00f003321b400cc8790033061c00cc0d900330cc400cc0f100332ccc00ccaa900330064014c49500532cf4014c96d00532354014c84f00530654014c029007f) (ReplayFast.packedGroup 6 0xcda002c003000b0084002c88d000b205c002c025000b00ac002c02f000b2d1c002cb25000b2c6c002cb49000b0264002cb3f000b03b4002c029000b064c002c223000b1264002c00500672cd4019cb3d0067020c019c03100671f1408d40318f2200c63ea80318e3600c620a8031965600c6121803185de00c6031803181c200c634081b6805f2c6c017cb49005f0264017cb3f005f2d1c017c491005f2b5c017c3f7005f12c4017c567005f14b4017c0ab005f1c640ae402b968a00ae009805a804b003c596402186420086010802583260cda011c1c1032d0086001802187a6008605c8b2c80271a64009c03d0155004600180118452004605c83d280130774004c1e9014d000e001800990fa002605c8b2c800f000c003c87d000f02e459640038006001e0078b2c8007001c001c003001302cc004c0110013016c004cb470013128c004c0210013124c004c49100131254004c8d500132cf4004ca9100130024009c3730027017c009c4a9169100265968009968e002600380098012004e05980138022004e01080138586004e4808013967e004e00180138926004e24a8013967a004e47a801388fe004e0538013864e004e02d801391aa004e5488013917e004e21880138946004e2068013830a004e3638013897a004e2588013898e004e0c780139666004e00980238c0e008e03a80239656008e0e0802380fe008e29a80238ef6008e1bb8023936e008e19080238ce2097a010cb2d00432d1c010c78f00430044010c90100432cfc010c18500431b1c010c4bd004312c4010c4c70043063c010c05b0043001c010c00300430084011cb330047004c011c12300470014011c8bd00470404011cb2b004701b4011cb3d0047224c011c6cd004710a4011c8f50047283c0114021965a00860088021968e008625180218f1e00864808021967e00860c280218d8e008600480218166008625e802189620086263802180b600860038021800600864228021903200860198021800a008659e8021804a00864db802190ea00860918020804b1e3c012c011004b016c012cb2d004b2404012cb3f004b0024012c0b3004b2d1c012c4a3004b2114012c819004b22f4012c4c7004b0014012cb3d004b10a4012c185004b0cdc012c40d004b000c012c38d004b0c0c012c0a500bd008645e8021967e008643a802193aa00863d580218c52008630b8021840200864478021843e008659580218b8600860cd8021816a0086071802188b21b02008cb2d0023000c008c0b300231a64008c8d500232d1c008c4c3002307b4008c89700230614008c00900230e04008c02100230fdc008c1550023078c008c1a300230f6c008c51700230034008c0350023058c008c59100230164008c1250023251c008c12b00230194008c095002301a4008c44900230e64008cb4b00230234008c2b100230924008c09f0023028c008c1d900230744008c07b00230044012c337004b0c14012c2fd0a7d00465a38011816600461ed80118d32004600880258002009619080258aa20096165802586f20096422817080431a64010c003004302cc010c8d500432d1c010c4c300432cfc010c18500431b1c010c381004307b4010c00700430024010cb4500431234010c25700430084012c011004b0c84012c431004b0e04012cb47004b07b4012c0b3004b1a64012c897004b0614012c8bd004b06a4012c7d1004b0034012c7db004b0944012cb33004b0b2c012c0f3004b181c012c709004b147c012c6cf037d00863c78021968e00862618021967e00860c28021816600860198021866e00860028021917a008659e80218de2008610b802180c2008659980218332008624c80218026008659a80219692008659580218db6008655080219126008609c82a4800f000c003cb2d000f003c003c01f000f060c003c0b3000f2d1c003c799000f2cf4003c021000f058c003c591000f024c003c007004b0664012c499004b2cd4012cb49004b00bc012c02500571a64015c8d50057130c015c8bd00572cfc015c1a900570034015c02b00632d14018c35700630184018c6db006314a4262402b87ee00ae28b802a804b2cb4012c01f004b060c012cb47004b001c012c499004b2d24012c199004b2cd4012c021004b1644012c093004b1e64012cb3d004b2194012c00f004b02cc012c003004b016c012c18f004b2404012c4a3004b131c012402f965a00be00f802f830600be5a3802f800e00be24c802f969200be0cc802f966a00be010802f8b2200be049802f8f3200be59e802f90ca00be007802f816600be001802f817a00be263802f83da00be0c7802f920200be25180258962009604e8025967e009620680258ef6009603080258a52009639e80258a0e009606980258e9e00961ab80258b8e06ba003cb2d000f2d1c003c01f000f060c003c021000f1644003c093000f058c003c337000f1e64003cb3d000f003c003c0b3000f000c003cb33000f0094003c0bd000f07b4003c18f000f2404003c4a3000f12c4003cb3f000f0b74003c82f000f0184003cb35000f1d5c003c05f000f1424003c067000f14a4003c491000f06cc0034025966600960108025965a009600f8025830600965a38025866e00960078025816600960018025804a00be34c802f91aa00be45e802f835200be006802e804b))) (q (q (ReplayFast.packedGroup 6 0x1065518041801e01063fd80418082011e57980478926011e023804b965e012e001804b917a012e0da804b845e012e3e8804b828a012e3c9804b967a012e069804b82960452023cb47098901065998041801e01063fd804181ee101201fcb47007f2ccc01fc00f007f1fec01fc897007f2cbc262403d966e00f60c1832c8043008401ecb37007b060c1964021966600865a48021807e00865518021801e00863fd8021804200f6579803d966600f6007803d8ff600f606d803d807a010602080478926011e07180479656011e023804b965e012e38d804b822a131a023c493008f0044023c0db008f2454023cb47008f2ccc023cb49008f003c023c7fb008f06ec023c2a1008f081c023c797008f157434d4041968e01060018041965e1312010c0db004325b4010c40500432cf4010c1b50043126c010403f81b600fe551803f801e00fe3fd803f80e600fe018803f8b9a00fe59e803f880a00fe249803f830600fe0da803f966e0086001812c803b023c00ec0d90b21002604780088023004400ec187003b2ccc00ecb35003b060c01f401781be005e06d86c080230cb4008c011002f000c00bc18f165d00464808011967e00460088017831e005e5978017898e005a008cb4700230084008c01d00230044020c02f0083060c196402f963600be0038b48803b2d1400ec00f003b055400ecb2f098900460108011802200760c1832c80232ccc008c00f00231fec008cb3500231e44008c83700230104008c23b002308fc008c21b002305fc008c04700231c6c008c02f00230554008c29100232cac008c0d90023018c008c011003b00742514047965e1312020cb330083003c020c047008308e4020caa90083010407d4047801e011e20a85a280830704020c00f008311bc020c2090083018c020cb2b00831c6c33940219666008659a8021966e008641b80218042010605c804186fa01065a380418006010659784c4807f02e401fc0f90001005601080148017002c59b402f804200ba01ccb37007300fc01cc6fd07a500ce0c18033815e003a004c0091659002e001800a8063051c5a2402f80061f4a016c4c7026900ae02b8b44805312c45a3402787f21552012c0b907ad00060008b3680431ffc0544019966e006605984ae8023061c008c3f900231a3c092400d801a2cb2004c591001303ac004c61502c1001e0038009801200465a38011802200660f684a28023003c59640078032001e0038011802200865a38021908a00862b5802180120086593802197ce00862628021897a00865978021800600860298021805a00863b98021856e008659e802181a200860e080218ada008659a8021908a00862b48021881a008604080218e8a0086027802186820086172802189c600861508021810a00863e180218f8a0086043803080332d1c2c64007968e001e2b480078ad6001e00480079636001e00c80078b52001e2cf8007800e008629080218a46008630380218dbe008601c82ce800f2d1c003c011000f2114003c569000f0024003cb27000f2f9c003c00700431314010cb2f0043000c010c053004300b4010c43f004307040254019968e00660088019908a00662b4801980120066593801997ce00660138007968e001e2628007897a001e2808007965e001e00380198d3e00660298019838200b2008c00900232d1c008cb2700232c6c008cb33002300a4008c521002307b4008c523002312c4008c60700230244008c61d0023009c008c011003315ac00cc2d100331b7c00cc54100330b1c00cc28900330a14065401189f60722004c0110013000c004cb2700132cc4004cb4700132f9c004cb2d0013007c004c183001308a4004c87f00130c04004c00500132cd4004c0df0013002400cc59100331f0400cc4c7026900465a38011965e1312004c0090023025c008c05b00232c94008c4bd0023000c008c8370023205c008c09900232cfc008c0ed00230014008c0190023030c008c01100432cc4010c469004322f4010c47f004304a4172401981da006602d8019906e006606f80198006006607e801980320086598802188d200863c88021838200865e28021917a0086595802180c600861048021921a00860448021955200860208021882a0086126834c8033037c00cc1b30033138c00cc7c3023500260048019801e2cb2008c39f00232cfc008c4c50023029c008c11b00231404008c34d00230d04008c0e3002310245954009800600260f68009801200461e68011966600460b5801180222cb2004c0050013037c004c1c100132f14004c71d001322f4004c15500132cac004c48900132d14004c06300132c6c004cb2700130824004c00900332ccc00cc8370033243c00cc8b3003303ec00cc067003319f400cc4310033059c00cc945003304bc00cc3eb003303d400cc61d003312ac00cc5bf003313f400c4005804a00165a38005805e001659a8005800a00860458021839600860d480219666008638d802196560086031802184120022002c02f000b2cd4002c003000b0084002c88d000b00ac002c025000b00a4002c005006707cc019c12100670704019c71b006722f4019cb2b00671224019c0630067026c019c2090067243c019c0bb00672aec07d402f800600be010802f902e00be446802f805600be0c9802f963600be5a4802f8322) (ReplayFast.packedGroup 5 0x6e1fc801b8de6006e59580568017002c00dc3f90037006c00ec183003b0cb400ec6f3003b2cac00ec901003b2cfc02b400b8016006e007801b801a006e00c801b8306006e196801b8076006e37e800480170064005c00f0017060c005c00b00372d1400dc1fb0037011c009400b968e002e0c1800b865a002e001800b8452002e129800b801e002e24a800b917a002e01d800b80d6002e00c800b8bea002e100800b80f2002e005801b83d2029a005cb4700170cb4005c00100172d24005cb210017003c005cb3300170084005caa30017033c005ca930017079c0054019808a00660c1832c8017039406a4007806a001e2c8800780922d2a000c00b00030004003400b806208a2003cb47000f002c003c56d000f0044003c00f000f006c003c569000f001c00bc71b002f1be40114007968e001e00580078ada001e00880079176001e00d8007966a001e00780078166001e0018007800e005e4a180178932005e00a80178642005e00c80178ad6005e00e801780de005e0268016803b000c00ec00f003b02cc00ec943003b1644016401b968e006e59784c48017002c00dc30f003700c400dc0150037006c5974015801e005659b80158166005605c801480372d1c2624015966e0056001837c8017002c00acb37002b060c00ac00b002b013c59b400b8452002e05c800b8016005602e8015965600560078015816600565a3801580b2005659f801580860056001801580c60056012801586fa005638480158052005626380158d8e005600e80158082005617c801583820822005c05d00172cac005c043001708a4005c0b900170004005c01f00170364005c00f001702cc005cb470017000c005c00b002b014400ac0150037018c00dc0250037049400dc4a300371c2400dc6990037009c00d404380862d1a02ec05900bb2cfc02bcb4700af003c02bc4c700af131402bcb2f00af1c6c02bc00300ad01662618b4680af186c17c403d87f200f202ac1831159014e06f8053801a04aa020c60700832ccc020c32100832114020c84300830dec0204051965a014601c801e809f00c4199403f8d3200fa026c79d01cd012e0768054808f037c023c00d0b050106303804185ca01065998041908a053201fc3f90f4900f62ad846c80630c24018c301002100865998021969200865518021801e00863fd8021804200c603980318e2200c6018803d8b9a00f659e803d87f200f6249803d80d600f601e803f830600fe092803f851e07fa01ecb49007b2ccc01ec00f007b1fec01ec03f007b00f4597403f966e00fe00184a6807b2d1c2624021807e008601e80218042010659980419692)) (q (ReplayFast.packedGroup 4 0x1564005c5170017156c005c17b0017008c01040078306001e1968007805e001e00e80078d32001e00b800781be001e00180078016001e59e80078032001e26380078002001e5a480078056001e03980079666001e54f800780aa001e59a8007800e009e0118027807a009e50a80278a0e009e3c288828047005c011c18300470cb4011c2290047000c011c0df00470064011c4c70047003c011c05300470acc011c1150047044c2c840078306001e00b800781be001e01b8007968e001e1148007860a001e1968007805e001e00780078d32001e0f680078032001e00e80078fa2001e16480078926001e49d8007807e001e2028007887e001e1cc8006803b1a6400ec019003b000400ecb49003b003c00ec155003b00cc00ec8bd003b2d1400ec4930079005e5a380178306005e19680178032005e0078017800a005e43f8017802e0076009801d835200765a2801d8066007645e801d892600fa00bc05b002f006c00bc183002f0cb400bc019002f001400bc87f00232d1c008c18300230cb4008c003002308a4008c2530023002c008cb3d00230064008c4c700230004008cb490023003c008c04b00231314008c4b10023128c008c2f900230554008c01700230d5c008cb330023004400ec605033d006e480801b967e006e0c1801b865a) (q (ReplayFast.packedGroup 3 0x364003c0c5000f1644003c009000f024c003c2f9000f12f4003c1c100e900160078005800e00160068005968e001600c8005830600161968005800a002e43f800b8bf2002e347800b8026002e0d4800b968a002e42788bc800f001c005c01b0017060c005c32d0017016c005c02f0021001e00b8007968e001e0c18007865a001e00180078032001e2638007803a001e003800b968a002e28b800b87ee002e5a3800b81be002e0c1800b865a002e000800b9692002e0bd800b9642002e08a84c4800f0074003c699000f005c003c0df000f2d1c003c183000f0cb4003c229000f094c003c001000f00bc003c0070017) (ReplayFast.packedGroup 2 0xb2d00032d1c000c00100072cbc2624001800a000659b80019202000659f80018002000e595805680030014000c01500032d1c000cb3700032224000c00100072d24001c83d00072cd4001c84300072ccc001c01f00072c84001c003000f00e4003c00f000f02cc003c025000f131c003c063000f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001001000000100022002100000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001001000000100022002100000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001001000000100022002100000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 92, 97, 109, 113, 128, 156, 168, 188, 252] 0x1000000000000000100001001000000100022002100000001101020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 46 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ false
    have hv : Q7.OrbitH7.ext p d 54 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
