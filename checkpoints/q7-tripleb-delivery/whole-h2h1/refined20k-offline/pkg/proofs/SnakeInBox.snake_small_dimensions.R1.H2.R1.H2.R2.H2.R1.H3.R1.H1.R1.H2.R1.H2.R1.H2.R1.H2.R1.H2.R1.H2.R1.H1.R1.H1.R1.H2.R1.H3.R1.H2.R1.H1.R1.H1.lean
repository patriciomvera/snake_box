import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b633c6588b)) (.fork (leaf 0x1c61cc33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61bc3582b) (leaf 0x123816))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1722c454889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x18622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x19631461883) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3b472865)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce33c638c3) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 99 [97, 103, 115] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3344684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x17627c4d88b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c4c859)) (.fork (leaf 0xfa1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4e01c)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b43284d) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd219c32863)) (.fork (leaf 0x1aa33462845) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21e434867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1161ed)) (.fork (leaf 0x1ca2d452825) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x107151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1d439833) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10714b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e62ec59893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1de3a473867)) (.fork (leaf 0x16625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1de3ac678cb)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1a432825) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x13225c4a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x2023fc60881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ae35469893)) (.fork (leaf 0xe21b43584d) (leaf 0x124818))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xda19426845)) (.fork (leaf 0x1ca324628c3) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xd219c32849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2b4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe214426849) (leaf 0x19222424809)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x108a0f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762d459833) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16224447889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ea3946a8c5)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 98 [97, 100, 114] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xee1a433827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x17e27c4d81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1be36c6589b)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x6d05a)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x10616d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1822c456891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239471865)) (.fork (leaf 0x10e18d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1131c5) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10d1ef)) (.fork (leaf 0x1171a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43d83d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb215429845) (leaf 0x15a29416825)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1e61d439853) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1de3ac738e3)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(bitC h 33 1 3 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1d432863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xe618c29833) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1101d1)) (.fork (leaf 0x1d61ec3584b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762b4558a3) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce394718a3)) (.fork (leaf 0x13224444809) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c634c61883) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x106a0b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x18620c21803)) (.fork (leaf 0x17e2f45d83b) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b235462855)) (.fork (leaf 0xde19c2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2d459833) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ca31452865)) (.fork (leaf 0x11218f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ae33c63847) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 99 [103, 107, 35] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be3746d89b)) (.fork (leaf 0x1ea1d439855) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x5b036)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e635c698c3)) (.fork (leaf 0x1da1b43284d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x388390660c818a30842044) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21c434865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x112a23)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de39c71867)) (.fork (leaf 0x1a626c49883) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 114, 66, 34] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba3446684d)) (.fork (leaf 0xd219422825) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1de3b4758e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12c828))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b635469893)) (.fork (leaf 0xfa1b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623445883) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda1ac2684b)) (.fork (leaf 0x1aa334648c5) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21a433829) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1141dd)) (.fork (leaf 0x1021e42c839) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c434831) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a224446889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1a233c668cb)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be3446788f)) (.fork (leaf 0xee19c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1822844f891) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc33837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x610a212422843084)) (.fork (leaf 0x1822e45a8a9) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea35469855)) (.fork (leaf 0xe21bc2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e22c456831) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ce324638c3) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233c48851)) (.fork (leaf 0xf61b43584b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1161ef)) (.fork (leaf 0x1d22a453889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023846f8dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x105e04262))) (.fork (.fork (leaf 0xba15429845) (leaf 0x620bc1682b)) (.fork (leaf 0x2023045f8b9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x10ea1b)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e2644b893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb1d5c2b6)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d633c6584b)) (.fork (leaf 0xe61ac31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec39853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1722dc4b837) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023c4748b1)) (.fork (leaf 0x1d22e454889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x18624c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c631461883) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19e32c4784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1662ac51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc33837) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x10e1f5)) (.fork (leaf 0x16e2d459893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1da39452865)) (.fork (leaf 0x10d18f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ae31c61847) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 99 [97, 107, 35] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d638c658ab)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10e1d9)) (.fork (leaf 0xea1cc32855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x5702e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x19a2444688b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca35462845) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61d439863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17a2e45a895) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1ba36c6a8d3)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1101e9)) (.fork (leaf 0x1722644a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x11e23445883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xde19c27847)) (.fork (leaf 0x1ca334628c3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0x120810))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021e434859) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214426811) (leaf 0xba1340e80d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba35462855)) (.fork (leaf 0x1021c436851) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e62d459893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14224446889) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1de39c678c7)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce1a433827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17e27c4781f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea354698c5)) (.fork (leaf 0xe21bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x101147) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1e22c456891) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea394718c5)) (.fork (leaf 0x13e2444788b) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c159) (leaf 0x1be35c4f897)) (.fork (leaf 0x19e324638c3) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234467851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1121ef)) (.fork (leaf 0x1622a453889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215429815) (leaf 0xde19c17827)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1be3646b897)) (.fork (leaf 0xf61dc39863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e4748b9)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee39c53867)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb0d5a2b2)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 5 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0xea1b434865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1d239464869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61cc31833) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x2023fc78881)) (.fork (leaf 0x1ee2dc59837) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1d6394718c3)) (.fork (leaf 0x19224444809) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x20230440841)) (.fork (leaf 0x19a324628c3) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ea3646a855)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762d459893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ba354668c5)) (.fork (leaf 0x10d1c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 34 1 0 (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x14227c4d81f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfa1d432855) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x6704e)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e635c69853)) (.fork (leaf 0x1da1b42682d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d2394718c5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x10e1c5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21a432829) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x10d1a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021f43d875) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x10c153) (leaf 0x14227c1081f)) (.fork (leaf 0x1822fc5b89f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e61d439863) (leaf 0x129822))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ea2f45a895) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1da3ac728e3)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 33 1 0 (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1b432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x17627c4d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b899)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c718a3)) (.fork (leaf 0x15623c45883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca354648c5) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21a433849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x130830))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1aa3144a855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e62dc59893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a22c448889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1da3ac668cb)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de3446788f)) (.fork (leaf 0x1ce19c23827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e23b4758cd)) (.fork (leaf 0x340380600a113c27048020) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a839) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xde1ac3382f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10e1b1) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394568a5)) (.fork (leaf 0x1ce35c648c7) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61b43584b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722a452889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023846e8d1)) (.fork (leaf 0x12622c41803) (leaf 0x106605262))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1e61dc39853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x17e2e45b837) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xb2d5e2ba)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 80 [79, 78, 72, 96, 112, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x16e27c4b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61ec39863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ee2e45b897) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec35863) (leaf 0x123896))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2023c4748d1)) (.fork (leaf 0x1d22c454889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d639c728e3)) (.fork (leaf 0x14624c41803) (leaf 0x132834))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1a631461883) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1ee1dc39837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16e2d4598a3) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da39462865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce35c638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xfa1d439855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x5602c)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1b43284d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac71863)) (.fork (leaf 0x15a2444688b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca33462845) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x109151) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ee3a473867)) (.fork (leaf 0x1a625449883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1b235c6a8d3)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da344668c5)) (.fork (leaf 0x1ca1b434865) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x10e1e9)) (.fork (leaf 0x1b22644b889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf15db256))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023f478881)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b435865) (leaf 0x124898))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1942a845)) (.fork (leaf 0x1aa334628c3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de33c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762cc5589b) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba35462895)) (.fork (leaf 0x1021c436869) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a224447889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b634c6589b)) (.fork (leaf 0x10c175) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x72064)) (.fork (leaf 0x1722dc54839) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xe21bc35867) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822c456831) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1da39471865)) (.fork (leaf 0x10f18d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x102159) (leaf 0x1ea3545a895)) (.fork (leaf 0x1151c5) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c234467891)) (.fork (leaf 0x1d21a432829) (leaf 0x122894))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1101ef)) (.fork (leaf 0x15229c52889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x131832))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439833) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023e4748d9)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c53867)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ee3cc738e3)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(bitC h 33 1 4 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca19431825) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61cc31853) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3d479873)) (.fork (leaf 0x1d62b4558a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x15224444809) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1722dc1c837)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b875) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12222408809)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762d4598a3) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11518f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x38c398670c818e30843046) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 99 [100, 97, 103, 115, 67, 35] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21d432855) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e635c69893)) (.fork (leaf 0xfa1b42682d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1822c4568a9) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2b44680d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x388350660c818a30842044) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a233c66851)) (.fork (leaf 0xf21a432849) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x102a03) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1b235c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 98 [97, 100, 102, 106, 66, 34] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da374668c5)) (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x85)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1b43582d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1da2b45282d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e639c718c3)) (.fork (leaf 0x13623c45883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ca334648c5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d21c434867) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1151dd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822f45d8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ea35462855)) (.fork (leaf 0x1021c428831) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1e62dc598a3) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a228448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1ba36c668cb)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be3446784f)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1c22844f891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a899) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c4a855)) (.fork (leaf 0xde1ac3384f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ca38c62865)) (.fork (leaf 0x19e27c4788b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ae33c648c7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x2022043f879) (leaf 0x105e04406))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2023045c8b1) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0xee1cc29833) (leaf 0x12a824))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x110a1f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb255d2b8)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61ec39833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ee2e45b837) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4688b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce394718c3)) (.fork (leaf 0x18628c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xee1cc1b833)) (.fork (leaf 0x1c631c61883) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6388f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x14620c11803)) (.fork (leaf 0x1f22e45a839) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235462895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x10f1f5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea39462865)) (.fork (leaf 0x11018f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce35c678c7) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d638c6586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1141d9)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x5a034)) (.fork (leaf 0x1722dc5a899) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b635c69853)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1111e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x3883906a0cc19031442044) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xe21a432849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2d45683d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf61d439853) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c63867)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be36c6b8d3)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 98 [100, 102, 106, 114, 66, 34] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x10b139) (leaf 0x1111e9)) (.fork (leaf 0x1b22644a889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23646b899)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023c460881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xda1ac3282d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1d62ec5582b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c718c3)) (.fork (leaf 0x13623445883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ca354628c3) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21a433849) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3946686d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x10e1dd)) (.fork (leaf 0x1021e434839) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xda1341680d)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021c436831) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762dc598a3) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224446889) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee39c6b8c7)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 5 (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c62895)) (.fork (leaf 0xe21bc3382f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x107147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622b448831) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2444788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ae324638c3) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e234467891)) (.fork (leaf 0x1d61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x114a27)) (.fork (leaf 0x1722a453889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee19c1b827)) (.fork (leaf 0x118a2f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf61dc39853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce31c53867)) (.fork (leaf 0x10f195) (leaf 0x138840))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb155b2b4)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(conC h 11 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0xda1a432845) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239454869)) (.fork (leaf 0x110197) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x2023fc70881)) (.fork (leaf 0x17e2dc53837) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b435865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1d62ec568ab) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d6394718a3)) (.fork (leaf 0x15226444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xba15426845)) (.fork (leaf 0x1aa324628c3) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433865) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021e43a869) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2ec5589b) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b23544a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14224447889) (leaf 0x114621440))) (.fork (.fork (leaf 0x10615f) (leaf 0x1da394668c5)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xee1a433847) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13e26c4781f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1be36c6989b)) (.fork (leaf 0x1ea1d432855) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x6a054)) (.fork (leaf 0x1822e45b899) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1622b454831) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d2394718a5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x10f1c5) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e2344678c9)) (.fork (leaf 0x1d21e434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1111a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021f43d86d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xda19416825)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b235c69897)) (.fork (leaf 0xea1cc29833) (leaf 0x1298a2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca1b432825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1b627c4d893) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23646b859)) (.fork (leaf 0xf21d439865) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x87)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e635469893)) (.fork (leaf 0x1da1b43584d) (leaf 0x12581a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15626c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ca354668c5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21a433829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10e1ed)) (.fork (leaf 0x16a2b452825) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xba1540e815)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1be36c678cb)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1de3446784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1101a1) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xee1cc33837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1de1bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3945a875)) (.fork (leaf 0x1101b1) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ae33c638c3) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a233464851)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22a452889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023846c8d1)) (.fork (leaf 0x14622c41803) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xde1ac1782b)) (.fork (leaf 0x18e31461883) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722dc53897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb355f2bc)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d022a1c54315ce2ca229bc90f0a6d15264a489431681150627a88e30a6f244c19342d585aa0c62299cb290a7e02340fd44e58be2139459745318a7e150438e4529820e0424191450b95822aac28c4509965208145bb82008a03023456d8b2889eb2cbc46f82c111c513a659083bd01020342272cb21077a021406844db86d20d9c18c44d987962cc4445893a89af0cf41a1832289ab3ef47e6440b88163842269c40b1c1d133e2058e0c8983102c70544bf88163822078c0f11a4912c60788d22895f03c469044ad81e2347a24fc0f11a390ec61d88d1689330ec468a448b8762344a244c3b11a21121e1d88d0e876b0ed467c4485876a33da241c3b519e912061da8cf288f70ed4678447787b6326a239c3db193111c61ed8c9688cb0f6c64a446383ea31e21eac3d518d110d61ea8c6687af0f5c62d43dd87ae31621d9cc4b07ba0ecc61e443387ba30e2216cb1f0f95107e58d87a8883b2c7c3064091963a024220dc94b16610a8e1518b32882f18943ac4413865617bc44c85ea881738140008e06881333ec32f8cfc880f1c8c39287270e520c9c440888316810fee0dc8b2487bf2c940298b2c87b3020403d43d1933e268418f43cf96461a9c352882305fe00fc590405f96560c0402f8308876b33b41968cee8763342c686814982922c921bfccfb16e233f21b2cd271a520d7e0be8b2481e334641a98d1a81c30384662400b80163354662835f00160f341ed8cd501e2322c64d8cad0016335c65a8cbe86bf327c5b58ca081e333146408b631905002e1ef80f107b632741e68c8f07b231fc1ea8c6f06fe0d941d883b5079e0d7c0058fcb1f922ffa005c00b18190d7e1af8c1a879f0f3c61243b5876a30ca1d8c3b118850d961b28c5286ff0f4463040f187b60f340fa83d507ae32c46598c9f1942326c6458c8d190231ec6348c5b01e20ecc1bf8c3b187a30dc61581f9185103c662580f118890f7e65a8cc287bb0f74613832918510f761bf8c2a87b732441a88c92879b07d41ec8c7c83eb0f6c1ee83cd07660dfc6268c4f188e30ec61e8c37185607d461443dd87ae31721edc3d518d50f661ec83d707a2317a1ecc3d518d90f5e62a800318ad0f56631832b18c90f461b283cd18a10d961d8836518810ec61da83b118610ed61e783b518450f3e1e783d11f923f1c5fe43d18016302a1e7c35f18310f361b283b3187d0d961d88365185d0ec61da83b118410ed61da83cd1f8e3f145fd43cd801630221dac35f182d0ece1b2837f18590d961d88365183d0ec61d883b31f8a3f0c5fc43b38016301a1d8c35f18290dfe1b28c1d06fe0ec47e08fbf17e90ec60058c0286ff0d7c608436586ca0dfc7e18fc117ed0dfe0058c0486cb304c1afcb1d181d002e58c8c00801300245d6800a86b700245d5800a86b300245d4800a86af00245d3800a86ab00245cf800a800f00245c6800a800b00145a8800686a700145a7800686a300145a68006800700145a58006800300045a48002865b00045a38002865700045a28002865300045a18002864f2c7c58d8b3c86472c7458c8b3a863f2c6c58f8b3886332c6458e8b36862f002c588800885fb2c2400542f9960e002a178caff00150b9e578800a85cb2bbc00542d9950e002a165c97f00150b264bd800a858f25e400542c58fca001a161c7e1000d0b063ee8006857f1f6400342bd8fae001a15dc7d5000d0ae63e98006856f1e2400142b58f0e000a159c78500050aa63c0800285431de4005428f8d06001a144c681000d0a1e33f8006850b19ec00342838cee001a140c675000d09fe339800684fb1914001427b8c86000a13bc641000509d630c800684ab184c00342538bce000a116c5e5000508a62f18002844f177c001421b8bba001a10bc5db000d08562ec80068423175c003420d8ba6001a105c59f000507e62cb800283eb165400141b7800e163c00241b5800e163400241b3800e162c00241ad800e1624002419b8006161c00041998006161400041978006160c000419580061604000418d800615fc00041898aee00220b7c571001105b62b7800882d7155c004415d8a9e00220adc54d0011056626d800882af1364004415589ae00220a9c4d5001105462698008829f0f6c004414d859600120a5c2c900090516163800482730b14002413585860012099c2c1000904c615f8004825f0af4002412d85760012091c2b90009047e1448000823b0a1c000411b850a000207bc283000103ce140800081d709fc00040e784fa000205fc27b000102f60ae80048157056c00240a982b20012053c157000902960a980048147054400240a1829a001204fc14b0009027608e80008137046c000409981560012049c0a900090226053800480ff029400240798142001203bc09f000901d604e800480e7026c002407181320012037c075000101b6039800080d301c4000406780da0002032c0690009018e033800480c30194002405f80c6001202ec0610009016e02f800480b30174002405780b6001201ac059000900ae02b8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x2cb2378ca9d166900260048b0a8bd72a5c59a45ab8de22c9a2bcca9f1669144e54d8b3489072a6459a44718a262cd222ec32b0bd5115e0048578807f115c22e8b3e807b00fc01e8b2b0b562c8a1ebc48307ae338c66d8cd9021e2c821ebc471164232d465c83d7193e02d465047019d92177476541a383462c8a37fc2db05ba0c6237ec6b70a6d1bee592817702820fea377c1d303751bb6598893517b618621f7c3ef0631161e00485670af1016603280590b0d1bae03183228dcf28d45ee8a2c8cc3198462445278a4e3e42372c5271f1d11c62388cce8c9f193c63a41b983723212371ca6314691b6e4148b2a8daf39e41a28e7a8d7f36bc3958db08d7b2c9c39286570df11aee76489151d951ad6595830102660c0a358c80b126d1aae00283228d5337ac1358de88d4336f46df8daf1b62368c5c58d9a8d371c5c5944305860a2caa067cb2101a22d9406746979296251c59582d106011a160a384468d072cac1848b5506091a0604e809b07f519fe14f83948cfb0a7c597467b9652080c0fd844700ea18ba0e0c1c1164919e61358b250992014c1fd467782862c9233acaa515462d02339cb3315562abc597829f084519c659885490c3119be488890d168117ce2f9866d964203645aa80d48cd72ccc14f85250845198e2618167091916863fc84738b4e209a231c68b0d220c7a1edc1f303e20c621e6c3a9122a2cba19ac33516590ed63498695063d0ec659983eb092a108a1bfc3290b4107d6599844f0b1503c659486670e4a1c6a070c899112a0c7a06ece79069e39ea060cb3112722f9449a400b86fe198c07883b107aa34241da847308c6002c0fa83cd07b633a466c8ceb193e32d406e8c9f19b231c40608b2081bb31e464680e1193e336406e8c8081c3326c6448c99195e32fc0708cd088c7118c6548cb5197911ce65a8473197e334c0058cea8cc70d94699437f9a8e35143318d3506fe34da331c3d51a0a1264258848586ca34c21eac4850cc611c466983d508e63302331cce708e233346628ce519b62db466c447187aa32d465e43d7876632921eac3b308c632aa1d9c4710cc619ac1ea83d70cc20eca335c64f18ed198e0dc8c868cc3311402a8c468cbb37dc0038df88cb738c40028e328cb32cc471f880b1c8119565988efd12d23bea2c9cb331ec212a47b145279666164c7c685271f15164e2c98b348ca73eb41ad8fae88ef3ed40048fb688e7118c657847703720f34645446388e6194c32784628ca706e4644464f98e22c9c6398085164119365968e250562388a0fdc1fb1651191e09e81c7038106f659281cb008e154a0dccc81011e320a050cb25037202840de4645965620a441785a905720c9a321c6f7164d11a67a084691e85116e7a0845b1e85190610d83268c7f36bc6d88747164d08161028b288a4f149c59945178a2e2cd231ecb3515ae265454b463b8d422c8a31ccb2b0612017c599842b0846052c053832280ab015459246339666125c1f684228c5f11442298322880b02dc05c83188807101420183188c5b21fc44283268c3324ec5984617927e2cc2254c4a9149a2caa30ac1290b15184e5998453025210a227acb2b165e13d446f82a3083d1846132860d82c6155a305c44916ea110a2fec103064e001429445f99652143c27e81fa8bef3a7c4618ea08beb1ad43588b408bd31acc35c8b408bcf2c94596859f0986165c19781b9025a179605083228bc72b6c2bb8b288bc31fc418f45df966222bc3f889368b273e2c7c68593155a2cba2eec92112360c9a2edc7f3133e28ba2ecc60507a1175e5b981be805f00bc59045d59332265c18f433386662cb22e9cd631af117463e18909176a240a2e7c8e7165d08a630282290aa90a961f282a48b9b24245db890688df11bc59f45cb964a070c5ba85528b93099408145c79eea0d5c7bb45c5970a08e22e1c26302051706130858e8b7f0fac28d45bd84da040a2ddc3270f32239a2dcc9670aa916de5b080fc8b673a7475845b19e0e0d54784459d9f2e16722d7c26501f914665ce85188b5b1c8459445a587d6144a2cfcb2d09860cca140c2811f4116761408f9e8b33166459742b795a22b245a042a58a4a146a13bc2b704ed0a3e1528b32850b2c8c35082850d3d0a1e1438b2284ff09fc5914287851e0a1c34e459b965a130c19a459987322e4c1cd4597964a130c2a944b386ae12ca2cacf4108aa3d0a259c48f089a12cc26e45939f1614bc7c642819f360d647ce427f84fe0a0434e45918dc21b7c18f458d91561632141cb29114615d456d82bd0e3a0a0c19345818dba1b6c18f41f7829207dc2c0458f83d208da2c6c8a9063d070e0e18b248b031604594427784ee0c7a2c5c427172610a22c4c90717d224022c3c147097a07122a0c541165d16165968337172a0cca2c1c7f514610cde19b8b2c811f023c3058b288b031b642ba457f8a2a2cd2048cb290c1602422bec2d3059e0c62042c0850be62cba2bdcb33084610ac0538451064515de5928147097a0fea16ac2d705a90af647f82bd120915d65948adb0e2d15c60a3843e8adf2cd4369856d95562a622b5c6ab0d6214da2adc32d0ca21a2c32445598f8623fa2abc241171208ea2aac90717ae24122a9c1bd164915465528a5b1605153e5558aaf072915364cd899d063d060e2b481f1030608da2a5c95d12ca) (ReplayFast.packedGroup 6 0xcc0bf872c8fbb187422e43c38786254c59747db96621e86404870e877f1e844a583bf165d1e864a78b2a85470a8c3d08b2a8fb33a7c754455190fe0d161a28b2a86b725341ad87650aa11f5e59080d916be034a3e7c08301a9193e7a2864e8f233c8c79b478f9e463cca260cf171de613023c5cecd1dc11e267528eb88f0f39fc74a4435886a39a23c2ce531cd119767298e6e8cb3197432c47839b6a37223c0cdb51b9d1dfe2c98d9e8efb36246cf46a99b12369224fc49f1af10d961b28d548cb734ec6aa465386ca353a326cd3b1a9d12fe25f87911d9d12fe25f878f1d7512fe25f878b1d4d12fe24487891d2d122624486a91d01122621a865b1cd510d63268435091212fc70d464d8c9a395221ac653086a1e1c6f046538c1e1e146e5460f8b8e1e0c6db45c78b261e046d045938b261dfc6c54593893e1df46bd449f890e127c6b2448786ca121c6a843d98656004c26d83d886cb11ec1b28d3c805b003c0068329009e15f4016407b865602dc04081e700f507de047826b03ed13463b2835b12a2296c55d8b0287bb2bec3e743d395f6183a139caf91249025e139809686c70f4c1b1436189a20d82170c4d105c10ece1d98cc907ba194c670447b876611ec2e38cca8a4f164c293479d8b261e723cbc7970f391f5679f8f508fa73cfc7a747d19e7a3d3a3e5cf1d1e5d1f2678e8f2c8f8f3bac26947c59d8e3b6a3e0cec51db51efe7638ed88f773b1476c47b79d3a3aca3dace751d151ece73b8e8c8f6312bc72f440b9baa102a3d6cdd708151eae6d68dc08f5336ac6e047a79b5a370a3d2cd811b29002e0058d708f47002c6b743b38f460ecc65347a3994632ea23bcfa508ed12c67d1847689333e947d444859f463ea21eac3d51ab110ce1ea8d5680170f540058d5a87af10cc69f43d58f461214258849907ae0f5468347a38866350a3cfc4331a8111de7d3847685033e6414045279f12149a3cecf870a4d1b967c286e48f373e0c37245939ebe164a3cbcf5d0b2519867ad86608f2b3d64330464f9eae193a32acf550c9d134e77c84d2899f3bdc26745b19dea16c432a8f008b6316c478647919d6e1e3e751878b9d261e2673e86a99cce196e3268e50895f388425744ad9c3e12b2245ce1d0915196670c84888c9b12fc32c865b1c2e1934713465b8cb638d232cc6591c85102e6f3840a8903379424044659bc6119232ecddf086912fe3c384bf0cba37743548dec8cbb19746fd47879b8e1e166d987839b3a1e066c3877f9aee1df66b0849f9a9a121e1b28d3888f7337c1ee43658ca60d9424f848719fe337423d436586ca34aa329ccc70b8f328c65b41b9986e06e226acc35037111de26a84770ca63eca23bc4771f75135626a85c70ca63ec22e3c4771f71164e2e38f730b263da22e3c5c71ef919863308f710b263d9a330c5c71ef5193e3278f6f0b263d92327c5c71ef1134e26986551e09134e2d88f10899f133c32a8f02899f16c478744c18982195477f44c18b623c2a257c4af0982193471744c18cb638f2257c6591c9512b625684af0c9a38b2257c65b1c7512b632c8e488917122c256864d1c5512b632d8e388917196472344898912122c3268e288917196c71b44898cb23912205c40b09121aa46fa44898cba380a240c4d309021aa46f944818cba3802232c4cf08ca1aa46f844658cba37fa21ac4c1086a1aa46f744358cba37f2219c433095e0f5c681848a88670d9469743dd87ba12b424484811a010f761b28d2c837311940dc864f086a0f7421986608ef700f4590467d9de23bbc33e8eef077e3bc233ec41b165d0f2e1e58b2c8bfb182404786010bf910ae5998aaf155619f42154121865a0fa409381208ef30cac057808d00f516fe59a85250b7d185659984530c290a2e000829507ce0a2a3bbc32d02ea050c090476195ae2b6c56e85711651104e31386cd08251be6030805702051bde5988937177224fa11cc23916fa08f228dcb270df22ecc37b4427966604cc0a5842682bf0d4c229813d038e04a40af4515966a146c5c485148b6f16dc080458b8b162cca056c351015914462888b348ebf146c59a471f8e3e2ca238dc71b16511bd637a8b268de71bcc593474d8df22c9a38ec71d16511c6638c8b288e97001c3be46a78d4e2c8a1cac395165d1d26000878a86b30d6457b4743800a1f9a2b9c35b0ae5035606a8b208c370d4430d473f91ca2cba20ec08f08391cee000828a8e7320bc5954737905a2caa39ac93f16611cce49b8b308e6324e4598442388462cca1f0c32d02410e4e1c98b2e872f0e5c597439987322cba1cec39d165d0d561aa83e087370e6c597468786a61a1a397c32b00f5036606c8b2081a3034459040d381a62c8206bc0d716410c061808b2a8e5b0ca401641bf837e2c9217fc2ff16551c8649e8b30859b0014166471788562cca210c42116651c562138b32884b1094599442988522cca26ec35709b906ee0dd8b24835706ac59141a5834a2c8a035c00300d506860d08b22834f069c59141a983522c8a324c32d0c9107fe0ff8b288403080459441fd83fa2ca213cc00704f1080e1018b288e1f24d4598433186622cb2184c30916550c1e1838b2a86070c0c59546a38d462c8a34ec69d16451a963528b228d3f1a7c591470b904e2caa384c35b16051c0e4158b2a86730ce4596432f865e))) (q (q (ReplayFast.packedGroup 6 0x7ac59444b595b217aa03cc0d100f2034a247c48f0969153e2a7829f166525ee595829f092a0c0214ccb2b05320c224bcc10b021a2cfa4bbc14d0645169659a85250b490ac61588b2c88f723cc23d497396560bfc5cc830690b30efc1e5873490ab2c9409e81c7037d20fe1a98326907b20fc42c47c7907e20f233ec67d0f8d130642a867d0981193e41f864e8cab20fc32a45b18cfa16c23cfc4090f3d196642986588917214c245460f881206e43078dce895b214c25647b190a61ec2219c40908650f5e20483d686cb06e4204836487ab10241ea44358372102442984348eff10240dc877e8b8f10240dc85c6891306e4204885309123a52329c1b90812194a4b8c1b90812183c6e4449f881206e424f4487881206e4243447b881206e423d43b3881206e41d94593881206e42c98da48f4b002c3d24797907e1e5a293c83f0a4d1e7641f879c8cc320fc3304795907e1e523e5c8550f951f2642a87c8899f19f426744d38cfa3bb4269496f90aa3c62151c8551e350a3e151828f165d25b65908109006e03624b5cb310c3e22c4387496996660c8c317829d0849258e0ba81790631257e0a382028e8b1a846c18d8c8e831d143a0832692b724dc1aa8b3e92b3035c5a980d492af12f40a183fa92ab06ec5bf81c292a72cac0198302929f2cac1a18039060d02160428b2692972cd436c8adb0bd524fe3008902927b05ec130823e9277098c059823c927306e42048d4b093d24de19f8341167d16d626b82ab0671168e4a3873286ff16d42d1837e926b1b1c3678b2903d6098412049339cca2cb47438e89125f1b5c7368e4d1cad1ace6ae81cf0d662c8a495ce831d0a1b5c72687848fab20fc79d88930faa1e743ca892785021e6c2ce8926924b1c645e2869a8d931b2459347a38eba2c9a005c4090f4624ac6a48857124a002a495c4330015215e0e78d3490ab3c4c2008f1488132ccc67d8cfd10aa1024593485582562c8a41fc83f164906e60dc8b2090a7214c59788568cfb2c8433e88551655249e7d58476924b0f5c1ea46038c3e180c22e491d80e601c406a491789761232485c2bb0586241a022c045005e1cb247ec2c10572241a47dce651cd9132e26584bd146123e61db83c1167d23de0bd817d145d23d61df86f68c2302cc30847b995b22654550478d8f1a1ee43a448f399b6043c66c48e99642114c228862f0a5200bc3eb48e781761cca472c61f0c460c7a471c2c305762402470c31f0baa19a42ad48639656251c43148df8196031c1ca48dd809e232a46bc2c10572242246acadb15ce1d7a469cb351146231a468cb23063e118c3288210919700c43964721877e1c82162c6510d3d0afe15f82c4918f2cd456d8512808700bc021872c917712f424648b989522cca45bc297116522d65928051164a13240a3817907f522ce156873a915b0534455c3af0645227e5948ad90ccd1cde39b8738913b0d24191489b8a7e147203dc08d00f522562478b3e908b098442248938b2a3d2a444c1db109d221e79a8f46910b35740ee8d5e910335a443dcd4b0c9921e625188778a5a15ca379cea91d7a3b4226acb270de62eec37a43b3996a0eca0dcc4d5007a06e243ace831cae39b2357cd5d0d5e357a02dc0d500b603420e7cd5d039e357a0d5cb2306461fa401b81aa905f151c29f85128887110c5ca8446904716a4411882e90e72c8c32b86af0d4921c648985ff120921be5468a2e90db1214258483b85021b9441d486b9b0a3632434c2650475219e5258a2e90cb132c592486385460852430c1e503ce0c6242fc24702c608ea42ecb270e4a190a42dc0470375216679885950fa23ce47a5883c90af384c1478e1490ab3bbc1e18ef090a7384c1518e149073113c41c42559212095447f484f8492091459f464b8c961922391c723109d1cde5d787368ccf2ca439286668c872c9c12582470c86195c591485184ca03e2427c729168121367608ed490973b54773484984ca21160bd8236855f0abc39d483196462114418484784c6163a108c69f04221a92422cbbb0c75210e7948f391e9521061e68322907f3dac2658f6c907b1e5c3ca82810f3620ee242859d096120e62268b3e8c23091c30848378e4e0c9a41ac7270c35099e1338b3e90671adc34e48318d3a1a8c125835f0aad20be59585a9149620b636d8bcd0e0520ae2f7845c858b0b1448348298be223a225bc44d096e111a413c23716f608f2412c5a90db6208e10d863a8b772c8c32b851b0e4a0a2459486a506be170210ac70b042a1ce22a0cb2f0a8214dc2f885ba903f125c33148198c0a117225ac4b50919205e12282590aad095e1228257047914be560852f165d07fe0ff8b730401199e333871e902b28f451b43ef8a4a0fba0d5cb23034a2dbc0d5468d8d1a1a2418f48138b4e0dfa1f4c3e907ce0c62200c9a308022cd2408c14307c10c0e1818b91060d203e3ae868f0eb120162d68bc10e39200e29785250a25200602e806101ad13b627683ee8baf2c942eb855287df14bc24143ed87da0fba12ec25d04de2cfa152c2a516691ffe3ac81e90ede2ca23fec1ef03da0c623fdc2970e751fbe14a8319024e0fcc0f687ed82820f823f5c3ff07fa0c620d0c1a116f2068a3f4c1c703960c8a3f3cb2b053e129c18047e587e61f8e292851c8fc309841238163048514be2978b328fbf) (ReplayFast.packedGroup 6 0x16862d08b2a8d0b14fc34243d9801a0f624f1c52f15850fde16d83f692ab066c50f4879809a283a408c3fd13c51186452897e88b73d047a1845b08c10fe61fc88108bf7255459245ed8d8a17b42fd845c905b20b459543bb877621e2503c6cb0ca21a24324430386062caa20fc28f083d220632d88808d671acc6af465b8f3e196a3e7c7cf1641092e045824a924b1fd459587e314251fee3628a22804b009403b809316620f2c4b38b2d0ff62c9246cc9251651231e4048807063d22ce56b85788ff7099450347e38946128459f472f9556144a2e1cadb0a2515be367848289572cd42b484708807100c39d43ff8ca216aa1fbc3f7116500960128b3087173b9c26742e9966a26842b741ff880226542384189912218142aa402583122ca4012809900ee024c4048807165a0ba40f4853f03fe2c921c3c179070701443964377895615ca174c88b166a0ba459a8b2904960ddc36a8b2686ef187c445897f11b21862174c31f07a215bc593424b8496170a0c4c025070e0e0c1c583af00fe01dc04983771662222c404880703122cb4174805316490ba63f187f516560ffc304824b0b922c920c4cb3515b606242c0860705d10ffe4458189120a2b9c28a83ff07fa1fec39787eb105f2c8401980d68ff7101459047e3964e2cc44058b2d0496222c10c87e3176e182448487fb14aa288459247fb855e0f6c5108b248fc7222c4828a2916650ba659a880907a217aa125c0b3164100961c3838307160ebc1d183ab00fe026403b809306ee00945984219966a223c55582018d8e231a0c4c88f15b6241205dc88f14b50096445882f164228cc44580bb148a00942b2855f17121cd439780d5128e213c5958033166609145158a58804b2c9c5228025164e222c0c48b27155600f405d888b0652082c100811901aa2b6c52686c704960914124890908022ccc1588a51107214ec3f183db0e6a1fec4a388d9165616ac1748a5283130624116890515b608020c4c88b07a2293459481e90a120984592402594ba222c10c89050c1200943648471174a145a012ca41111602ec0128a251666295428a8b2507b6000401e80bb01fe062452b4a5d965207a429f8516905f2cd452e8b2914be1b245c28b27155620bc0fe81471649297e52e8b2904c6142252ecb3514ba1b1c5934a5d966a234c5558b268e132aec3844a5b87a2293252ccb2b094220e438b4a5782320354591824b048a0924231883914a129560f987ea944b2884592421994522cca012c32b045a089c4bf8905144a035457380250a2e08640814a538256108a528c4250e2e04ac254869e913707a444d4a4d9556290a100cb2903d2098c29f8200948b02ec06b4a438d8e26e2520c471174a145a51dca1f063d28ce445870e94570fc41f983188fcb1f8c3f283f1063128a65738adb0a2a0f9459a4a25920a1fac46a4a238bde19e2510c04d0b91287e0cb818d0d86238205ac0b5164103fe07f8b59020119f633e87c8943b1fd45954a0f816205944654a0d941a0d3459f4959941e1aec59745c392b22d6c2e14a1b81fe2d6c081496f9da216c64b78ee30b610c361868e788d630b444fc86b0943335742f48d5e942f35740ef8d5e942b014c2d741ff83fe2ca2509cb2b10160c2449b8b2c94230f2c02689670b5d1bf66ae8d5f0d5e1bf2507cec9075e3b2a425cec11096133a1a6ce79069a39ea506ce7b1cf20d2c596434d869a2cb23c5c78b0981282e59888a70e1d282640383b48bc31fdc2f04a0780a603ea502c05316492726592817b1391280e31486270ba926663498999145914be2978b26827f114c09f84429403279c18f88070e1d256613180fe8233256459041159072045408c862e93ff051419149fd9d9222b476549fb9652366435f8da31b7111ee5908cb508f5210e3ca82a31085191e3238b2493f3251c59549eb87a2201c3a449e9887e04c422346dd964e1c9426a45439f2a150c7c945759652181c36e857493cf2284452831e8cf32294303845c8cef19dc33c49e386ce278614982cf116527760198300807f042c086803f0a51276e598862513a92256249889493af032406586b50a511a866df86a11b32368a11fc23f16ce08da0f5c1e903d617aa4eacb311146259c37649d396620f2c45186ec8b472cc444b85a288df0c64202872c88c3118459f44699e823d0c234846e93a336bc3a08db0931315344c4465f892a2caa095c12b0cbe2c8a4e7c0af01620c624dacaab1369273676a8f4b1dce3ce426789cb85463ca24e4c4c307f5271e25e843e938b12f422349c38c52189c18f49c1965e0a744db49bf81f22d9407d49bd811e23fa408c17710210e661df8947073126ee0eb883893732b6c55049b7965e0e745af8396936b2cbc4da829f166526d659783bd073926ce3b7869a9363014c2cf49af877e1cca4c8cb25132226b65968b250096130c19980650b2d012602485b6810b021459049ab8d9e2aac55049a98db22b6455049a78d9e2c9a4d2cb2b16660a7c31c49a38f861d224cec0f1064d264e59281bf16b20702315c62b130e25624c8c0530bcd263e1df89470729263618f854d0f861fc43a4498b84da0fea4c4cad71541261e0848b20930b2c8c09581a693070a4c18c498181fa01cc07c412b82562cca10ac739042a0b0c193497f8c3e20624becb350a8e228c28946c98d92)) (q (ReplayFast.packedGroup 6 0x171e5378a830b8d194e537865292e329bc5418970893f29bc541849e876729bc1d945d39506174a2c9ca8314de164a3d2ca830f49002e541800b1b02365a140ca8705011676543859c954f2a1474c4a9f950635fa54eca831af92a6e5428e9a95332cd43af8b8708e120de3928836952f049c1f0415d8846057438a448995062a145378e650911249e543879d124d2a4e5418a6f0ca6174c42b849e8f031e04232428d96560c8c26b828d060d2a3625381a2817b02f4191492d8ede1b04407406185aa24b201ac03500c2172a031c09300c627fa545cb2b094e0bfa544cb35112e1cba543cf930ece3e52542ce8f1662229c74846a19b521a824d8c9b116590fbe2928b350a5e0fbc5f9851284271cac1098b2882d305a459247ed824e1fb2541cd730d9235d23a2cb291b36369c3a245519cf2154473d4a5b966a296c28843c387862caa540c061064529fe4e58f3893bb0ef44ee4a79877a29e253ec7830cb129ee599829f0a4a1c5a184c29f061129e601c830a94ef36bc1078db094eb1fa409481a6890f29bc66288f3090d29ce4818be712011d2618f89e70e9129c659684c305a20cba23dc47b14df327c05a8ca08c9f363c6d1864e81c3038437b4a6d935a39c2532c52507d616945c3875e94bb0e2c42147f98fe61fe418f4a5b9746145a366c6cb0d9a0c7a2e7cb2f128e173a52acb3306460a742bd4a0f9642042444049d780c622024e3c4651b723732054c0a9064526664cc85ea9373049c211407f872a01fc1ce446588aa119232cc4550cb1120622a84808f5b11543d6440b88aa102a21ac4550869122622a848893332f1c2bc493d877a2cba496c3ed092a123211bc261046d148e29185728da715a43694881964200dc3eb486b914626e2225c147089515b659a88970ad9217e0298850908f2cd4422c8a30bd5209e6de86a10d7e21aa369c93d16ce2112353cd5d0d6e357a327cdbb1b061df206ece791cf6037444e44f18d4e2ebc352412b82562c9a254c005064d092e06480cb0601089e29b88cb0c0215520fccb3307621254053c0a70e2d047e047871a81ef051c4e340eb96421b4c595864f15ae2654596822716522cc427e84f10a1e14144538367165e03ac08d811f000203dc05a8b2504da2c9c4d588271276211c42f820b1012188c0fc825111ee134c52a84a9014e1a0c4eb824b09ad20ee0458a1a81ef193c56b8995166213f42878505114e0d9c59780f70236047c0008b25165a014c5938b31104e202452d48278a16096c55046d396422cc445387f506ce2cbc4a387350796168c3278995165a03dc08d8001164a014c19788650986293459186111332270a327c22701ee047c5948b2d14b22c922c0cb311012297219ccb2d06722d6c19a45438292192212dc6d30daa0c7a113cb310a1e13c428288a706ce03ac07b811b023e00045328a6d164e089c3278b31164e089c56d8b2f141e268475a8581138633146c18b270d7e2cc405a86c70f723cc45978e910a861aec74f8edd04b6251c39a83cb04d22c92327c70f079609a459244f59cf218b473d4269965a1324029832e84b72c844798cb51cca2cb46e28c9f166616547908d731656393c36b84f5104e00ec253826904b61c5c1828301089e0f1449b44f588aa36641d9879f07aa35fc6c88da71b7a374424089ad1ce23a1c74d8ead1d823b541c589cb1e723d2c3d287a9081612b43da85b30f7619f43e88d35110224e46be877d1b1e1e0c4fd86591b9a1e1423287871cae1e24736878b1d061e3c74c8ea91d7a3b442d88f251e6a3d1c330864f0a4e20ea113cadb0d8e1ee45978a0f10121fd41e886070ff6089c498892d14a20af427a842d07ba1eba2c0c6230c3e16041e88aa094db0d9c5978aab164d12a65998423076212a43e44a6b8cd21922534cb310fea168a50ec4a9094e28745174a65966213f42878505114e0d9c59780f7023e2cb4593850b164a297c52c4a618c4e0ed252fc6c70f71297659886230f5511d643284751469296e596870f079613241974a59899215c252bc52f0a4a1bc252ac4a9166511566ed82511bb10f561ea8d4b1aa509f67a084551e85094e129827d063d04d64a383bf073204d41ca48dd9656125414a83008ae314fc2b8417382e62372529c9cf07b11ca60e681c9167d1bd65a08729156a1bd2528c8ff17c62402526ca37178628b2522cb2715561b1c26a4a41806a01840dd4a3387b628ac1f049f59a6e196c5918d671ad2073c6a4864c8b8b27d4798423b8b8a08ea512cae10011288e3c980e10e91288613582610e3922a6454855887bf0f7c1fd4a1f912e2cc2465c537064e1ef448447ab9662228c4b3870e8f4f1eac3d38daf1b62369c6cd8b8b1b311f2e51585250a291f264048a2e8c4307a449d461d8c3a18841e842c591962c8c194872d063e00f416245bb8b762c9a269ca5116650a8e26982a28917134c3e4446588ca122a219c4331ad50f561ea8d6c85470a8c3e544af85463caa256c4ad10a612bc7304a01895a39724d6c4ad1cb5133e77484ce8ecf2b9c2a38b2884a31d9c1288b208ecf2c8c3b38b268fff280459846d18da21a3c3ae87fe8bcf26b42f34a13964204244e780d692ff222c2f7897e941f223c52649b58a5e26d24bec53f12f9237605888dc92af05dc4ab47df87ce22da3eec6cd0bde1f7216bc2d70fbd) (ReplayFast.packedGroup 6 0x15062a085370e7d2da60bf8b689733028c05589928e6f1cdc5954b9582920fea333c26b0ccd1ab6356866e97272cc44a387f50c2d2e3e594826d16e12e3643d885715b12a6e1898a9b09ad2e2e09e8444970f04f45c2c1d50bf52e0609e81c48beb17d431d47198e321c6c5e48b2896ff18b41ae48fb862639e447d4b7b85620cba1bfc37f063d2dd630288fe96e70ac419a4b71965214fc0a381fa92bf2ca429f895e893b1274331487b8cb621ec54e4b118a9a268a543c0a1162104ce0998a8686770ac447f4133824604cc19d483b820e20ea58fc839163d2db609181330661199609e84530885192e332864a96d7048c099833896d305dc18c44b19b0636342588b2696cf144c5f9848296cb36e424046e7876a1b9a589cb2915ca2c4a3bfcd4b0efd04164bc8b3f04be0412402c80516512d8e5908cb5090d2d8600d8019003a06aa5adce870f6d2d6653e86bf164d2d5e593877f0d7e29f250fc569143e2cd25aac005106d2d4e06e835109e927ee6c689fa8f1f06e43c74ae78c12241223bcb2d1cca1b5c5734281850211da5a8c7f514612d3e312873c969b0f6c5764b4b8a5e2aac54c4ae98f022ba42324b49890212b2267ced1099d2bb60598aec95d72804738477995d613d20f7c1ef0ef1148e12785229053244c414428985120c9a2d6cbb70b592d1e36088370a3512c635487c6890b12142584b4593f62b0a5a1cba508e12bb6123816315d92cf61d9864c96773a1c54f478f9e4e3cd47a687950a4e12143c784b096733c9c79a8f4d0f2a149c14084770f1f167432a8f471e92165478f878e966f393458e4af195e22cca58fc2b10c1523ee47d8ad2963b19745538e650f092c6e19689c28a6707bc2994af5820e042c0848af48b9f251c2e7873f97661cfa58cc24d10712a6e04589be94a72cc44b386250c3114ce594826d0a6513a640884e9063128ce00b80131465288e009801514a527ae3f8819b14451eb60ca819913d512b63d684ac8817102c25647b18f5a1ec224cc40b0f610a061408498890b0a0424247b795361eda58bca9b1d5d2a7e54d8eac886710cc54f43d587aa2a7a240cdd309012a766b48a9c89a72bbc26947cb8f962cd24eec9dd165529965328b3495ab2cb41e58053066518ae3158b2091770f8c0b38497117513b620084ec85bf202c16f489991322b523f6c3f30fd900b6058802c88eb22e423a495792ae2c92216c2b10859094e1058252960b00dc08481cb008e01aa32ccb050cb111b6235846d0a511fe62ea87f8956f28ac55b442188422cca58ac1310a512af64bc8abd167d01260848048962719a44d9cb290c1226ca153c2a70e752c4629480fc9057181c4154b0f82ca058418c497192e21962586c1fb00ea080a579cdb90f011f1e579864e8c1f3ad43e344658c1e1192585cb31128e259c30c4ab78a4a136c54c46c3965219a4361871a866f2cb426b8323054e0cda39ec967156d18fe6d78db10c7e1cf20ffcb330a4a136c0ff47f98ff22abc18f4b0994562a62583c5d30d5117fe0db85fe8de73a7c3794b059b0625c2581cb311603251c3fa873495ff2cc44b388e50c3112fe3ca8655097d0a8641b871a83530a845a041a783522d4c0d349f593ea2a72553ce85154d2bf6590803b048e034a57dcb3507a215ba41ec9cb10792bc641c8af095f310041f2856e95eb043457a4af78c4e231a57acb3307ca10242bd4af395d236e2578c40915df2ccc38b8b6f08492bb613282428dcf175437346f58dea2c9a575c35301b92ba635f8d9a8e2b1c5432c4a6f847e155c05c83da841f083c53747ed82c21fb207cc26d01f11bce37985b0834b07240d24783895e3ce238ac6e50f05108638a8ba308411f367278b2b165a399436b878684e709cc3e64acd9a6e2c8c5928d4b039e2b32573ce6d15a529a659889c314d12b8659889470fea1cca546cb2300762a3208bc11702292b766e8848095b3359c54e4299867a0a6256ac5ef0c052b4e7418aa695a326bc1804acd8c9a174a565c3cb0c2d202e4058b308c071b1430142cd867a0b323e3c7d11d821f1a4e6c5d31b1d1b962e9877c8b3b1b942ce43499cf20d2473d492b92562a9a15bc2b715411f1e4e687c6924f272c7c0892695933aa4562cf251d7a25ba561cdcd08c9249e79c8f4b0f2a249a560cb3504b615b243ac875154d069612681a485af013405882d6957f022c08385bc957b097c07e47ed83da1fb255dc6570a352ae65558a5e805b00cc0164ab7928e1fd44a04ab595762ad45a047dd8c0a1f72559c6d71c992ac64ca8ad713551e1e3c28786955f1e4c4d14aad84920f142b94aa98d861b1418f45ff835a14dc2ff85b88adf2cd4555856e950f14a42db42139b5e084c6d8473d8e7a2d0249fc913127d2a165668b4095070cb446348759cca2cb45958e4f0dae21d2537c213064512fe29386e5097d24ae7328b2d1cb239b4495497592ea00222bcc5470a7e15e2436c9671281214e1a883268f37289c2414521800620da21ac4350f0d130659a851f0a6a1d7a25fc2810b3a21b222ac79b0b39102628f8521167d06e65428a6f1506115426088530372102425f8ee08fab2a1c3ea4939950629bc49c483d950e20f23e3ca870f8d1e1e54287868c1f29bc541860e8f6f2a143db45b3950a16ca1b2ca6f06c910d65378a8308691dfe5378a830efd)))) (q (q (ReplayFast.packedGroup 6 0x29a62948afc846b08d459a4a4f964a130c029873e943f2e5c1984133878204ca4c3c58312e32fc451740e19662231c070460d848e1832442c3190afa0e0e4b1838287332cc43fa87311642020c1cc47f9964a058c3fc487d8f3e2c946a58d531719209e6c687451b52209a43bcb01166120b60388077072d204e0ea8b248f8f0c7c47288128f372c8442787d68f330a5c5994793853e0e7a2c9c47b0f3e354c56c8d8f0b261f1c59341a5834a2c8a39bc08f12091a662e38ae88cbf366c4b840f9811a03e20d3c1a71645194e14e87e88c7b331447986528b4724b40b18b228aff259c57345779aba357c59288850be912d659a86d90969151e36c85ea89c72cd4451863c894b014c13289d301f9101e59a8ad7108d04de0ee863a8267129443b40f7856210fa051cb31164e028c20083f50dc1028e07b8b3105a22cac59084c311160d2c39783cb00a6138c07b82d116562cc4445834b00a6251c4058733016a1cbc4b2895d0796028c59384d116421d743608ae50afe101c28d86570ca2270c4288a150f261f0c047810f026e240c10a8a4f0d3204cc33744e3965209b44df808d0e7e1bfa099c7690e95028e07b8b3105a22cac5938b211016130c2bb85a3112e1b3c55580b50c4a1cbc1e58b3300a6197c07b82db05a22cac40585770b4602d45988b271642225c39783cb0c4a028c594805309862ccc36784d10eba04cc4ae89650afe101c28d812b142a261c08385470c5e199427184248cbf2a243b3866514d209b42e18b288aef2cd45998b2701ee0b6c1688b2b1662251c40585770e6602d4590872f07961bdc0518b290d82014c26884c312ba25942bf84070ea2217c50a808f0a8e14c433244078e4621f4203457f8d821d7459589470e6e1e4c3cc89c30ca22d1c28d85a90e46293c416457791162cc20a5c529029615be09883308a8f041c294834f05560cc2051c0530986051c2db804904da1a1429f89e9020e26fc0518322846b14fc2bf40f78cbe2cd459380f70802223c2b740f78cbe2cd459380f7111e1b2a07bc65f166a2c9c55586cf166604cc261854702f608d42a3865f166a2c9c59984c316421e6c5938547125a2ccc32f8b27166a223c1c8876702f6130c5948261028e03dc2bb82ad00960144430867a8f37014c13289d3111e0e443b38665016629a211acb2b092a123411a8a1f0a260894598879b0ece1ccc060866516420efc1e5868309ae24743d5885e94d3260407e81090a52187631785e3855611222a3cb21016a2c9c32f8b351666130c5348b29028e223c1c885470ec219944f482ad0bc6197c59a8b27111e18742b745e380a614a42de808d16d2178a534c65f166a2c9c5558a690b85028e0468b6901452b167558ac494d3197c4478b34913b03f40968528869f0d3c44e486d911621b232fc65f1641119e233846b12f1197e32f8b2b1666125426183eb02f615a424649f98a520c8c0438a1a8cbf02cc32f805313f205ec4288a1501c6041c2f34a3381461094052809f038927e659883cb11162e4a053c0a7084504b609689b0814702ac05181c4938b1534535493f90e6154a32fc56916622ccc1f584c302f6197a199c333025b04b419748cb85620cba443c26b17291cb6058872c8cbf222c2468b4f0cbd21fe5908825137d218e09d8b84907f189449645018a0207ea414c2ad0ec1124624883410d0520961e580c08ff704ec19147f98e5207023fbc7e90389099e0b9831884b30964133477b904a2caa39fc26d0df51cbe598880b05a227e430b45a19222168209bcae5127d04ce0998b35026e2cc444b880b05a22cac4a3861707961bdc2d180b516422ccc1f18b270d9e2aac36585c3165225f40a3826d009220ec31789c48dc32cd4367856c8d972cd43678aab16cd1ac641c84448bc72b6c2f1826d1651170e59a86d90b8504de09b8b208beb0754191413782662cd4447813715ae0e4459345cf8d5e1a9c465447380960cca09bc133166a223c09b84010ade2c9a09bc1370b9e09b40298133166a2cc4239888f09862c9c3678aab0ade0e444be87611666199454d8ad50bea18a431383d08beb1e6c06045cf82662cd4598888f0c4a259c0608b27166a1b3c555879a8b43243429b85a90be90e4659a86cf0e5d04e60e88b3e824704e409183908a83242c19344739662130c099828f1656251c525847300a62cd444787f50b421b7c37083d10e9215045bd45a1966a16844cf89a114d116862b68b268a830f2c30b447396561fdc2394391828e111209bc13316622cd45948adb0db22a245934125824a04dc5194133898604cc598888b05a22cac4a3880b0c2e0f2c4b3805316da2c8435880b502f60994543438f8b2a3d1a099c13307d62cca099c56902650e36136857686fb189c3fd434b9662259c31286ec8267130c5998133172205ec24642d99e62165444341338d1e2ccc59884c31656292c4a3888b103e2c9c14787f50b42218c385873900a61dec59081330256195c3288541071e0df41c6829d07221ccc30b80b50c4e270c1e58ad501ae1fe45bd834f0696042c08385290cca1eb431784c10a761b2a099c88b169e2c9c26887f50986292c3ae828f0d4a0b64099837d0b9e24442b5854b172504ce029894711162c9c14787330c2e02d41e58ad510fe2d1c5948b4b026620a441f46cb912a10a21ffc6cb07fd) (q (ReplayFast.packedGroup 6 0x26841e8858d1031120e297852509051e0659583bd00761f9a295c49509861232153cb2f0a560eac1c9429185220a9a072c9391b061df423d887b09622c9c3c080e504262744002857687ff0ffc59346ad8ad61ab220bc76b082d127659481470cf5117e20d830088b32c9424e868f164500fe01f845908be25e20c3c1bb030e0fea121c24904850fb6599897b16561254019808307d92a061098a80871b2c940bf804d07192f1e754877915a5178659888e50bc21cc2422cb35088e1d9c42246158c2a10c45e2c0210f8d2f0e05a870e951b04ac3288a8c96bb2ccc1f2883908512a0635f89d11652000c53b83229323264459646f1932e1bc23ccc7f5177d0e0e0558a8083871e6459840b9817200cc1c141c1964a07045ae81c2977f1a3c4b84b478c122b945a34bbd977a118c044880912e12ef64cb8807146d022623185d5146901ce039808903f9214e35788530aed131e59284c7028e2902560c3db0a3927ee4038809158125ae51786eb92d60f421afc35f0d1e2c94130824080f301e4375830288db11b44bc48bb83d22c9c6c189fa8ae709242b947f98e02000c42040a9815204f41914799911621da331c76715b61442323c08f11b104ce59a83db0b49048e0918b291666198c597813302e22efc45d880b092e0f8c05a8b310c4a2c841238a0f08622c841238a0f1662007c5de44318c2a2b9a0b8c52f0a4a170a099c663165e2ccc5df88bb092e0f8c25e80b502e2006400f80211662228c4538b21166a16fc26082650f8e091c09981070a4a14ec1db87d7004e1d543cc87f908621c5a0b8c663165e2ccc0b883e3097a02d41328b3111462c8459a82470a4a283c3238ae68cc7048c5948b33092e2efc593821907c62c8457681f103e6198c5964bbf966215a459a88a3166218a43138569166a048c59483d112952ef601081070f8e216450a8b2c8eab2cd41ed851682472ef43aa817104c22efc0f48b310c4a18a431380b516662c845e08b35092e0f8c1e884830a5e184c0914bbf977a09843aa80b502e22cc43128b2117822ccc24b83e317862cc459386290c4e2efc59a83d10dc12f0e597861502472c8425e812306462d2c5964bc18396011c084803700b201aa5dfc0b50ad21f845904bbd96662ef45df81f303e215a424b83eb165a198e37f8662977f2ef42b48aed16412ef65de8b308e3f2ca43348a6b0dd21c7a5dec7550c4e2cd4314854d080d18ce59982970c652eee14e83cd07252e6e59a852507ca08d209fc53f07ca04fa2dac5b5064517064b185c09707028c24e8b2287db0fb44d248b395ae22cc5e385ea96870ef42a74b118292272228bcb351686145a580cb3307ca2b9e59983230c5e2e6a558c52516651a6e0a481470d352abe591868d0d3d2a6e1e8834493d7028c59149c584da014c0e247fb9666125c30a47c7964214a45808322824700840a3812313d225f42978ae6838f2c8c09481c7034d10ce2198d5d07aa0f5c69b8d351706357a1b5cb351662228c1b542b988a60ae22d0c5a116451a663fd8b248b2717843e344658d322c9a18ac3151535039624f846481bf037c072449f893e164a1c1c0110705232e0c689c48f23127c3c8477b8ef62c8a448c19916211cf6445873c871b0e34592449185a2124239fc73f1649218e4318b24824b003c092449d85a21272291c3c10a4520ae448882a8de322345574519911e2ac2288cb350a321442241cb350de22fa424141ef86d207ba145c2cf051504ce12781328b5b2ca42d6871e915f0f2c465417385ba05ca3eec8910fb906560ca89ea8f5b22bc3d6484190823b22459c8b316692ee600e80190aed2056011801f0aed0476531881481e703cc08e843e907b2ccc790883c856f19d415b407d9642041c03e811883430684591405f892a017a0dec1bd165d151e2a38b34976f0d4c38040a98382015c0544bb595ae24225bbc28f15dd2c662248b7708890ae659084510a520ae41278b18976715a41f5881e97631adc31d4baf813201dc0fe4b9b853a2bba420cecb12b22102440c16716450e265a98786837b0a4c1ca4117964a09940de4115870a0e2438b4113822a045c089862e857322043e7862e81df0ae415d870281d300f434f40e5820e03a407780ed01ca2e6a5d6c1070f9d04de0e5813697570a5c2124b4f91162d3a088c25f022209e23fdc5d70382012c3fd4207813201dc1034ba980720bfa02bc1c100ae0fea4b8c97114612e9e4438b7996f206ea50fcb2d0992014c50f82688807100c18c41ef810207ba5d1c31912c601440e2430996561254184428b855a0a2a5cfc7eb10cf0aac52c480596521c8c3608804868b1a3c43341b3835a06cc3168344973b040c07e808f07962b6c45188fe973702842a986f90645178e294803f0bc52e56016831896d72cac5968b6b067a1a0a30ec61d06452e4e5998323053615ea5c6c03900d51e462c98ac2871f16743c8838f0ca92e16599829507612dee14b882c937b26f40814b679da616c2409c81306451e8e01e80d68b5702143d185aa969709b441d45fb96660a7c0fc409f813e02942fd4b4792ce15622f2c2970845019603285e486732dac4db8145025e0ce24c9cb250fd20c8c09e89929603020c08c498d91462632133c6ff04cd2bf6050832295d32ccc24b89b993722cca573cb33092e15ea544c07f0c71) (ReplayFast.packedGroup 6 0x189c31488c713861e6444887c316562dac1478683014e135c2948b4b165209945ce41a3945a2bdc598418d8a5e295c5ea8b2e8303202c2be83451655056e5928053132a004c0c68197065a1b7c349815b10ca060451788b90346146459341a3965e2ac459981ad16660cb459888650d26014c2be8b2b0f322c8c1138b230052009c132824707be150c0d141ad835a2ccc1968879044d06b65918a9b035a053c5af808314562692113c319145617940c3c12b14d61924594814904da061a0dbcb590cbd06b65978a9b0cfe053c26d418183020f9459941819016047c0ad8b2515ae02d459887f51262060428c8b2683032ccc4ca86df1662228c550852f0d26066c0cb818d165e1e045918b27140e23840a489ef165223fc5a5826d011e17e4409415b8d26066c0cb818d132a004c56b86e7145a28d440588b91666056c515814f165e1464593415b932a1b7c5958b3111462a8429788b910160cb45998b270a3219cc2158b2f08320ef44ee84db1511053e595829f13b9047e3128b308027004c59840f980a603e200ac1b7035a089a009c013165e223c56b832b0c5215344d58b2680272c9c38f850716622cb456b88a303de2ca436c8ab1132a26a43148b430a9e2d3419580b516660fac08f83cb166207bc5948b3307d6265445189a9154a2a8c28c8b2d15620204006801309b61f0c448828f072a0e5c1e0814f077a2cac0ad8015001a0f6a0adc3d90a3a023c0ad8bf512062c941ab89c9079a130c0298181157a09c4543411f876a270c33488cb081e1ba408f471f83de2ca400680131686153c5a689950102136c1958ad7016a2fdc0478a230a1a13cc5938519166218a445189a9165a103c4e18891051e1c7c1ca4bf7966207bc1958ad711520ed459486d9132a228c4e189a90cd2232c38d86e9164d1c7e1df8616881f2ccc59486d9132a1a4c46589550e3e04ac591826b092e286c59284230852041c0b3829d0706103a2a7c9950102003400984db06562b5c59888a30fea231c59586df077a2a842a78b26969b2d3428c8b26969b003400984db132a0204558867f16462c9400a8507001a2d325a1c62516611b8e59783bd072a0a7c599467f965e0d145958b33077a19fa361ca3f0dc5141e2b489950a0a141c1958ad7016a2c9c3678519165e0f640408b31011e18a44518aa103de2a8c55286b516862caa35acb2916621fd408e8bf50c2e15644a2831f076a1c7c35a86c297eb2ca44b2895d0a9620163b488048ca72c8c599812702c226e432981a6871f2ccc7908f2511261e54293838f05012fce12f82711129263e59587030db60a3c4c74bab97562cca020c3230a5201042db474b8ec61d2a4bfc25b12fd098e0598263107527ee51389fa96f302cc0244913964a077442d488d964a13240a3898b04da014c5bc485b964a09b442d45d1911a1742448c19b0b1a2242417c03d00761a7a3adcb21139e14a4041882e8c3718244b388fe8bc31b043ad85e08be317c439389130c352a9e0e78b248f0b0e2c41e44c5954e39943c24377878a093c1bb44578792131422b48138ab605243288b2b0eba2c940298519165e2ccc1de8781053e2a244a788b908ea1a9419c881303752b0659085070a1e13fc28684f3101607cc5fa8b2b17e62b0405c8b2497eb1fd45984bf38a1e2cac1458b32927b24c447f41bd810a17bc49e81bc97e3114c26b498b964a014c264898a97df0ab452c4bed8bba000c4564beb87aa11ec3cf4be985a205ec2954be580a6165a531c2510eba08f251ecb33053e12541f180a70af6135c53c49c994c628f451c4587964a014c4e444bb84c612ec1e485450b0d0e4659a888f07212ace7328b2d0f661ed455989ac8a031d9c56d850097c7209c56e4be19b06209a2f5c76709f217aa11bc963046d2ede3e187488ee72edc4204131964a1a142b881310ee52f7e08d80e7131d2f76155845116312f6e598885902311ece3d98e651ce12f6602984c3065d2f5e23d864c802f051c588400f801e005c1ed440f881e10640d3439b965e020c1d183b70735262e5928147131522ee6e288bb15850bc645d848085cb0bc416482e516811ad63b8872281a70084011801d16661494580407981a61ad403c489b87ca226a5eacad7111e2a8202fc05f16552f4e3a8870e97a3149459a8b270d8e26542414bcf8fea231c5968b2b065a204418c491785a2245a5bacda71b7922c659887310c3222944634759966a07a428845e18ed21d622efcb31077a0efc59586190bbe22c42f048538d4e214a20bc75b082d24ce3b388fe916702cc59047c58096072c0e247739652051c02b895f16e201d4054465591662cd22cece65140239c43d989330b662a7c76087c50cfa1f4476a838b13963ce47a587950a4e12142ce86551e8e3cd479285b11da21dcc75e4b1196ea2c92502ca0516212f36304896705792f2e592805317932c940a18b7589920fea07bc0f7120d16d64528b748a232cd429f851088e72cb426b84c908e616d253bc7e917450db62668456812f025c1b649d1965a399406e87b480ab015443283fa92eb28b443283fa8ee7395c4e847318e622f9c39944659b0611923a3cadf0ee6299c4ba420586b21d1c10243df90ca0f7a4e8c4771d511aae53b86ab13a1150e095854292f702cc590479994961e6248bc495122d20660eb8b3e8fcf))) (q (q (ReplayFast.packedGroup 6 0xf544fa831b159a0f0c2588b4888172cc42058b250832058c0fc8b3504de393c312841f03d209844968a4b0d1e1fd445987e10ad2160c4c3834510ca1004098441f881620fc594440b996a11ec3cf83d510fa107c20583c2883f32d423d879f07aa21f418d8b49081612c220cccb508f61e7c1ea8d3510f60c6c20c8cc511e624e41e184b1169110764b389e71281106623d879f07aa34d443d8d9306362c8c6a5864d08322c8c41f8b3088332ca46cd87451692193c2e982131b72368c6c18d8c8817352c5928cc511e62a4a0fcc4191b8a352c21981f90816360c56e8d91104e11ec43e4419964a09bc727847b10fa10646a589db198a23cc65a8a928833352c219831b078612c45a443ed8f4e0fb2207cbeb1b8a0c6c6c9840b15ba360c413440395ba102a1f6cbe308150f6652583d38fea28ba1e6c3b30f3d0f0e6c98d8f0d410ec65948d990d7e2dd2109c21317721a9c3554397855a0cd21b6c6c1032e1a2432888ca865f0a6c341431b8016364c3d342a9932a12d2137c47b0f3e0f540058d831b221e9c3d8887d104d089e56a81c283f3002c3d38d831b2106de0518880832b1ca40d34121828604820a8c6590f99053e2e381b6825b3c843df867d109620f208fc113164a2ca41378147098e01cc31740d589e22c8a027cb210cda0f0c06a401380262c82019cb2504d605245d340139666004c3128b308027004c08f8569165a0fac01980b5009e2c940a78b2f1662189c314854d025a1b7c451852509862ecc591868f00a62b5c0a8811f00262cb4019804f164a2ecc5918b310c4e18a42a6812d0ca22c9a0a8c8cb0c922ca40a4826d169606ec1fd815116d203ac1578339029614a41c180a5084906363198266809f013c59841698c4e270c46389a282a3053c5b48297165d04b631489c3176e189c463404f8c52202c37f8891163500ce598828f023e0fac596801315ae189c31488a30a9a00cc027818d00021f0c3f888a9032a023c5978525035a2c8c0968b25165a0fac5b4828f165e1494261812b084a108c5cc849302a22c9459684c3016a11f4596805302d20f2423685c8825b2c9c3ae812d0c2e206c347869e831b2cb408f8b25009e00cc31386290a9a0fac2b4801315ae02d44e18591065a063437f8bb3029e2c8c347822703f21944593422791462cb4196812d0dfe2ecc591868f14961a8c596832d0dfe2ecc5918651164d082e157814a83f32cb419686ff164a130c02988cb0c922ca40a4826d1696244c1fd886306462da40758338825b203440e8616809f047c5968013009e1bfc08f8b2d164a05dc1328b2500a62f22027c1f9009e24c449483cb0066189c314854d051e047c1f58b2d0ad2004c05a8b251766014c261814f0b3e04b45918b2f0d1e292c2928227000203ac4e18591136e192c1054227964a130c0298b6904ca2a1a105c9210bba18b42d486da83f30f2c08f8b2d00262b5c05a81f907961f0c59688a315ae240c04780b5164a014c42841f993860cb437f820b056207e4592420b9146240c0478b2d07962c94029885083f32f6459641ad95d2099a0b4c101162a0cba027c3cb023e0fac5968569002605a4000804f164905a608f83eb165a15a422c82d10c4e18a42a6828f15ae02d44e18591031a0ec40fc812b11962c945948053098609b444e404f85a22da429540338c4e18a42a688a3051e047c1f58b2d0ad2004c56b80b51656125416884590d060d0c19e80330796089c0c6820b076207e409583230a5205a400087c31206023c080804f06360c6404e848c82d3270c465836c80670aa45968b2b051e047c16884950d060d0c4518013077e24a41808033035a0a3c595849507d622f4597852502d106b65da82b10f86270c19681ac85532cb4595828f023e0b4424a8683067a0d0c1f5856908b2228c314862700262b5c1cb820b0b220aa430b439795ae228c46b8b2b0c4e18a42a6828f07d62ed42aa87c3138616440c6841f076207e43d7812b06460f4c465835108390db65928b4b1651089e3678b2684172cac24a854d051e0fac4c4818d118a2cbc1de8168835b0c64075840282d32cbc59581f914f60fb4456839282b714a40a5414f903e27aa08fc11f1659052e07e83cb1379047e598815b0296082c2c6814f164605a43a78753164a047c0098ad7016a189c50489c3035a1f0c3d6828f00022ccc4ca8aa10a5e2c8c46d8b2707ca2bbc1138b2300a60db442c83c9078e0ae21b6c4c9029a2e64543852904da03fc44f808f17da240a113c9b70a0a13f40d1822716662c8c42c83c70571089e2878995154214bc591828f15de2c9c59984c91732034c4ca8aa1154a2a8c0298a870a5209b407f808f03ee1ad454b8b95165506b65978519164d068e13883c906d9052e4ca811f02b6068c432814f164a004c56b80b50296056c57b8b30829728bc59889c300021f0c3d68b2311722ccc0d6814b0a061434576414b851e228c02989b915de029c18c88790afa2cac40d86170796052c50a41ad932a269c0c6414f8d1e056c4ca814f117228bc57b8b30829f053c3678b26829f2ccc4ca815b0d1e068c56b818d1666265400981ad07e628ac0c08b310f32053c5978519164d06b6432815b164a014c4ca8013035a202c1a28b2b166215f44e187c30f5a0a3c21182650d0106b60ad811f164a2cc44328053016a) (ReplayFast.packedGroup 6 0x208c5954317862e1922434cbb7063d1ece2ea87b28baf175c47041818dfe06023a7cb8716491a264348b2e802f005c59245618d122c8a2a6c74f1649126e1f189168927158424942dd8aba126a0c2c2dd030910a62148b32817314ac2a6400d801a02e240cc819165914ae23d852a86770cec22345c3966a223c1c88af90ece21ea109ccc51a6a0ecc5918cb516c6084a2c6c58d0b85208e52588229273292c3ae893884bb051c221844f099212dc19f834304ba1272096cf8116521afc6cc800b0f52153c1d887b10f6a16cc0968b3b14da16c46c18d8c91230424023814a90f7132443d4431912227020c8c993032210c24dcccb51b06148a4d6c36515b126ae1be88c6935300fc26485e3027a110a1fec3fd17dd0cee3b3833b1631269e0b3826d17811f862b487e09347130c20f8735016a0f2c07c86ff12ed266631280b51075115e29d827108ad260e26b893701060a9a4bbc3cb113923860df8553029209ac46c417f80a605fc16e872c8a6717a40e0438d871a14ca419cb230b5220ca1c4c8f3198a34d45918523091229f435783888a67293c0f7880482c3014c594826d02c207b659481470a6505865cf8b29100a051c29f84c902c207b43fb48058fd62fbc18c47d583de260a3e7cb2904c208cc09841698c52279c0b4450187ce0fa443085008c932014594429b96562c8c253829b0f9d04860f881208b632ca46cc86bf0c9115ce7908b331f023aac7618ed50716272c3ea8f250b62238476840db8102036a249c4930a5a0f042b9484596ca1afc422446796660a7423387168c9f352c32749518fea2cac5f48b2c8f9f29d4191468d8a5e1352039c0730f9d02fe59580af139e0b5405f83008beb0c7c34685a7026e17d431d452391e6331431e865a8937126c291493992a21c22254c6af0d4e12a2065cb231656129c18281c7007624e426b81ab01960c0a354c6a910e9017602e85f092c30d0c58249418d1e29244b8493989ae072c191492f94fa11de72c84768db712bc3e886da882f1b3c20b492d86462d5438d49298032006c06e44a9895215da489cb290d7e36644e68da315e6360c37248e19d6a3af246dce4d166e19742f8416590220cf2016c16500591e06595803b077a0a7c3c08b971515235e59486c10c021c9c355455192f2052a262c9e711ad0d2656984c50aa20d244298b568c1f3e0430747f7961a1fda373cb231a6a1abc37348d78bda0c7a2c8cb070b211f860f488b30fc1232e0f782669027366c40948c5836e13c2240c3cd0cb212040e78b231a6a14ac42248a9927e0c9a44fcb350d9e138a240c9cd09010be617c8a84912f2cbc292805e91230534577488787223a842d98f7f072204b47508b3a91032cd42928b0890fb024c2cc487b8cca187241ecd83104d084e109852b1b4512066cd8da3107a1202434c29f0a4a01fa431c33d10972cbc1de8081103d206657585f88427271c10985908877395c36f4437886e10ec1fd43099d923b2c3b983ad074a206202fcb2f16560a7c1ce830900be01fc4ff4813939a204a36fc5b50dbd21166cd8da316522d942408213107b360c372482b83ba01aa1cecb2f053e14941ce481f965e0a7c29283948ed31dc43b48ab4903b022c083810290370efc39a45f9967624bc2fc48139b461642406c53b0a6a2cfa3f9c8a71661010605880408fe32c8c24b81c68d271a4c51747bf90160f2c38741cb8396012c03547b791662852278c3eb09e11ece18f83b514d500265338adf00111ebe042804e8487157c121424f80760f1412780da8f5b001c33a404d809a1ff23cfc3db047d1df67548eab0f0e3a844a38e4e8ea711045d284448e9f132433f474594ce2892398c0b310d11c7e3c389210ef11bc6590897901661e6a019c71d00661c6a339c8f306ca19cc5b282f11b462bb469a852a89eb13d459586d71659037606e8b2c8bcb01742f246e7967a1b9236fc5f900bb3994736402b80ba00ac0dd46db9e722ce236cc08d00a614a405785bc8d6b2cc431287aa867b02e418c432f912a108a182cb2b067a0cba14dcb2b067a0a6c1824185830a0112246c56907d61232355c71d110e1c6223dc47b153a352c5eb46138c262e4a2c8cd830b222c9a354c6e515e516464e385910d7e366c37246898b522ec233fcb2500a60994050467395b2215c1d9465f92c225144a0465b8dca215c2a145878fd20c8c0ea80d485872c94132858685830b0416187028cb3153c3a2464f97ae1b92166c29b059910a62148b910849193653d80a712ed19266d18b648c67051c342884487670ecc54e8d4b167918b629589cd154e34d21f6c7a507d9100e005854f0f4e0ec42014187830e2c921b2c3cd06c917e67448a9e8be33a2458b45e59d121eda2e9ce87162d171e50087b28b6b2804739459f935a1eca240cdbb090116466dd8ac287ab0f546c8454f87aa364a005c3d50015153649c86a88a8724e43be452b9272363a23dc47b0cb5141e23d879e87670ecc32d449f85a228f2098c1311651119624f8464815302a459244f185a214aa263cbbb165d12d624b8a1c8963225c55c449197ca2c9214cc29916550b4e5d68b2081730b4c05c42a985522cd2090c161024111b64cc8b3488b318042f8443392ce16d220fc731166110663f986f088171244595412582ea04921e1c6c510550c6e205847b0f3e)) (q (ReplayFast.packedGroup 6 0xc00d8bb912521c044e889ad0b6636343dd85b10cfa0fea2d5cb2f01022cc44528be716661d7434787f51496132c029897b07ca149443d862f0ece0e144db89c101ce0c8c33b813d13ce09dc222832d0b0e0c7418c8a1510a200a407181c4861b0214594875d0d821af4598868f0fea292c5968e651d6a28bc1718e4d196a33141e688f31ea63b74750830d00062ee44948701135a04b2186c08516521d743608b2f0d7a2ccc5988b350d1e1fd452584cb165a399475a8a2f05c6393465a83e5198a0f344798f531dba1494750862f06ca3b244e08577064626b409e812d061a11121fdca6d0fa22cec4f74385966618bc042875d0d821af41f28525070a0b9c26989010b5218041938005064608cc33f436596662cbc59a852507ca2ca446a8eb5079a3a841c282e715de3b2c4808d350c020ecc44241359b3233141e68b290d7e002c65a8b330b2a3cc44798f531d423c844758ecb1a9618f41b2862d0a9e20f42d88da30f622acc2d987bb0cfa1f4441182810e661e547a58a7f0716213421d8af31b06148a068c97b165e034409a822505a504d60688b3316622cd434787f51496132c596805312f60f945978525026a0f2c50a88510212038c03182ab0a5208cc050413587f62ccc5988b350d1e1fd452584cb165a014c4bd83e5165e14941588135079628540848062826b2cc4525868f0fea28bc15a82b116661d7459a84cb165a3ad41718e4d196a0f947a98edd165e14943768735138625341968651036a04d45ef82e087f72ccc598875d166a1a3c3fa8a4b09962cb459486c112f628bc1718e4d196a0f947a98edd165e149437687350b9a09542cc813507ba014c43d862f06461d9c09e88ff088a023c18e885087bb000c084862b0bba035c01e828484ab2ca42e68e651d6a366466283cd0d7e002c59a8b3307ca165479888f3165e14947508f21010a1af46c183d507621ec41738ec9138215dc4d68d8d0b622acc53685b30f7619f43e8882305021ccc3ca8f4b14fe0e2c4268b3b09ea28a412a42e796660e144ff85dc85c30b843178b8b06450b8631580e9142506d67328d99198a0f3459486bf00161b0459985951e6223cc3ae8ea11e4202142d586bd0e9a360c17389e30e4e0f5456384a90ef20ec41ee89ad0f6210b46c687b5036a16c42d9870114da0b7e3dd8b3b0cfa21340cfc7d10716249a068cb3312f62cbc59a85250a2e034410f82d281a32ccc5978b350a4a0f9428b82a516621a3c3fa8a4b09962cb4029897b145e0b8c06883cb142a214408480e300da024404a82e100c60ab421c82df00520fea068cb33165e2cd429283e516522354598868f0fea292c2658b2d00a6399475a897b145e0b8c7268cb5198a0f344798f531dba3a8437687350c52189c4a680d116662cbc59a85250a2e39946cc8cc5079a2ca435f800b0eba1b044bd8cb514961a3c3fa8a2f0b2a3cc44798f531d423c8415a831f065a19440cf829d0aee26b42a7883d05e21ec455985b311de2ca47508b2f010a0e143a68ec90e4e2212477c59911da244c5b18d3501ce009a0cfce6516521b0466283cd11e62ccc5978b350a4a1d747508395010a16ac35e874d05ce278c3938ac709521de41ee89ad025a10b40da870081a323fc12a808f09521de450e8851135a04b43178841063a2e2a031c62f0662111409e832300c62702013cb3307ca14941ed802701a2284c0cf861491db10ec72b87c11cda19f43e88823090a1ccc3ca8f4b14fe0e2c42687a91d963af44908bc6910b1de409646ad9d9623b45948ecb0e0223bc3928718885f111409e86ac85c7014c598868f0fea292c2658b3516660f943ae8b2f077a0a7c1ce868913c20b8c52b8a5d16621d7459a868f16660f9452582e3165e0ef41ce868913c2212c292897b085e19dc5148b310fea132c0298b3307ca295c19a82b115aa0a7c2928a4f114a2212217cb310d1e1fd452584cb00a62cd459983e514ae0cd4158875d12f62b544f0829f0a4a0a9446a842f149e134c45285a711092976594853f173604fc13688670d0a1ff443d822f0a5203f4227802f00d629e41e483c703ae1f8a33bc6c1065218a418c880f046619da52bcb33053e14941a182f50c99293e0298b330e6a293c41082b109a62fc419a488596660a7c59887f507ca149452789e704ee0cb44178884949f2ccc39a88ff1042023c2698a1d0c5d28f62d484d285c72ccc5978525077a0a7c1ce868905d60b8c176866b0c9a04ac0848047160a01ac0ee86a4945b00345954a258cc21cca4f5cf2513d5288e59983e50a4a034c0c84a1d8212011c2e44a01965e020c1d785988f47020c08387a3131d27fe00185a90c5e134a356c323075227022d0cb230b42195c35680d49087208c1c58843090927d63e9892693df208c42689ef0501210e421873293df297439949eb9e422ccc48b88930f2a1ccc24289cb8a4e16543e946e98ac20c9a09ccec91d9621041d683a50271163632886e90b1926f63e08ebd0cfa1ea43e8838b0f2e29fc1408f4b0f2a11521b2c365153912be2578f3a8fa7272c3e9491793963cea470cec31dad1f0676087c08f533b0476b400b80161ea23d2c7a50f511e9e00587a68f2f3dfc3cb479d9efe1e7222acf7f08a9208e7c087968eb73e043ce47339f021152163c70f058e1cca22ec08508b90046008875a8c93) (ReplayFast.packedGroup 6 0xa7c0738343007204240358a15026e0f2c02040e789922ccc43d857b0ece0bd41758ad5149d01064108734801f2cd45998b2f001e07a45cd400f998a0f34599800f1656360c1ea8b35165e0ef440f80850636393c2ca8f311ea63b743ae8ea11e422ca46cc83b10d821afc35e8eb5165a1e0436b8d3516c60ecc6c685b11b46167c2d98e6514da2cec3e0867d0fa2208c14087330f2a3d2c53f838b109a1ea43808ebd0d4e1aa4754400f966a2ccc1f28b310d1e2cbc2928a4b0fea132c596800f028e2e6c09f826d1532219c34283fd0ffa08bc41d862f11d2010442d816f07920f1c4dd400f96662cc43478a4b0fea28bc5968053165e2cd4292897b001e0efc20f862901ce041c50a885913ce09ec0b640e796621fd400783bf083e18a45978b5f16662cd43478a4b09962cb45948e651d6a366466283cd0d7e002c4bd8a2f05c6393465a85951e6223cc7a98edd0a4a3a8479080e7067215dc4d6854f107a1ec40da8003003624a408489d1142a16cc42c89e704f61ab409687bb0cfa1f4441182810e661e547a58a7f0716213459d8a6d0b6214ac112896d1a6906d6598868f14961fd45178b2d05c6393466283cd166632d4479875d166a132c0298b2f0a4a039c19c8577135a003c1df841f0c4e18a41db83c11cca3ad44bd83e51ea63b74750887b0c5e0c8c29a853b027a016c2228859062609dc73c858705be2cc400787f516661d745978b350a4a1a3c1f28a4b09962cb4594897b00a60f041db887b0a6a14ec02d885911421d9c07383390c5e28bc1718e4d1b3233141e686bf001632d44798577135a153c41e87b10fbe0efc20f86270c523ad42ca8f311ea63b747508f21070206d45778d8311a236343b985b104a90b7e764812d04ca08cc0e2416d965228a43a886470b9104d61d988571359039e59887f5001e0efc20f86270c521d744bd8b2d00a6292c3478a2f01ce042450a830f10b22c144508277155e035401e882a81cf2cc43fa800f165e0edc1e08b33166a1a3c52584cb165a014c5948e651d6a366466283cd0d7e002c4bd8a2f05c6393465a83e50b2a3cc44798f531dba14947508f2110f618bc3b385350a76016c187831d1cf2111409e884115ce34d41d9852b0a9e20f409685b10f62095202dc87b00a628544288abd00c6038c15584390dde0c8a007cb3316622cd434787f51496132c5968eb512f628bc1718e4d196a23cc6628edd165e149475080d1001e1f7c19c857700b62cc409a8be70d1e292c3fa8a2f165a0b8c7268d99198a0f3459486bf00162ccc65a88f30eba1b044bd80d1166a132c5978525001e0ce42bb89ad0a9e20f43d887df1cca3ad42ca8f311ea63b747508f21010a02046c186bd1b1a16c46d18ab314da16cc0738d9911d63b2c6a587bb0a4605b2073c0e7000624a438082de81cf29b475a8053166a2ccc1f285951e623d4c7508f2110f61d9c0738b3516660f9443d87670c5e0214594875d0d821af4662868f1ea62cbc1c2836481cf3b243dd867d0fa2208c14087330f2a3d2c53f838b109a2cec3bc896311ad016e2cc81b500b62ccc5978b350b3239346cc83cd16521afc0058cb50aee26b42a7883d0f62014c34787f51496132c1f285951e623d4c7508f2110f61d9c17080e71d950b8612a85b11b06363212ace65156629b42d987bb0cfa1f4441182810e661e547a58a7f0716213459d87790466235a0dacd99198a0f3459486bf00162ccc47989ad0a9e20f43d88e65166a3ad42ca8f311ea63c8428b8673156616cc476891307b62d8c43c8d3482db19f457987d1087627ba09acb3316622cd434787f51496132c596805316522cbc292897b01a2003c19c87df145e0b8c1f2813516621a3c52587f5145e2cb41718e4d1b3233141e68b290d7e002c5998cb511e61d74360897b01a22cd42658053165e149400783390aee26b42a7883d0f623ad41f28f531dba3a8479080851b061af46c685b11b462acc2d9816d196a292c34787f5145e3d4c76e82b5115e1bb439a89c3129a19440da416d84aa0f2c56a8a1510a2043408581090a52023c071887b0c5e04f43b385350a76240c1738d4b03763b242918159014a1eec5798abd0b1619f421d816d166a2ccc2928f810ebe130429d8eb5112a3b047a98ed50f0904d62cc813500a62cc434787f51496132c3ae8b3305620ad445786ed13860cb432882e0826b04d41e58a1510a20424047887b0ece039c48141358eba25ec525868f0dda17341ee80e78d1e292c3fa8b330a4a1d7419183530bba16a44c7821b144618ea068c053165e020c0838599004f01dc2e4400f966203445f38b330eba2cd434787f51496132c5968eb512f628bc1718e4d1dba2cbc2928135061a16641ca829d001e016c0298b3307ca21ec31783230ece0d4c09e8445063a2854428808f01c624042ee8a2307f5003e598868f14961fd45178b2d05c639346cc8cc5079a2ca435f800b166632d44798b2f166a14940688edd12f63ad409a830d072a0a742bb89ad0a9e20f43d880e70b3239942ca8f311ea63a8479085170ce62acc2d988ed1226003c0138d3516c5016e112805a87f715840dd430d96622f9c599875d166a1a3c3fa8a4b165a2ca43608e651d6a366466283cd0d7e002c51782e31c9a32d42ca8f3111e63d4c76e8ea11e4202146c186bd07aa0ec43d8830d0b56))))) (q (q (q (ReplayFast.packedGroup 6 0x87c0bf88e901b9054e32886a4824b12f4599887b064629543b3800508fe235c45440ed80a612f459983eb0cca029c29a847f17e628ca074cb350ad206143aa409f9496014c599875d12f612f41f586650ff604f422985350a76111406283c7063a03a4040812502561a7c01e80d701da027a092c58b08fe2fcc44a81d1038903a609e84bd16d20994092848d1746074444a40c580a62ccc50a8851021a042c0718895013e162a04dcb2f077a207a026ca0f033a108a007cb33165e2cd42928b31001e18944b3809b0f322cac1de829f009a229c1b4836714162cb44058809100e28b44a786cd09b6027419688c70c0a03142dc404d96662cbc598800f01361e64595829f077a20fc594868f166a1d7440f839d0d12212c0428b2d009a1e0445c8971101620244038261001a253c366888108c208cc46385d5065a19442ad833d105e1a940a4828d03aa0702062c45d0726131c455409b907e2ca459a86250da20f942888b2d09921f3a007cb3116662cbc59a8525001e1e6459583bd053e026c0418107072601dc596805301cd026e5978b31001e1e6459583bd166a2ccc04d8b2903de03a44538367165a010440580e51456254c06284d681d3026c5948b35165e07bc598800f0f322cac1de868f16660e74596804d117225c440580e907e60fc419e40e996562ccc597829f077a253c594805304da2ccc5978b350a4a13243178147067210a419180a50375039e4bd85c881cb2cc4405879916660d9c59481ef16560a7c1de868f0a4a1d744d288b9018a135c1838953105e136c3fe812b0282258c1f040c596622ccc3cc8b2b013b049419e404180a609b459781ef16661e64595829f077a1a3c29289711172010402689a50cd60e4c5cb857d05fe050404e80c3018a25d407e8a030f7d01365998b2b053e0ef4292804c81372ccc5978b31001e1e64595829f077a1a3c59a85250eba1b044aa80e706d20d9c596809b117225c44058029129e021419e839307e60494072409b965e2ccc3c080530eba1b044bd8b2b053e0ef434785250082269433580a7172e15f409582ff079e026c04e80390c9a0c8c1c98005010a03143a68a15106e0c8435b81be81cf25543608b33165e1e64595829f077a1a3c292881f073a212c0428b2d005225c445c804c81cb135c1918307029a037601e84d2809b0104326804780720d0c17f404196560a7c20083f3145606044ee402995ee19e4463400f96662cbc59a8525001e0d9c01481470a7e09b40268029008225ec0724041966a00a429f814716660f94598868f0fea292c26589e90d0a114c294800f114e18bc023897b0b6e21645988b2f0eba2cd40078029165a2ccc1f2868f0fea292c26586850c5e011c22980dd0a7e051c4f48577198a0f344798cb5026a153c3d385290ae23ad445385951e623d4c76e8ea11e4216dc1e583c9078e0c4c3768735057239940748d3516c614ac3508041095a2acc2d987bb0cfa1f4441182810e661e547a58a7f0716213459d8a6d1c9a00e4410813700d5013659583bd053e039c041810701160e4c4bd8103009a081a073c97b16662cbc595829f077a2cd429f83e5165a132409f8a590c3a253c18e804881cb2d2c5964041908a360c5834029801e1a3c7a98edd16662cbc59a85250eba25ec596805302de2cb45988b330eba2ca44bd8b2f166a003c453868f0a4a292c3fa834500520d440418107142a2f6c1e588591416035c01e869f050a18ec32889c3056a0acc2e683af07260bec38182c10c8100a659887f5165a014c2648b3312f6003c4538b3507ca2cbc292804107820edc1bc8859142a21440858109011e038c43d862f0af61d9c406842502aa054c34085d70b0a00a426d4041998a0f344798cb5026a153c1d88b310fea292c5968d9916521afc0058b330eba25ec5978b35001e3ad445383e50b2a3cc43478f531dba14947508f211cca010472687b101ca006c494810913a228542d983cb141603a43dd867d0fa2208c14087330f2a3d2c53f838b109a2cec53685b11b063632072ccc5079a23cc65a81350a9e0ec46cc8b290d7e002c597875d16662cd4292868f16620f9400788a712f62cb452587f5008239343d88e6500a6132475a836706d216547988f531dba3a84790887b0ece13dc339859f14da16cc07283711d921eec33e860f16761de44b188d681cb3b747a98f31001e366459486bf196a33144798135165e1d745998b350a4a1a3c59883e5114e25ec5968a4b0fea0104726862f10f613dc1e6854f076219cc750800b0f62167c2d980e5165e2cd475a8b3307ca16544798cc50a4a3a84790837b06ea360c5778ec91b1a34d43dd8da30a8619f457980e681cb399475a85951e422bbc26983931a6a16a44768d4b01c905be5958781077a0a7c69a8b6302de020c083802682df2ccc59a83e5165e0da459583bd053e06d43c08e4f1cca3a8418d86d70f6a16cc66283cd1a6a0ecc2a783b116662cbc14f8b351d6a0f942ca8f310a4a3c8443d862f0af613dc29a853b0852128425188b9025625e410886a5142a1dcc1e387bb0fc619f40ec860f1aba2cec4e6816e804f009c1c941b59656014c26483430072253c084806b05fe15f450a81d70946050c1e483c7063a1ac20b7c5b114d903a6001875d1d921c041ba86570c5603a406b40e78876183a020c0531666) (q (ReplayFast.packedGroup 6 0x2784040896281bb05d40068b2f1022136c4258962813f10041f2894a806b1b640da400f80121b3c5988b2f1666003c5968035013e03742b484e281bb25ec13083e312a205ec261867f00a6130c39f88a309c607bc00986ff12ee1c3a04fcb310012228c5978b330d9e00d41f78b2d00a6003c26183e316520db40bd897b04ca124c33f809f0ad2159c203899b1386274c25286ed150e25dc23c8466813f0f8c4a88a4b06b61b3c451868f132a138c4e48a390026299c2f082c7056d025e00287bd02b501b6047885e80c721cc3744035965a003c2618b31166600241f188a3165e00d41308147116605ec24984bb138a017c02481d70df20f2c1e3808f10720cea02fc83b17ba014c43d862f06461d9c29c8b1903a6016e1588550806b2cb4029800f098600243678b310eba2ca456d817b12f6099446b8035020e26042e484a50796023c3ab81230ea21a6c14181c51496158201ac00f166200245978b2d1496016c0078b3100122cbc01a8b2c80b72ca44518b3302e20f8c347826512f605ec5948adb00a6130c367875d0cfe255c2cb805b03ba1be409b8117030a035404785a709b6163435540359652228c599817107c60994599897b02f6014c26182c30cfe052402d803502da129202dc68f16660c8c573829d01d100be40683a11381007624a842a801f00245988b330f321a3c52587f512f60f6426585db080226844e18265001e051c5968053107612944e9898b17ba06ec07c896307060ab458c400f96621a3c525800907b226842ed89c304ca10043cc87f509962ccc3ae897b11462cbc5948171165a014c25289d30212041c4df887b003a2ccc5968107021221ec0868053165e288c27f84fd0a7614d4031805b055610e4156800f0485007600e8053055610e41568a870322003a00ec26900c601bc08d836b012e0242007c1bb12c60cac2fa4009965e2ccc59a8525001e0fac0048b2b077a12542fd8b2d09860b4402f836906ce2da42464009801e2cd42b4801d001e2cc40048b33165e2994453834a803b2cc4004883f1651002659a8b33001e0fac5978525165a014c0178b2d0012098c00e402f96560ef424a829f0bf60b4414c89a50a52020c1c9807701cd007600e800f166a2ccc1f58b2f001214942b48a98803b2cd45978367003a2ccc0078b2d001207bc136805309860fac29286fb0142136c37f89cf119605fc021803d06460a74525849100a61d74599868f0c761a7c26985e703b204ac23583c9078e0cba00ec17b001d002659680090796007408387b6803b09945978b35003a0da45998b2d00a6003c2618009005e0f2c1f5852513221bfc340897b08fa2a1c14e8422803b09945998b2d00a6003c2618009005e0f2c59a83eb165e14944bd80dd003a2a1a017c17b001d00265948009166a003c596817b020e014c261802f16662cbc2928b310d1e25540738077013e1fcc45089c307310026132800f166a15a4598806d114e003c0178b2d166a2ca459986ed0d820fac4a88757140a2f4c30b85ad128a2534501800913921c8a036c265001e2cd42b4806c81db245c44987950e66272c140406d805e2cb4029800f16662cbc2d285bf01da042421b8b2f02ee22cc50d806d16d21bfc3ef40ed965a014c5998b2f001e130c59a83eb0a4a03740bd800e81bb2cbc59980a106460a744e08339029a11f438b4059807201644b9402f8d1e00ba06bc309000604e2026c2db116d00be59a800f165e00bc1c68b2c805f2cd45998b2f0a4a01340178083020e2cb402980d7165e003c59a836706d22da459888a7097a027a06bcb2b077a0a7c07380c580ee0e4a04fc053020e2cbc041835116662cd4292875d166225ec0738a4b0fea2854047807707962f6c42c80f50726035c49f828f053e00f4381863b04361502017c00f16662cbc59a8525165a127c5958053009a0d9c1b48b69097a25ec062837906f60a7404f85290646039c50a80d7100203d401781c50286136a062c00f16662cbc59a8525165a127c7268d99198a0f3459486bf001623cc59580c50a9e0ec43d88cb514961d74029804d06ce0da45b48eb5097a165479883eb1dba3a8479081ad1a6a2d8c29585b101ba167c21d8e570b661f0433e87d104ca24fc51987f916a621341c58a7f1e961d6c14087330cc20b64792896f1d7a3aa45698e6d1cc903a6525875d166618bc51e812481bb36646d18b290d7e23cc6628af31b06196a068c7c11d7a19f4470819e818b32d409a404d801e2ccc5978b350a4a2cc44bd8b2d00a60134041810701a2026c50a80e7077e2cac1e58087105a01dc52587f510360a3c14b839911421c2c4e1803d065a05fc18c404d965a014c5988b330eba25ec0078b2f166a149424f8b2b14961fd406e83bf083e18a4026828f053a1ce4385803d01d20edc1e08b330a4a127c5958053097a0fac3ae8b31003619943fd813d08a614d429d8445018a0c4c42c89e70ca2161c06a84b3101a097c3a740e98a520c8c1a78a15039601ac42c81dd02a6279a026c3b7166625ec59a83eb0a4a03b40748497009a2c02074cb35166614941db80ed07ee2cc41df849f16561fd452580530eba25ec1f5877b04ca03a409240dd801e2cb45998b2f166a149424f8b2b12f6037414b829d013e03a419140dd801e2cb45998b2f166a14943ae897b07d60fdc2b484ab0266) (ReplayFast.packedGroup 6 0x2ccc596878100522cc40498b350a4a1fd402c8627006a02d40298529013e229c0528019010601045ed83c1076e0de407e8aef04e2097c41c40a5965e2cd40048b2316662cb43c080291662024c29287f500b2189c01a82470355027e598800900522ccc5978b350a4a2c8c59687810fea01640498627006a14a45948a03016a18a402986c1013e02642648b2316661e0400c8041076e0f0404187f500a60f245ed88a113ce0ed40c384b503ea065204fcb31001200a45998b2f166a14945918b2d0f021fd402c80930c4e00d412381aa8133280c05a8b2915ca03f4080826b011e20b446c828f0cd205a2049c05900122c8c5978b2d166a02640048b23165a016402980928133034c294800916462cbc599878116621fd404c8a0b07961eda04cc00916462cbc599878116621fd420f800916462cbc5998b31077e2cd42928265048e2d840d587c700fe02bc058829717960c6201acb33038e22e44b886950baa00d2049c4c910a901660048163164500d65918b33038e22e451b869310ca21a45cc8b7680632cbc599829d086100a60048b23165e2ccc014803107ca2cd459689db0f0100c60048b23165e2ccc59687810052276c598800916462cbc5998b2d0f021fd401489670c4a2cd42928031165214fc5058514806300245918b2f166a034c599852516622cb43c087f50052259c31286c10ede182412385a312f6282c20f8515077e14c4395815f03562cbc041887d023100a60048b2316622ccc014840107ca2cd4451894b16522234596402992f600a40048b23165e2c1412389d6805325ec598800916462cbc5998b2d0f021fd402980290d9e228c01883c1076e26bc40d88590c52189c4ae896507a200d4598802916661b3c5978b2d00a6002459184c901a6058c4c981071696260407f8b2904be09c404781f715b621ac41c8033088e2a943918357101900d6423894b0ece2ca455f887a80632cb401486cf1662228c0048b23165e2ccc020887b0ece200c01880348083007c5e2403580a6132442a8ae680632ccc30a8b6f0316063c16980cf0c5e02045d58b0e80570b645124029965a014c0048b23165e2ccc2648b3501a614944bd8163048e09940908b61001e007c08389f90b921f5c018831909b62dea007c7e917020c8a004cb31166600243678029001e10041f184070f320fc41f98b2b01ea2cb2007c0291662003c312800911462ccc015817b165a130c1a587ab1656202c24a848d113d00ae004802915ae2cc400789670c4a1b3c4518b2f16661e64347899509c61d1c5958b2d082e1b0c550829f001a19d42c087ab0c32202c164802b12ce0cb43ff822908c100ae26d80f5055e2ed2014c00916621b3c4518b2f16662cb4014840107c60f941f384ed013e211c59487670d1e09840a383d9116a218459583e903f60ef414f808100de0e52014cb2d09922cc400789670012189436788a3165e2ccc41f897b101e2ca41358147116a00a4297852d0906200c4be89a10ec2110c08f85df055a1054430867b0eee00ac02b83190446036a014c00f166220fc594814700121b3c312880f04d62ccc4bd8b2d0992259c4518b2f0b020d2c3d586191656202c1df829f129e009c3178083072601dc04c8093175e14243b3821f03d61ebc3f34027828e259c45186330bb20cea007c0090d9e2cc44518b2f1666003c59583bd053e00a41f78b2d00a600d459983e316662cac1688495060a014c597829f077a029c4d28529010622cc0134035806a0024014836d16621b3c451868f132a138c3dc86c300262a94551880f0bc21dc42a587db0ffe186430382e50aa900d6347899509c625ec59481ef04c220ec020800d101628ac4a789a501ca11d419c8323027606ec05280ab084900a65998b2f001e2cac14f83bd00122cc4451897b04ca00a41f1817b092600d402c8b2d0816016a02cc059165500d6599800f165600a424a8b3100120f8c132897b165e0a7c1de88a3165205c438b80a708a214a4596849f1436020c062402984ca003c59580090d9e2cc45998029028e00d420083e5108e14040068b2c806b00a41328b3312f62cbc0078b2b053e0ef400486cf1662228c596883b022e13245ee801b0069045e43d862f12fa10ac25084a300b720ec264805310f618bc3b385390a8a016c58c40298d1e0994599897b165e003c595829f00121b3c59888a30eba2ca456d8171013e2cb43c080530992045c66283cd001e2cbc5998b310012228c594809f165a1e0469a83b30a9e0ec43678b6316561b5c029817115b63d4c132897b03f2393c1118233077639943da8eb501ba151c4cf89a11386046c45c8edd0052042436b8b290d1e3d4c599829f0eba043c083862f0852134c095803d04221dcc4438a6d0b62273440a86af0aee12a42fe82ab059a0ea4272883482373ad466283cd0a9e0ec436b805316662ca404f817104ca25ec14f8717014e113422885290f6e286c1e583c9011e3b7415e8853139a16c4536888712b227f406b84d71719045e46b8a33022e09945998b2f10222f2c07a41178a8e234c4cf89a1154a2a8c4e1880f0ee2154c08b84c900a609944bd844d08a2113c2948a8707920f1c4278028822f10a4215812b117224fc35282110bd217f4193895d057903d60068b2f09b6218a014c7b70796186438787af005103a659783bd072a))) (q (q (ReplayFast.packedGroup 6 0x2ca44bd8a150796070c59586d70636393c66283cd1a6a0ecc2a783b100a6039c75a808706fa086476e8021003e23cc7a986bb1e42399401487b51012231c05d832d196a14ac2d88a6d16b61eec33e80330716213459d8e9f077a00445e740339e422ccc798859513e900c6292879280272cc4004888b1666004c59a82190dc20e443658b2908021d9c0a384b7165a170c33284c9088604243b0844f00620f2c5bc4013802600cc4468b2c806700cc00981cf166616545968053006e2ca4572800916620df444587f50832070c5708265076a0f2c4ae89651406270c4df8971139219a40478a470e461c6201bcb2b0f021b5c74f8eb51b0633141e683d507623b74790831b1cca1ed42d980090d761eec33e8e4f16521afc6cc851911e63d4c65a89ad1b1a16c46d18a6d167621341c587d310460a0439987951e96245c792896f1d7a3aa443a8af31a96148a019c013166200244458b3315f200cc13681470a7e2cb426483fd027e219c30e86d9161e1f12019c009006e2cac59681c3079600cc08487b6806700dc595800916622ca44458ae1016a070c1e58b2d0d822ccc57c801310f61d9c29d8265166618bc59684c900a62ca44df80fd011e042c08680330e56057c19182ab16da0cc45778347081100de0048b331662222c57c8013165a258443d803709c2137c57640379666129c3094013965a00dc5918b3100261e64595804f00a609b41e589bf011a2ccc50f82ab055a22cc2d7809d0a51013e76e8b2d006e3ad41368b231662004c3cc8b2b0dae0c6c72780090a32014c6628d3507661d744798f530d76222c7908b33009e201c4048e650d9a1ed445980590126280c57b8cb516c6194450384811a9605245368b5b0f7619f4031808f0b7a042457c84c90c5e14fc22581fd0556083c28d40639cca3ad472786bb0aaa1bf413e84651cae21d473685f1109a0e2c3e9882305021ccc3ca8f4b14fe17140314093966200245918013009e016401b888b0c3207a4049808f171d024e3ae888b0826155446388bf11820ffa031c9f714a10166404880706fa28ea027cb231662004c004888b0182185c5018a4d1406222c4f689f113e6242450388bd02d100d6060862712aa00d2020cb330a4a269201bc013165a014c5918b3100122ca4360837d15ca255445989ab12822efc51f8035079625744b288510e46023c38c871d062e1da42a5866f06b2277c4ec8a4c806b222c06086170c52280c4e188690f8622f42e64013965a2cc4004888b16662be4264801314b204fc43381470a7e1a141918529096e113c01883cb0f6d004e596800916662cc44458af90b2a3cc466283cd1a6a0ecc2a78f530d763c845948d9907621afc5b188b31d6a399476e80131656393c18d86d70f6a00d41e58a15143e0424085810d055621ec31785770a6a14ec4e687e30b62368c53d8a6d1b063a7c5ad86e516762bcc43a859d1d5213e40684035965a2ccc5988b2900262cac36b8e6506361ed47278edd1d6a00241be86bf198a0f3469a83b30a9e0ec46cc85951e6223cc7a986bb1e4200a440480bb196a14ac2d88da314da2d6c3dd867d0fa2208c14087330f2a3d2c53f838b109a174c43a8af31b06150a018c26d00a6070c5958315007201ac0eb803116560f241e3831d167e0f141814031809211cc4058bc280532cac36b8e6506361ed47278edd1d6a00245988b2906fa1afc66283cd0766153c1d88d991666165479888f31ea61aec79080c1196a18a429580bb0b62368c5368b5b0f7619f43e8882305021ccc3ca8f4b14fe0e2c42685d310ea2bcc6c1854280272cc459488b309920024599888b15f2014c0e183cb142a2144084810f011e038c43d862f08b21d9c59486c116461a3c3ae888b128e292c3fa893916a2004c4b285a112060ac450f84450ef6052409e892c80270af448280630b4206ec17e869a801300240148b3116660f9400c400980122c8c596888d0025006659a86cf09c5004e598800916462cbc5998b2d0f022ca4009802917a218944b387f5141600c412380350106041c00c40359662004c3128b290b4600a4360800916462cb457289b302921fa413281c08033107c4bd804e802700dc0048b2316622cb45978b330f02125c3fa8173005200d459486c111460fbc154801317660b7404c8059135e0b6c00c8041015e273c04981270a1e0fe201bc029165e2cc401a8b3316521b04451800916462cb43c087f5055226543dc8013023a2a9455189d30e1e0b1c2a58317011e25ec42f403580122cb45918b33166a00d424b8173006e02665998b2f0a4a2c8c01080310ca6136a01bcb35166600245918b2d006a2cbc3c081671662130c24b87f500522ca4572805311ae0b743f885250d8214a404f86290c4e02d450180370032010404c8b2316661e040b384970fea006402083b701060f245ed88a113ce1ecc196812b031a162c0d38423010e1ca41c0816b015902660808099010e0d9c1bc81ac813f0024599803500b22ccc0048b23165a2cbc3c08b310fea006420f83bf12f6010201bc02916522b94360800916462cc419187e9000600dc4c287b311421f0c3c688910cce0c9a049cb2f01062c8c24b816700a601fc2cc829700ee0eac1d18267024e069c39483c904e226fa02ccb2302ce1fc412381aa806b2cbc59a80091646034c0048b23165e) (ReplayFast.packedGroup 6 0x23841c582a30fa2208c14087330f2a3d2c3c1896f1082076c06b404f84ca0a2c5e580f480872cb47508cc5079a00243088d350766153c3d38dc501ba393424c8b2f02ea05e426d883d15ba167c2d9802d17122e6c59486bf1b323ad476e85951e623d4c4798d4b196a14ac5a2843b1cae00dc59b8ea901a23c8201bcdc5137229f2016c00901662cbc01b8b31165a010c031817502f2136c732802d1c9a00246e28cc50c2234d41d980b31b063634597852511362d1472b8e6d079a153c4138add1d4210ec5988b2b00863c8401b86c715b6228c596840f0b3e16cc5918a4b0fea05f40bc886f009e1b1c26483e5165e149413280b309fe0f6c33287df052e0ab407989b70c1605242288529142a286c1e5808f120a016438d404f84723ad43e0817d08ae1324029826507ca16547988f530c22092410e824510ba147429a8a0d15a63aa475e88e109161f4402784cf14fe3d2c25f82d91e4a3b744b7406388ae014c1f2826501661cc440b823f049213fc4d48a15173a0f1c58f40598e4a2fb2027c2511646292c3fc8701027a0fea021c00901662cbc01b8b2d08ae132402986bf1d4233143088d350766103c6e283cd0a9e09946c1882715ba00b4726859f0b662c8c5958a4b16621fd46c683e50b2a3cc47a988f30eb23ad46cc8b450876395c3e08e6500863994597800907ca149475a8ea1198a184469a83b3081e37141e6854f0166360c4138add005a39342cf85b31b1a1d645a2843b0f82395c6cc8037165a1afc2ca8f311ea623cc0ba817909b61d5414b8edd136e013c53e8cb50a85010e3988817047e09240f88edd00b2229c27d84db0cca178c5088a15078e20e430582b105560c7447d83130b9a1cb40218ea91cf200f44208ebd058232d442684cf12de214c15187831a961f443c740599c9a00246e28cc50c2234d41d980b31b06363459783e50eb22d1472b8e6d1d6a3a8420783cd0a9e209c56e859f0b6610ec3e08d9908ae00dc35f85951e620a942608a0d15a63aa475e88e107160a8c3e88823090a1ccc3ca8f4b0f0625bc7648959009e00bc53e8b630dc9013e7268b2b166e3aa475e88e107160a8c3e88823090a1ccc3ca8f4b0f0625bc5b38ecb12b21c7c3c440378a4a2ca40f6889b06ce1702017cb2f0a4a285c0178576805b00241328b2d00272cbc006881101ba1e7a008cf2113d5002659880090022004c0168b330022002459680a31646125c598801312ce222c39784c3036e1232016cb3513f61ad2014cf2101da2cca00cc7110e2623fa009c01100122cc45998013003200a41368b2d036e028c02987f11646125c3f68173005a014c136888b128e1fd44d1402d96560b4401d80cb060a041c04589990db203ec3f7869709b100a60088b331662004c00c83eb0012222c59486c100522c8c0b38497038e2cb42618053006e2cb4029801109862ccc598800900262ca40148b23092e059c1be801907d6222c01d8b8305a206942ae8563005a02d4570804f0d82201c40488c70f66091c546404f978620945688ad514e20bbc1a0833f017e10240938b5c805b00445988013003200245968b3307d62e0c2b1855d165200a4591849702ce00ec0d282d112c2014c26181c715ca00b45b5829b0a52013c5998011166200240098b2900522c8c24b8167038e2cb416884c3005a2dac294801907d62e0c2b1803b034a25841be86c1100e202446387b3065a04ac4c281cd142a09941e389f908122e14133404f809e0f2c56a80ff126e023c03885d7023203640c982ef02b9013e24b888b0e1e185c501841b0d2e237403e828f04ce0cb40b44037965610640e18ae1138629841e580b5140629ac09580370a52285201bcb6d084e15bc210402d965a0044168800916662cc402984c300522c8c24b8167038e222c4a387f503862b2c56a833305e629a2014c0a31659004e59880110012222c5998af900262c8c016826d134e00a400880131646002401687e1043100a6596817300a6058401489fb0116266443f40358db22012016c01300222c8c0048b31111600b459680091652086459980110ad22312016cb2b02462b82009c0110012028c596401180122cc44458b33002218945a789670fba2cac52980c10836202c463832d005a2cc4004801112ce1894060880710121b343ee8a09118e004c58982610baa1d1c4458afb14a625244a1883f0da2203c50386c30ed619c433782f9156a05242dc8909011e2794102402d9646129c01d82470602068414a8129139e01e2009cb31001200444b386250182222c4058a5308362d3c5958b33006a00240088b2d09922ccc598888b15f21f744b386250182231c196880915f6202c529841b169e2cac41f86d112f62ca4130800d027e0ff40a3853f14b200b431286d1107e051c009402d96e20c64239849d09ae019c1928a41007200b201acb23094e00ec12381a1025225ec03c402d900201aa014c5c30a7e21ea009c53f04c22c32008c013165a098c4bd8009165a004c083802d00262cb4594800904322cc41be8029002100b659581c307961eda014c02d16662cc400484c911162be4029810701ce2854043807500e20f241e38bdb049e202c463832d06320ab414a833506822bc412681c9022100465948b2d0026041c5988009164625ec50a83cb0022016401a4011965a00245988013020e)) (q (ReplayFast.packedGroup 6 0xb0c248867f114625dc40d889d0672037c50d8b9d011e2dcc2aa8a0100c90186004802d0ad202cc0278265165a2cc40bd858f1652018c599404f805a00240598b2f04ca060c2b4884903e605ec2ab8251102e1844591804f165a130c02986ff1666018429283eb09e2123c52580710116000c16184910cfe20cc35b812b03c2078c1b1843d12d2166c010807c8117013c004802d02f6099405985690b1e2ca459781830aae21240f98b2d15ca1bfc0298a0516621b2404588a706ce11bc0648a1b0296023c3de82a0811700245968071005a05ec13280b30ad221240f981830dfe2cbc2ab8b3307d6123c1248817101a16fa03ec1b306b901c605983c7021a2852030cb3307d62cbc2928b2b05ae0ef416a85fb09b6225a027c02d07ea12f47988ea1198a00243088d3507660f342a7817b0ad22f84059884905e2103c45d85c70b6609942c78b290d7e2cbc0c181f31b32155c6c188f31b8a2ccc790859500c23ad476e8e4d0876395c3e0867d0fa22cb437f8457091e013c426838b14fe3d2c3ad82810e66198416c8f2512de3af47548b1d14fa32d42a1406185ae0182016c02d1665019e3e8884d108500b6033802d13162cb2016c02d001218445918b3100e22cb40338263165e07bc029899515ae228c2928265016605f40ba817912c60f6426d8a2b052e2cac4db83bd0afa0a44157894f029601b4191810b021a237c1a986210aca00da033c02d001218445918b3100e22cb40298ad711462cbc292826501662ca43638a5f00b2205c2ab825100fa00b400482650c222c8c5988071165201644ca87f5149a0f7c0a48b2d00a621940508a6707b21a4408e80b30aae205c4518a5f15462a94363895515ae2cbc2928f530116141403389c1136e2a1c14783cb13a6263439a822d0aea25140d4871a81173a840048dc5198a0f343088d350766153c1d88add1cca099405985571b0636345a2881908062acc2d98eb50f822cb402980a11a96092440b8f2116521afc6cc8b2f0a4a23cc11f850f09fe068c76e867d196a150c53e892b1d523af4470838b01162cbc14f80991369022e72683890f122d9c79284af00ce3b244e0878b150e0e3c1e384690fa501f659583bd053e003403e80b30a1e07c40f9850d07b6237c2be820a80fb08fc2b285030a0a026c4da807f11be021407e81030d7a0f2c1e3808f0aaa00de14f85250bba0eb4001803680cf014c59782650166026414e809680b3228c52f8b2d132a2b5c597852502fa05d40bc83d909b62cac04d884b077a0a7c07a857d14560004157805900ce21ba038c08b00e2262c59640719d4233141e680090c2234d41d9854f0f4e371403e8e4d0932022c6c1882715ba167c2d98d8d16563d4c5948d99168a1afc21d8e571dba3ad43e08b2d013e0024059826516622cbc292802d0116155c5948071114e2cb4029861115ca0924591836f06ea024c348854d012e051426383a7074204bc03687c308c6181c2aa83cb0b5e0cc406484cd09721bc2049cb31005a01f40498b2a813f3b24426838b054639947368d4b0a9a027c7548ebd12de3c847928028813f24ac5698a7d0dce2d4a038cb2d00fa39340048dc5198a184469a83b31b0636345a28e57079a153c4138add1d4210ec5948b231b321e9c24c859f0b663d4c4798eb50f8239947368d4b013e3b244268edd07160a8c7908cb5069201c204fc0090c222c8c04f8b31005a2ca44aa869113ce0994059808b0aae2cb40298817165e149404c829d0a9a025e5948ae50a52025c07e810302960f2c04780770f8624141918aa91242000c4ce409980a62ca45728249165e0994059809911be03f4081814b07960f241e3808f0f7a1f0c4828aa912420ea41d680f1167e0c9c25c800315f9027e0048611166200b403e8b231656292c3fa89708133041c4168102812700243088b2314961fd44b8406d921229cc1e5806c81170024308807d005a2cc45918b2b14961fd40be897080fb010c5964079965e0a7c1de898280e32b2401440679012255451d8aa913ce181c49e845c80b3292c45c8a8880872cbc13280dd10222f2c07a40378fc61932016c009005a157c2b283e516620994059803709f2010c40b8b2d00a613244d48a15078e20e4305868505622e74594404f9d923b2c1d283ad109d01161d98d8d165236645a286bf0a8624ba021c02d006e13e459888a30012157c2b283e5165e18445918265016605f41108b2d1352037450a8a1b16560f2c04787f514960f6440d873510de2a3c54a87d7123a1ebc48282bd007a21ec26a8831000609d41444037801200b476e855f0aca2cc41f285951e622cbc7a98ea1198a0f343088d350766153c5918265016623cc6e28eb5165a014c2648043102e360c4138d8d07da2b7401b88a706ce13dc1b486651352285450d83cb078e023c41c86850c16111c5948d99168a0ac4155831d0626050c35f85c7120e399473c80f509b611bc2d98aeb0bf22cac7268045007a1f043fa8a4b1cae21041608cb511f621344298ea907163af46a582a312de06e436d4037965e002475a8ea11b8a33143088d3507660f342a780431b06209c56e83ed1b1a00b45c48b9b168a171c2d98b2d009e393421d87c11cae2ca435f84c900a63cc45978b89173636641328eb51dba157c2b285951ea63a846a585cb014200dc59b8ea91d7a) (ReplayFast.packedGroup 6 0x1aec75a80091b8a33143088d3507660f342a78d83104e2b742078d8d168a171c72c85b50bca1eec33e8b2d0dae24ac2e9884d071600444b78ebd1d52059474f409391e6084a043ccc50012184469a83b31b0601d46cd8b29165a00340ba8edd02f63d4c0be86d71b8a0f342a7882715ba2cc4207802d0d763ad401a89710fea201c4048e651566393c5368b5b0f763c8433e808710ea174c426838b00c2022e555899504b62f52030cb3300c21bcc008408791e6084a03acb2d001200340ba8edd02f63d4c36b8dc5198a184469a83b3079a153c6c1882715ba2cc4207802d0d763ad401a8b2311e61afc258808714962ccc7908e4f0b3e39945368b5b0f7619f465a80b9138e21d42e9884d071600444b78ebd1d523aac74f87cd00c201d2043c009165a2cc401a802d09622b943088b2312aa1afc00681751dba05ec7a9817d0dae37146628d3507660f342a78d83104e2b7420786bb1d6a23cc4b8880b0fea231c7328ab31c9e0cac1e1860714da0cf465a893114a22d6c05c87bb138e21d42e9884d07160a8c599801114560a54031407594fa36642a1406392de0abc75e84db0fb101860f78ab6808b099450a8a1b07961cda01fcb230cde1d8c2b586a4806b00243088b23008a2cac5258b2d099201c4029802d04ca02cc01a855f1662070c3fa83cb142a2604084810b00c2002401a855f165a01c42b280b3005a011459581c307962854085845b007e39346e28cc50c2234d41d983cd0a9e360c4138add1cca29b476e85691ea63ad41f6859f1b1a132479888f3080226a434284f90a6a2ca46cc8b45141a1afc72b8b5b196a39b42a18ad314fa174c3c38eab01a23c82030c8f7150e19fc2e582ab06620564599880d07ca187201ac02d0d763ad40048611164601145958a4b198a0f3469a83b30a9e37146c183ed104e2b74726859f1b1a2cb40388265016623cc04586bf166201845998045165600245968b310fea18445918a4b11ee10040bd8f5302f205d401680b301161afc35d8eb5198a0f3469a83b30a9e37146c183ed104e2b74726859f1b1a014c13288f3006a36645a28e570b6a17943dd8f2100c63c8401686bb1d6a33141e680090c2234d41d9854f1b8a360c1f6882715ba0114726859f1b1a2cb40bc8175006a2d1472b85b50bca1eec5918b2b149605f459887f502f63d4c268888b128e02cc0458251043a192476e81c30cfa0f2c4b28e6510be28542d08093011e043c55586c715b6116442e8903064e0aec322406384723b740e1867d0796399465a8a151302150c087810914fa116443d88db166e1de427f808680c3205c2ab858f047e09441248d99168a1b240f881f30b76395c76e81c30b6a17941e58cb51cca1eec50a85431cda03245998f2114fa018c03a867d11b62cdc030878707b615cc0bf8f52810f1e1c2b9407587ca0d345a9880d0cc9018622b88390b2a0f9435d8eb51e620ab43058535101a283456985d3109a0e2c15187d11e4229fc7a5875b090a1ccc3ca8f530dfe123a022c009165a0034264807100a609940598075171215942af80611666002403a8edd0ad23d4c2af8565005a1aec75a8b2d0dae2cc46e28cc50c2234d41d983cd0a9e360c4138add07da3634264807104ca02cc47983e51e4201141f286bf001201d42af8565005a2cb4598888b1d6a360c3088b2304ca02cc110809709f2141456d89a90516285450d85f312c60f2c0478087148a0af4290887a808b205c41c8685168a171c04c8e6515d62d6c3dd867d00660e2c42685d3196a0112030cb2903da257c0a3826307fa14fc3f5806112c626a42218343007201ac2ab816b1111026602984f91352182c1588b9c812f00b435d8b2d0dae00246e28cc50c2234d41d983cd0a9e209c56e83ed11e632d405c89c70b8e39945758b5b0f76165476e85691ea600342648f31016605d411080351b3201142a185d314fa21341c582a30fa2208c14087330f2a3d2c3c1896f1d7a3aa47558e9f0f9a13a417682f7044d00d61f284c917ba04fc01a4075966600240598b2d0116115c0168b3111161aec75a86d7001a371466286111a6a0ecc1e6854f1b06209c56e83ed1b1a1324798807104ca0f942ca807517d23b7411f823d1ea605d4124824510721a145a285c71cca2bac5ad87bb1e4219f40498aab1486268404b87f5118e393c195859d02ca3a7a04bc00901662cb40458dc5198a184469a83b3079a153c4138add1d6a00b435d80751dba0f945f48f5304ca36342648071047a092422b824510721a145a28e650dae0fb42e38aeb16b61eec790867d0b2a3cc43e88d990d7e2cc444588f3196a150c0228a7d0ba621341c58a7f1e9612fc16c8f2512de3af47548eab0efa3a7c3e68735053e29ec17583cb15aa28541a082f515e9024e03e80331d3e0e2c40c884c81172ca40f681e907fa08da03ac3e508ae0034264807100a6099405983db00ea0ab41458109068600e427d806b0c1610fc0ed844f035e213c2ab407587ca115c00684c900e2099405983db055a0a2c27d84ef10f6182c21f8107089e113450d884f00ea155c0d7827910721f8c556407d8a4a136c28b40659aba357c35986b90de901860a3853f0d0a27a405e404f8e4a2aea016c00904ca02cc016818302f615a4424858f03e62ca4598804f0a1e13cc59684c300a62b0437f80611666)))) (q (q (ReplayFast.packedGroup 6 0x171c6cc8011166200d401684b10d7e094476e85691ea61aec75a8b2311e632d42a18a7d1cb216d42f287bb002a1aec75a83b3079a153c6c1882715ba0fb46c68b450b8e1afc6cc854314fa39642da85e50f762cc4258888b1dba3d4c20c84d103862b840278e65125625744b2846304a601746a585ef109a0194790838b086a19f45628028802b393c32e8ad300ba21341c582a31e4200a4792896f1d7a3aac3e64007801200445988569006a1844591817d009e2cac0168035002200245988007100e202404580150c222c8c2b4817d009e05d401686bb1d6a2cb436b8e4f04de00246e28cc50c2234d41d983cd0cb22b742cf8e6514da2d6c3dd8edd1e4219f45948d9b11e6084c7908e4f1dba15a47a98e5710ea0174426838b00523c944b78ebd1d523a7c0f78164803325243b28708800f00243088b23006a00442b48b3102fa013c727826f1b8a331469a83b3079a005432c8add0b3e366c5948b2d0dae05e40ba802d1dba3d4c35d8eb511e62ccc79080070ece2b5c00c8e9f0b661eec33e8e6514da2cec426838b00523c944b78ebd1d52084c43a4007802215a40be803512e22ccc45c8b31002a2cb4594826302f205d4016888b0aca01c402980b3000e01b40228109021600941e580f90afa0cf451588af052a0cdc25c8409014d00960168b3111162e2401a8555011e2e3a00cc4db03de1f2a003c0090c222c8c008856902fa00d44b88f211dba00b435d8eb5165a1b5c598804f1c9e09bc6e28cc51a6a0ecc1e680150cb22b742cf8e6514da2d6c3dd867d166628fc52488b91652098c0bc81751116157c2b28053016623cc48886fd04fa00641e5854b01f20124003806280332c8c2b48f21198a34d41d983cd0cb22b746cd8b291662013c7278edd1ea61cd465a82130bee21d421d8ea9109a3af41c5896f0fa63c94257838f0f161e246a58150802b00243088b23006a00442b48b3102fa013c0bc8175165a00b44aa8ae5004a098c00a88b91666006440588c706560f0c303833d145624c414a808714a1006600486111646005459988b9165a00941318011166200d401684b115ca15a40be804f02f205d44458f5300a634d40598cc51b8a01d459686d7001218445918035002215a4598817d009e393c13780b304ca00b40298025002a28fc73287b5166622e41318ae502f205d4445855f0aca34d44798dc500321bf47328f21166212c4727888b1dba3d4c35d8eb5198a0f341d9854f11e21cd465a8b630bee14ac2d986a10f762b7433e8a6d167621341c580291e4a25bc75e8ea910ea360c2c840199122052c087810b00320f2c07c8062803324445728b3111161cd452880190e0a018203ac06d008a043c0848459196a02441e580f90afa0cf45158295066e01d415740919e423b7435d8eb50dae393c1378e650f6a0f341d9854f11e614ac3508add14da2d6c3dd867d09522ccc598888b0e6a106c6a587911cae21d402e884d071600a4792896f1d7a3aa474f87d503de14942be8a2b0c71021e34182af09ae01d627380a680c715f419e8a2b052a0cdc34180a70a3e24da030c7450a9215ac3a54015965a00240088b31006a00b42588ae50c222c8c4aa856902fa013c727826f0dae05e40ba888b1dba3d4c35d8eb5198a0f3469a83b30a9e23cc6e289711016231c732832b0786181c3da833d196a24c4295801514a2173c3508add14da2d6c3dd8b331e4228ac14a867d055e136c74f8b3b109a0e2c0148f2512de3af475488751a961e42027ca4b0fea261a012c0090c2234d44798cc51b8a00945a28cb50a55009600486111646013c79080111dba00b435d8eb5165a1b5c6e28cc5079a34d41d984030a9e0ec456e8a4b1c9e167c45c8e6514da2d6c3dd867d16663664598803509622b9435f817902ea222c2b48f53016623cc72b887500ba21341c580291e4a25bc75e8ea91d563a7c3e683bd09b6149414f8a7d00820e7c48a8025008a043c22c8cb509521dfa020c3bd16660204041857d14560102027c0091b8a33141e686111a6a0ecc2a783b115ba100c0088b31006a00b42588ae51646255459686d702f205d40be8edd0ad23d4c35d8eb511e625c440587f5118e39945598e4f06560f0c3038a6d067a32d44988b5b0a5629443dd8b451cae21d402e884d07160a8c5998f21005228ac14a80631e49004601686bb1d6a00d40048b2d00e2014c66283cd0c2234d41d9854f1646099405988f31b8a103c5988d83104e363456e806116563934599859f1e4200440048611164600d4598806116561fd4525817b02fa25c2008c5570b1e08fc1288b291b322d1436481f103e61afc2588e57009e3b742da85e50f7619f40e18e65079632d442f8a151302150c048810f021229f404a845911b62cdc1b084f5109a1e1c1c58eab1d7a25bc0088f5309860fac37f89b10666123c5bf4061805a00245968b31016609946c180350c2234d44798cc51b8a025c59686d7001200346e28cc50c2234d41d983cd0a9e02cc1328d83104e2b740168b311116103c35d8eb5006a014c591817b02ea3d4c76e80751652366c3108087149622e45998f211c9e167c7328a6d16b61eec33e809310ea174c426838b00c207b42be833d14560a5407582af04962b5c0a540978b1e08fc5948d9903e207cc35f84b11dba32d4599854309e229f47a98f21005a) (q (ReplayFast.packedGroup 6 0x52431888d8805b3c8400480050ad2004c6c188171a6a2cbc2928ea10d7e16541f28edd1ea6157c7988eb51b8a14545008535005e00b45008009000a2c8c5258b89002609041288817165e0f942b28b2d1096026c1ce8811104200dc19e80cd018e0e94392828704fe195c34381430f36077c0e0402d9c9a395c21d80d11d522cdc53e86e51a962f5a015cb2f07ca157c2b284c910220ef407a8143087e1d4c27b8839074a0e72009c6bf1b063c8475080091b8a34d41eb83e502f22cbc0ba84db0a4a00145c480071662259c2b48b23165a03745958a4b02fa1fd4033823508f6100c726854f107a2b742cf85b31b3214542ca8edd1ea6157c7988eb51b1a2d1472b843b0f82034433e8ea900662cdc1c58a7d109a256400a86e51a962f5a002cb33000a0024596802b16520ff41308011080a08e45b8823f12c601bc047895f0a7e051c00980071662259c26483e50cf6296c2b8850b00060ac452885891522243c29b87410c8500ae00480050056099411f402b9666058c5918b7d02ea004c59880071132222c0028967165a13241f2802b07fa14fc2b884050a160ac4531861b0b9a1c1c386851b09aa194446088c70ded00ae0038b31000a004c0ba817900563a7c2ca8f310d763ad4004816302f600b45958e4f04de371469a83d708f6153c1d88add1dba3d4c6c18d8d168a3c842ce402d92ce222c43b402b87ca2264031807d0176188c404886c80270024002801304ca08fa009c007000a2cc459680091666058c591817b02f22df40ba817d165e259c009807d165616043fa8a4b0dd60f4a002cb31005a00140038b2b12ce070a002c0090c222ccc2ca83e51e423a84597800903d22ca435f8d831b321e946e2802d1c9a12640f88b2d03e62cc459587f5000e18244b384c91e623ad45918d3514960f5c1ea83b115ba167c2d980050dfe01343f9850f09f60d9c26d86651dba10140c283871082187401e87bb004219f43e8808710a6352c23d8bd711761b9472b843b14fa213459b802a809b00240f98b2d03e2001437f802d165601945918a4b165e2ccc29283e516621fd400381e91652182436484c91452013420283db065201441c380750bae00f445288a113ce118c32882c50d46094435b8a6f144220dc16080ef14e500ae1c5802a810f0afc48588fd058203bc3a140059d4200240f48b290d7e360c6cc87a51b8a00b472684991a6a0f5c1ea83b115ba167c2d98b331e422cb45958eb51ea60014287808708f622ea043cedd0b2a3cc421d87c10cfa1f4441184850e661e547a58a7f07162134764895911da3992002cb2d00a62cbc5998b3100ea228c152853b114a2c8c0048b2d00ca228423183e50982001c0f48b290c1213242928a290bae00b45958a4b0fea1b244b380b304ca1cc440b8b1104a2052434d85610e3618d441b8593000a238c32880d503be077447c87a30b0d01de226884e80eb2cc459981e916522cbc2928a29000e2f340168b2b165a01943fa86090d92259c2648265162201dc0a486310e361c8441b800300e901fe47286ec80ef2ca4304869b162101d659783e50a4a235430d857f05622804317842e805b00240f88b2d03e6001c59889670992003419e857d02ca1fac1568b2f11162ccc145829509f613bc224844d089e00b401d84a706ee01d412c860d016a2c2c22f8618805b00240f48d8303e22cb40f9806502ca2cbc003833d16660a2c28383d507622ca435f8d990f4a371456e84ad001a126c7a985951e422cc47988d3508f622ec2e3802d1cc901d619f83b90615019600480071e622cc40be816302f63d4c7908b330b2a3ad459681e916521afc6e28d831a6a0f5c1ea83b115ba36643d284ad00ca2cac72689670fea2c8c525806702f208ac0f989630fd601d44458b2f0a4a229c14b89b71cca1f2c29d859f1d4216cc3ef84c11dba11ec45d88ed12b20e6c03b807f025a0f0473c834d06220c3c082407592ce2cac3fa8b231496019c0f48d831a6a0f5c1ea83b116521afc6cc87a51b8a2b742568e4d0b3e3b747a981f10d923ad404386bb128e11ec45d8e570b6a17943dd867d0fa2208c24287330f2a3d2c53f838b109a10ec74f84db00e9021e4b387f51646292c03381e91b0634d41eb83d507622ca435f8d990f4a371456e84ad0b3e3b747a981f11d6a2cbc75084db052e14942d989b711aa15fc732847b075e22ec47640758a4a23542bf8871119a232446786dd0429019e2c0896a80cb165476e81f312c60ab40bc87eb02c634d40bd8f5316fa360c0f48d9903e213247988dc502ca004c1458e9f0d76143c27d843f08f606bc45d8d4b1aba171c5eb86e50b6629f43dd8e590cfa1b7c033402b94fe3aa47a58ebd0eb625bc2428f250055018e4458663118615fa030c1e904c22cbc11f801102f2136c425888080bb16041e84037874a00da022c8a50c0500b635d8eb509b63a7c2d987bb005900d6472837e805b226435d8eb51dba19f43e8847b11762064426838b14fe3d2c3ca8527090a1ccc012c581017500566ae8d5f03b200ba008c17503e208fa003cb2d000e262c59680b3005a005459581c307962854087805304ca2604594801108b21de200acb2d002a2ca4003898a802b2cb436b8011000e262a008c0091b8a33143088d3507660f342a782650166001c2ab8d83104e2b741f68d8d168a) (ReplayFast.packedGroup 6 0x45201bc047165500ae06180cd0aad00065978b33006a2cac14f83bd00122cb40068525000607a436982611646001c5988967000a004411f806103fe136c07a817d11462b5c4258689136e000416783f10d8628d43e4802b0fca0abc533825b032e14f45da864b131224643d68036806b00b4004800303d21b4c1308b23000e2cc44b380050fea292c4b886910d16279c376861f11ca2ef401a808f16e100d64f68558806700345158b2f053e0ef41ce873b075200ca016c009000607a43698b23000e2cb45988967000a18245728955005e239459988b1077e00b4595800d00860cac45286c50afe1174387880b002d00b6376804f0d22279a00bcb2b165e0a7c4a7803480072c8c0038b2d1662259c0028b290c122b944aa8017165600340168569005e239459980430656229436285ed179a15fc22e80f1064e000c01a4043965e2cac599829f0a4a0ef44638463141625c4425839d0d1222e45158a890c9a2e5c5d44035965e0ef4292829f0136131c1c98367075e00ce04e8322805f22845a3402b965e0a7c0068b3102ea23dc26d80f51016231c1f8802a805b00245968017165600340028b231652001c599802d005e099411f402f965e1494596800d166200140bd817500b2136c07a83f108e100b6597829f16522554572860916621b240f881f307b603c426d857d000200b401788c6802f00145918b2912aa001c5988967002e15a4027869113ce2d1c03f40178012001459887f51646292c01e8b33002e099411f4017965e14945258b2d16621fd40028b2912aa2b94003860912ce1b240788033065200344f38b4710362f342bf88e514761314505841d08ba0c9c4a685a9002d00ce0f981f1165e14945258b310fea2554572860914560f6c26d8001052e23944db803308c600d44b885dd0dfe0abc539403d82f605f44b8403392ce2294376402d965e0a5c2be802d005e118a00bcb2b0c12259c4c785991106085c10682cb123e005c31b402f808a10cc0de84eb055d00b61678b2f052600041de8609073a026c1f88085055e011453980350bb900ae1578432800b001459940178eda1dd45a040138c461e82002c0050abe15945c480071662259c59684c907ca004c5948261028e14fc5ee85710d0a2dc433d808f009600ac00b81630fed005e0098b29000a2e245988b2f004a2c8c5968013165209840028b8909920f945b8808f0ae20ac42b480071662259c47f8017026100ae025811305622ca444581c3120e2cac48a825d007201ac0eb883907720d5418e8302804b228c4538b9a802f2cbc29283e502fa05d40bc80dd09b62cac11a8a4b151e0f4a009c0090c22004a00acb2b016a02dc20286190afa0a5422f40139662001c009889912ce2cb400a83fd002e02d42028a830181005e0098b311116001c4b383e5165a132400a85710562173448a8009000a157c2b286850226113c0a38261002e070c5958817107224dc1dc8355064a2c4200ac009000a15a40038b3112ce004c6e28899165a00b43b3802512ce070c595888b0c120f9426480150056050c07b40259d3e070c012402d801200142b480071662259c00981c31b8a22644458b2d0afe00ac74f80258d763ad4727826f0a0e34d423d854f07622b742cf85b30f76009476e8f531b0636345a2843b109a0e2c15180328057259c0e18b2b11160054461832d118e1bda00bcb23000e00140098b3111320094596896703862cac006860907ca157c2b28b89099205d41108231002e15c434288050562044c52885f30cda1c1c38680690d1a08d200bc009000e2cb45988013000a15a44b381c3165605d400a8e9f0a0e34d423d854f11320094727826f0d763ad46e283b115ba167c2d987bb002e2d146c18d8c802f393c35d8edd1ea63ad421d884d07160a8c0194015801a222c29283bd053e059426d808114520e7c48a857e802700243088b2d002a09840098053002d00560598013165e14941f28009000a157c2b28b89000e2cc44b38b2d0992205c00a8767145219943f9802d165e149400a8a2915c62b3c56d80130d7e099400480050ad22cc43fa800712ce2c8c3f98735129a251450c8a4b165a3a842ca8edd17120904128803d16460f94017882102860f84095802a807b3ad40048dc51a6a0f5c23d854f07622b742018d831b1a2d142e385b31c9a10ec72b8d991ea63cc46a58bd70dca29f459b8ea901a23c82016cb2b077a0a7c017807902860f8421f8447096e1044158844f022620e434185cd063a0e944ad402b8a661a7200acb2d007a00ac00986bf04ca00246e28d3507ae00142b48b31000e11ec2a788a7114620f456e8403114a2c8c45084631496160c2af83e5165e149428a8d991d42165476e8f531e622cb475a8d831b1a2d142e385b3005a00bc7268e5708761f0479080d10cfa3aa40198b37071629f44268959002a193a01ec043165500be597881101e900b6196814300aa164a015c0090026205c003860907ca00145988b2d099215fc5e6861b056200ac59587f511ea00b427c85050d8e10fc500814910f6148438d402d80122cb40028013102e2cc4003857f0c360ac40158b2b04ca34d41eb8009000a360c1ea83b10d7e36640058dc515ba12b459880070c360ac42bf8ea10c120f944b38b2d09921fd4376873511ea11ec6c68b450b8e16cc01684f7087e))) (q (q (ReplayFast.packedGroup 6 0x371424e80270ece25f411886d5118e0174662826316c6001465a88f3076618bc2408813088a29b443a82b1055a2d6c2e9806d12c626f407c8ea9079617dc39a40278002005c2648b351652002424e85450a7225f436a805d00e2098c059893b0c5e095c124884f126e1f8c02f84dc804b000410c8b29099205e459a8aab111e001c0a38b7d08da15e43b081fb055a02344b140199666000459880171e622cd44518ea1165e3ad400a8b2b03f2393c004817b1ea634d41eb8dc5053e2cb436b85951dba00647908029005639943da85b3004a14bc1b980111d921eec33e87d10f2e0a0422a87951e9629fc1c5884d167629b456e847b0cb100960008b351342267c00b84c916562cbc14f88a3077a2df40ba802500ba16044b3861f00260cac36a860508ba202c4b180270726253c1568453115a1d84482402589922f7459582630166009425184a100b6006c4a786d90af900ae0008b35002a2cc400b8b2d1e423b742ca8b2b0dae3cc47508eb503f2393c004817b1ea634d41eb8dc51cca1ed42d9847b0a9e0ec456e8a6d167626f47548875168a360c6c64029965e00044f080e912c614bc008807b1651009601b857a803313245958b2f053e0ef40bc8b7d00022cd4236876715b61d8459482ad028e21844b1844303f61274040806f006e10343714017966a228c4ca8654802b2c8c525817d16621fd40bd8001166a25c4518886516660f644d085db11462cb400a8219128e2ca44738147002e098c58183cb009203e4317801912c50056004800102fa05ec7a98b23166a2cc452587f514623c844b88f31166616547508b2d002a3b741ec8cb50bb626840098cc51a6a121c479886517ba098c2bb8d3507ae11ec2a7852b0d421e9c6e28add095a2acc2d98e651d6a360c2c88819137a3aa44958d4b029d00661568444802f239439e40159cca3a840008b351d6a2c8c525800902fa1fd40bd8971166616547988f2107b226842ed8f531a6a0f5c6e28b291b321afc76e8cb508f6153c20183b115ba2acc2d98013198a23cc2958b45103226f4754892b14fa360c2a1401391ca1eaa008c2011669001e59a86c910c220a428940059aba15dc0d8881c80072a0438a4001801200043088b22800300240088b3103d21b4c00280150002201c4cb89ed1499000600a80091dba001c000800300222cc4445800512ce07a436982610d762cb475a8013032e062457f86fd0bee2ccc00b860d0fda00aa00bcb2b1c9e09bc36b8e650f6a16cc3dd8ae50a0e00246e28d3508f6196456e8a6d167621341c582a31a6a11ec5728ad71ea6371479080291e4a25bc75e8ea910ea204c6a58bd68027001400a8ae5000e00445988001111607a41308017000e00240018b2b00222cc44b38001111607a43698013063e0cb4002801515ca2b5c56f8edd04c22cb40068eb51b8a0064306802b1665006648a890d1656393c13786d70baa118c73287b5063e0cb43618d9b0a0e3d4c35d8d35003211ec45c8a490cb23c84012863f15ba3a7c53685b316761eec426867d071600a4792896f1d7a3aa443a89c71b46360c6c640178b72023c5b84015800e2cc44b380011116004c00280150336066440389970f86174401680e0802b001c00881e904c20054047860916e1005600380031656004459889670002222c009800501162cb400685b9002a065c195861f11322bfc387841b0bee202c59980171a6a058c01d84a70fde0c0200bc0010d763ad40018b2b1c9e09bc59686d71cca1ed42d987bb001200440f486d3000a2cc444580070bfe259c2e785071dba371423d865915ba29b459d884d07160a8c23d8f531b8a3c840148f2512de3af475488751026352c5eb4015800200240018b2b00222cc4445800712ce004c1308b2d063e0cb400b803b0c1a00545994017800e00240018b2b00222cc44b38001111607a43698013063e0cb40028a3b1c9e09bc59686d71cca1ed42dc8915011617fc2e785071dba3d4c00686bb1d6a371469a847b0cb22b745368b5b0f76006445c8f210cfa009474f8b3b109a0e2c0148f2512de3af4754801710e900b645e874880572cac01d8014804b2ccc59584db077a01040184019863e194423185d50d86022400c8a67007d005e23d88131a962f5a008c0090c22004200ac4a7002900465948001000a001c5918b3112aa259c445802f1132004c18f40038002001c5988967038500060048611165e2cb4004800304c207a40168b330a4a00d4595800d077a0a7c00088b9006e005c1b3836909b6258c04e8a2b0022050427b8b0d0c9a135c1c9802b05fd005e5978b33053e0ef4292884b0d1226dc515864c80032cbc599800303d22cc40128009000200d45958b2d001a2ccc016800303d21b4c1308b23000e2cbc5988967000a00cc27b836706d2136c4b1809d065a050458681fb09ae023c2dc801710161c3c30f88e5177a27b42ac4017965e2cac1de83030056005a019c009000200d4596802d000607a41308b23000e0014019808f16e100ce5998b2b001a212c5158b2f0a4a0a7c4db83bd0d12026c2b281e90da6098459889670b720ea41d683a5007a2cbc2928b2b053e26dc1d283ad07520ef4344884b0abe15940f482611662202c492894f064600cc09d8209056224cc101403d92e200f4387861f016a2ef41af881710ca213c3f1869902ae) (ReplayFast.packedGroup 5 0x1fd400582610006091c0008b351146001c00289d511ea1d9c05a814700e5002659680030016058c0008b35001210044ca814709922f743f489c4801302cc5988b2d000600240058261048e058c0008b35126a08ec12081e503ce005c1308163028e13243e288a30c5e17ac319844107ce0aac53b400b8016000400b8b30801700045948219165e2cb40008b3516521b1c0018adb16661e04005899f1342003400f802101062cc43fa88a311a62a8c0088351165e15fc30d88e5179a0ebc216865f04e6248a008c0b304ca014c2948bdb130100360008b35001610045968003165e2ca43638b3315b6091c0068b311146200c57380b3141d0036264801b0046014c0b18265001d002e0008b29000e2cc2001c0030002005c59840039666000c5d083e7165a13242008b2300022cc40058261028e001c002876708820aac0088b2d0006002c0a3800108022cc40028b3504c2003428040119656292c3fa88f7116a015c4308b0d0152080a005cb310006100400080071651000e0018b32800f2cd456d8005802a2cd2001c005165a262c0008b31002e2cd44518edd1d6a00246e28b2915b611b44cf89a10016000459a8b3111462ca456d846d1342267c3638219165e200c0088b2d000e000c7a98a27002601c400c400380022ca410c8ea1165a1b5c59a81f91cca1ed42d980031c9e2cc479080170b2a3cc476e8eb51a6a0f5c0048dc508f6153c1d88add14da2cec4de8ea910ea2d146c18d8c80172cac3fa8cb5002633144798d831e6216545948f2104323a8469a83d708f6153c1d88add1b321afc0058e4d093214ac5a285c70b6610ec3e0867d0fa2395c5918b2f0a8629f459b8ea91d7a23841c58a7f1e961e7414084550cc20b64792896f16ce3b24765878912360ea44298d4b0911000e0008b3516520864597800703f22cc44518adb08da26844cf8f210d8e200c75080111b32005c59685951e623b7469a83d7001237143fa8013198a01c45b18cb511e60ecc295854f0d422d1456e85c70b6600647a98e651032360c001401981662cbc1de8001166a2fa424f801d0ace020c153807705a5000e75a87c1137a19f475487d108ee1e5c14084550f2a3d2c53f838b109a3b2476589590752246c2bb8002802b228c2364007853e2cca002cb330002006410c8b29166a223c00a8b2b02ea34d4598801705d22cb42648bdd004a267c002801b00960d0c00383bf15fe1b644b1857d072d001e595801b00720d0c181880b0afa004c36c400580022cd459581f90dae3ad410c888f05d2009473287b51e423b74594801709922f7400481791556001c0a385951e62393c0bd8f5316fa)) (q (ReplayFast.packedGroup 2 0x2ccc00582610006058c0008b3516622cb40028009133e00341318581000d0036200899509922f740a387c500a6003a004cb3100022cd40028003048e058c2b680b31269001e4bf805c800b2cb4598800b0006000459a8b2f0f021fd40048263000a267c4d08012800b2cb4005800904c6000c59787811662) (ReplayFast.packedGroup 0 0x5938b21164a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081000804000000040001000000000000080044000000810000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081000804000000040001000000000000080044000000810000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081000804000000040001000000000000080044000000810000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 59, 86, 90, 103, 156, 174, 206, 215, 228, 235, 250] 0x400081000804000000040001000000000000080044000000810000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
