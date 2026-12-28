import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233448851)) (.fork (leaf 0xde1a433847) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee1cc33857) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbd5732e4)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21bc3584f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12223c46889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xdbdb024a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae34c63897)) (.fork (leaf 0x1d21c434865) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23bc678af)) (.fork (leaf 0x13224444809) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x121812)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1d239471865)) (.fork (leaf 0x1e61ec39853) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1a233c668cb)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644a889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe5dc4250)) (leaf 0x1be3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a472869)) (.fork (leaf 0x102a03) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc4d82302)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021c437831) (leaf 0x11161b434))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xe05b9370)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23646b859)) (.fork (leaf 0xde1ac2582b) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f63dc79873)) (.fork (leaf 0x19a2744680d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744a88d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12a824)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc157b2f4)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c457891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a62cc49883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12681c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xde1b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2b45288d) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x114a27)) (.fork (leaf 0x19623c45883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x122894)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738e3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762744d81b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x1021fc3d83f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x114621440))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e27c4b817) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe35bf24e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21b435865) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124898)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1d239c53867)) (.fork (leaf 0xea1942a835) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb8569236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x85)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12b826)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635469893)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xbf57723a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1a224446889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15a29416825)) (.fork (leaf 0x1da2b45582d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de39c6786f)) (.fork (leaf 0x19226444809) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xce595242)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61cc29833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4e89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe6dc638a)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 8 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x116a2b)) (.fork (leaf 0xf61d439853) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12789e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10ca17) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2444788b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd5da4246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1ea1d439835) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb6565234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e460881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xeddd4254)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e23a473869)) (.fork (leaf 0x1021e42c839) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc357f23c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619430))) (.fork (.fork (leaf 0x107145) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdf5b736c)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3184b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c336)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ca31452865)) (.fork (leaf 0xf21d439855) (leaf 0x138840))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xb255d2b8)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe9dcc252)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x18622c41803) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xca58d240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da394668c5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x114197) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe45c124e)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b634c6589b)) (.fork (leaf 0x1da1b435865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1b23542c855)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf21dc39857) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae15429843) (leaf 0xba56d236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4f01e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf15db256)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7506a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x13b846))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11d80a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21bc3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf61cc35863)) (.fork (leaf 0x1622bc56831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16224447889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdc5b124a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21a432829) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19224444809) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xcd593242)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ca38c62865)) (.fork (leaf 0x1e61cc31853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe65c5388)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239464869)) (.fork (leaf 0x1021f43d875) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11f88e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x114195) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe0dba372)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646a859)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x107607262))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd4da2246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb5563234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023f478881)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd219422825) (leaf 0xecdd2254)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434859) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x11e88c)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1bc3382f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x103145) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c457831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdedb624c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61b43582b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2b44682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4768d1)) (.fork (leaf 0x19a2744688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd159b244)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da39462865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1298a2)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf21a433849) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x2022043c871) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x120890)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1e61ec3b873) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10c147) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x10d197) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b435865) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a844))) (.fork (.fork (leaf 0x2a0340380600a213826048) (leaf 0xb956b236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf05d9256)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 56, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c457891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13625449883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdd5b324a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xde1b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17a2c45688d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fe3bc678af)) (.fork (leaf 0x11e23445883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xcf597242)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1d239c728e3)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe75c738c)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x12f82e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023846f8d1)) (.fork (leaf 0xea1cc31853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141852))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd65a5348)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20238460881)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xee5d53a8)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc3d802fe)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x108a0f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xae12423843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1aa2744a815) (leaf 0x145683504))) (.fork (.fork (leaf 0x10815d) (leaf 0xdfdb836e)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b235c64859)) (.fork (leaf 0xf61bc3584b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xd2d9e33a)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeadce252)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c4b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x18624c41803) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xcb58f240)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722644b889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21b43282d) (leaf 0x133836))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xd219c32863)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x11018f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12581a)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee39c63867)) (.fork (leaf 0xfe1dc39867) (leaf 0x125643484))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbc5712e0)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x5d03a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433827) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x73066)) (.fork (leaf 0x1ca29451825) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xee1cc33837) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbdd742e6)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xde1ac33863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xdbdb035e)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x1308b0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15224444809) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x121892)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da39471865)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1be36c678cb)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b22644a889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe65c5250)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235462895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a472869)) (.fork (leaf 0x104a07) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11f80e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da394568a5)) (.fork (leaf 0x1762d459893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x10f195) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe0dba24c)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2582b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2bc5582f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd45a1246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc32835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023f47c881)) (.fork (leaf 0x13a2544681d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e43b839) (leaf 0x13c848))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e80c)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x102145) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc48831) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12689c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61b43584b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023c4768e9)) (.fork (leaf 0x15626c45883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xd0d9a244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x10114b) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10ea1b)) (.fork (leaf 0x1b627c4d893) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129822)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x120810)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ce394718a3)) (.fork (leaf 0xf61dc39833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x104147) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21b43582d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd7da8248)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8d6a236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12b8a6)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433847) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x610a212422843084)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee19c2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xba15429845) (leaf 0xbfd782ee)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc54831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdcdb2362)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1d21a432829) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xea1941a825)) (.fork (leaf 0x1622b45288d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1de39c5786f)) (.fork (leaf 0x1922a444809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xced96242)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3a472865)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13783e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe75c7250)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ea35462855)) (.fork (leaf 0xd219c32829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1161bd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61ec3a873) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1622bc568ab)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe25bd24e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b23544c859)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4888f) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4346)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de3a473867)) (.fork (leaf 0xf21d432835) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c460881)) (.fork (leaf 0x17e27c4b81f) (leaf 0x149862))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xee5d5254)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23a473869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc357f2fc)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb824c)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xde1ac3182b) (leaf 0x105603262))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44888d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1131ed)) (.fork (leaf 0x14624c41803) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xcad8e240)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x13683c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3946a8c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023e47b8d9)) (.fork (leaf 0x13225c4a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c1380)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfa1b43582d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c53867)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbbd702de)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x5702e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf1ddc256)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc33857) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11d88a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c440871)) (.fork (leaf 0x1822c4578a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdc5b1360)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xda19416825)) (.fork (leaf 0x1622b45588d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x15226444809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xcdd94242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e61cc31833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe6dc6250)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 8 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239454869)) (.fork (leaf 0x1021f43d86d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc658523e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13583a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc578a7)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x115195) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x12781e)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10760740c))) (.fork (.fork (leaf 0x10413f) (leaf 0xea1942a845)) (.fork (leaf 0x15e29c4782f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x11318d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd55a3246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xea1cc2a835) (leaf 0x139842))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4d897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xed5d3254)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c72869)) (.fork (leaf 0x1021e434839) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619268))) (.fork (.fork (leaf 0x105145) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622b454831) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b724c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f45682d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xd1d9c244)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da39452865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xb1d5c2b6)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe95cb252)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21a433829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0x14622c41803) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc9d8c240)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba354668c5)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee39c5b877)) (.fork (leaf 0x110197) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc037e)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be36c6989b)) (.fork (leaf 0xda1ac3282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x9611421803) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e27c4780f) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce38c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x4e01c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a864))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf0dda256)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc0d7a2f2)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c457831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13625c49883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdd5b3364)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xde19c17827)) (.fork (leaf 0x17a2c45682d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1de33c5786f)) (.fork (leaf 0x13623445883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x122814)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239452865)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe7dc8250)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21a433849) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61d439863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe2dbe37a)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1101d9)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x124818)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ee3a473867)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb7d68236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x5)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xeedd63aa)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc4581300)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021c437869) (leaf 0x11161b268))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe05b924c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f23646b899)) (.fork (leaf 0xf61bc3582b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2744680d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439835) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x11a804)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x2023fc78881)) (.fork (leaf 0x1422744d895) (leaf 0x148860))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xeb5cf252)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c698c7)) (.fork (leaf 0xe21a432829) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23bc738af)) (.fork (leaf 0x18628c41803) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcbd9031e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ce38c51863)) (.fork (leaf 0xf61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1de39c678c7)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1b22644b889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc35867) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xda1ac32863)) (.fork (leaf 0x1822c4578ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11318f) (leaf 0x142854))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xdb5af24a)) (leaf 0x19e31c61847)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c53867)) (.fork (leaf 0xfe1dc39857) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xbcd722e2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c828)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x398c2798e6487731f8454987de876f079c26b43b38f562b043d4422b9ce608ac73a43b1862a25b21d7c61b0db50eb630c8a0287571acc35881f887531e6c1ac41b9837227ea1cfc66f155619c21cec7e70fd2284a1cdc78514050e663bd87d687230fe453383fa86db281c0f384e309a50d66409889d10f50d5e35689ab0db50d5640e81f886a31ab4503434f8456146a1a6c4cf140d0d1e10186a70bfa17da19ec98b12dd0ce64fd86170cdd0cae1ba837103f50c9e4a38949064b06cc4fd43239386260c49a89d8864300244e489431346277218fca0712fe266418c431b8fb62afc3ef4319940e25d45658970862b22ec45e81f886271fac3f281fc8623156c3f587ae861f185c45e85f6861b03cc07a81fa86130c1c18281f683bf27fc41781df10650c06181830103ed0bde74a8ea485170a2c67942f5851633c2178c28b19dd0bbe1458cec85db0a2c675423b8476302a175c23b18110ba611d8c0685b708ec60242d98476300a12fc25f17f90b4e12f8bfa85a3097c5fc42c984be2fda163c25f17e909b61368bde858b09b45ee42c384da2f6a160c26d17b10afe1368bd6857b002c5e742bb84f22de215cc27916ed0ade13c8b74856709e45b942b182ba2d5a138c271168d0abe1388b4484eb09d459c427d84ea2cda12ccb2904fa096458d42ad84fa2c5a155c9f10ed90aa64fa857a854f27cc15742a3940626a43c18900854327e404582998746039a14bc9fb0cf22a4c33b42938ec6244c3cb428f81d627e2146cd050f0a341a145cce7000233a213dc1af13f505364f98247029900e64fc80e7007203b213bc06b00c509be5a78b5100f3167403c89fe84db2f4c1018bd484bf2fc45f982478c3e280a11ecbe114922f8a11dcbff0432300211cc5d113f9037e5df8bbd172229045c940d3974e034c5d4400b80162ee45d38ba902be002c13582791772037c5b48b791712002c13c815d1772037c5dd8b9f17422e445c98b8516ee0a2c5b3415f947e2df206fcba9174e2d7c51b8b6080170a3406f827916f609ac5b6827716ba09c45a6815f047608f4123825f0472002c7518ea115b9002e0058aea847308e457c425f84da2c0a123c25f162108f61238b20847708ec598415f84de2cfa06fc27904d605741388275171a2e3c5be8b7916d22dac5af8b6116b22d1c59c80df04b208f458c8b1b162a2c240af8b0681bf2ca45918b2501be09ea146c27904d605745d18ba517222e4c13f8b8916f22dac145cb57169e28c45a8427f97262e4451e8b7c84fb09f458281ff160d09f611e8b0884f717a44fc427996de083c5b8426b82ba09dc5ad415d84f209ec1358259047a2cac5968b2516322c6c58a8b0902ba2c1a13dc275167509e61388b4884ef09dc13a826f167909de1388b4a84eb2ccc0018b3484e32d041008b4284df08ec1358b2e8477091c11d8b1e848f097c1238b0e84bf09b412f8b0084db09b41378ea11d3e2b6a137c00b15d109b611c8af684d708ec12c8b1c8477091c11d8b0c848f097c1238afe84bf097c1358e9f1d3a2b62135c00b15cd097e11c8af484b308ec11e8b0a8477091c11d8afc848f091c12c8e9d1d362b5a12cc00b15c9091e11c8af2847b08ec57d823d048e3a6474b8ad2848f002c570423d84722bba11dc23b047a3a6c74c8ad4847b002c571423b95e208e64f98aec801727bc56f400980122a34005423180122a2c005422b80122a24005421f80122a1c005421d801229ec0054007801229940054005800a288c0034219800a2884003420f800a287c0034003800a287400340018002286c00142038002286400142018002285c00141ff8002285400141fd93ea27c450741fb93e627bc50641f993e227d450541f793de27cc50441f18016278400441e1937a002a0efc78f000d06b63c6800683571d1400541a98c66001a0d1c631000d067e3178006831718ac00341898b8a001a0c3c5c1000d06162de800682ff1644001417d8b1e000a0bdc589000d05e62c3800682cb161400341638b02001a0b0c5530005057e2a7800282bb1534001415b800e15140024159800e150c0024157800e15040024155800614fc0004153800614f40004151800614ec000414b800614dc0004149801214d400541478a5600220a2c5170011050628a8008827f1294004413b89460022094c49f001104761d8800882370eac0044119858e001208bc2c300090456160800482270afc0024111857a0012086c2bb0009042e15c800482030adc00240fd84f60002072c2790001038613b800081b709d400040d784e20022067c26f001102861358008813f058c002409d82c2001204dc15f000902660ae8004812f056c002409582b20012049c157000902460aa8004811f054c002408982a20012041c115000101f6050800480db0274002406781360012030c0990009017e04b800480b7025400240598126001202bc09100090156047800480a7017c000405180ae0012027c055000901360298004809701440024049809a001201cc04b000900ae0248004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x14d601a89f68a67390c13f8e44890b22e430086a704e50e9e45383a713f1021610080850909047e10181730286047a298c0010f461df43a84063840201a4031452f8baa27f224dc001093514b610080a5010a018a21cc04113f615e421c4401940e138420043cd879a281a204c20308110996131826485270014149430f84060c3a295c36b146a0d92294c191148a064a075c0eb01dd0d1e45e83468147083c05144d389a6281a26ac4d5140d149e33a89fa8a4b19dc4fd432f865e27fa290c0010ea1146e10f89568a33240c50145179216280a28ac9051405144e4808a028a232424501450d846214a2064c0c913ed142e41a89fe8a1320c44ff432191420c82140c0010501141e04689f50b65140e41989fe876b080c08f432d865a27fa198c33113fd0cce19989fe866f0cdc4ff421d843a0ed2280c20100c5030e06189f6819b03344fb40c5818a27da063c0c713ed032e06589f6805b07fc01641b5836a27ea253c21f094d06c60d889fa80bb000c02e446d88da2812233c467140911ae2358a0484e7080c2fb4007800e09ca237c46f140913f611889d889f725d450340098012277227bc96d140d134638b89fc899b25dc50342c392e6281a074c0e913f1039e07389f8856f13345034275801214ca0afc2c302be2f1c5e48bbf177a037c15b815f178e037c5de8bbf179217b45d48bad172e09d411c8b7c856f27dc07d89f9174e2eb45cb82750bae2df20afc4d1056e2ea45d3815f056e2e9c27d84d109ee09d45cc8b7f0566128413782af04fa132c1568b13144e2c5227dc2b7174e13444fb8b93172e13dc13a415f97222e5c0af827489ef02a45be44219b4e10846d444f385960b340fb448f940e26ac356848e89df27ec0b9814304f513b64fc825d0082039a274cc410d0a310a272c3c303ed03b607689f88997132c59342b7856e2ec21ddc3bb1cd1137e1dd8e6689a30adc5d9426f84de2d4a250c4a116c5133e33889fa893332443788c92885b369c42a8da887a31a4c0ed81fd000a07ea1c7cccd04c6332a15ecc9f1922298c64942b99aae1fb46ac42b193ee031451d80c284ff25245014047808e15dc4fc4279862612640fe41b7836e27ea136c851109e284a135c5570f55098e4fe826b04c61cec4fd426b8e7a27e212fc3d1140d08f64fd861b085908ee09a843082bb04d4127818e81e30e3c42a89fe81a7202440281f881a327e41478a3501e102ae1b9836f1421002e11e84cf0476097c1388bef04da0ae4158800b02ba09ac13c8bcf177a2f445be827f01a22df45df8bbd169e2d4405585df13ed03465ab8b6b01a62df45df8bbd16be2d8406885e713f1034e5bc8b6716ee2e2c5cf80d317690ac61588b85057a037c5cd42b9857a037c15c8b9f176e002c5e844cf82e2306211ecc2b1852133c11e8c1a899f09c45f582d305d60b160b88c1684e30b1426782b7176e09c415c8ba0899f2f3415b8bb1174e2ea45e58bbf14862ef215bc271173a2e6c13f827584b22e02138c25905622e1a12cc2b7099e1344138827509960962268c26f16a9133e2508b648997132c4fc8b230aee2c92265cb23008e2c92264ccd9000e336a262cd13000a345225bcd210f4e348a258c4b113f237541d38dd28963374c4538dd4895f38e42178e3a87770eec73284e51cc50eee1dd8a06895b3a141188e8685773a340048e8e85730ac45c582bb094209ac5b442b1857212b413782b0895b12845b3426f969e09bc4fb807716a105c66068c0f02e22812146c28d140501ce039806f13fe221c4fb44a58c361cc437144a393f6070401d832489432d7c0468b6087572ef45df85f50be607f20d9c61b0e620d5a0d7ca0712ea25dc40e83aa811f27ec0d7808f0365127e10781fa893b0f0414283fe89370a94165828089331d843d944978dda1bac18944419c36110470e449583b60632247ca0712da2b1c4ba448d89a2281a085c36102160d9a245c63f13f907960f181e503ed12260b58487825a06f40ca448583ca018a023c579008e27ea240c47707820fd223fc3d707aa07da23ec47308f6284223cc7fb100207f2234c9ff0ece220c403898508cb20bc4ff443d89c20efc26b422f845e07ea21dc075018910e64a3842c886f386c48b8e1c886b219c43581fc88672a8443d4431841228b4106442f88f22812167c2cf08d510b633789fa885728142368a6f08cd0f3617d83cc8853226c4508a12876f14141db4355903e0d52213c6ab0d5210963cf81f88777398c73283bb131a27fa211c61b14051086431885d03f9107e3ae84f1065d107652681b488371bf45094419988e3172119cc910466324a20bca030c321032077c0ef13f1105641b89fe88270efc1b644118c2a1b6a207c4471421103650189ab062a102e4828abf121110262ff85f6880f28142328a7f08d110162328a048807393410f8e4e88030efc26a43f39b4e0ddc6d443ef9c36387448e891f03f90fae4fc825d01e10fa607889f881d727e451980ea811b02342d889f887cf35ec6c843e59bbe08746f043db9cde0f6a1f1c3bf09990f863bb81fc87bf173c4fe422b845639e21edc22b1ced0cd619a89fe87a724444878a12868f18dc30b834687a3135452f84ca879f241c50143cd89c2133a1e5c4e703ce13421e4c6a10bed0ebe4da83ae866b0ccc5338334877b27ec24983248777)) (q (ReplayFast.packedGroup 6 0x187a0d1c9fb0c2214440d185248cff37f4707429193fe1da44f782908cf7023436d4679858a0baa0b2c9fb047a186c0b2467798821a4c621467598d231c20cfc9fb0c1e1b8c0cf85248ce706140fe46718266081a337c0f513f110d664886ff192506266d384351b51061e0c481870a0519ae09983fa8cd31d64290466780fe028a332c7db157a1f72331cc410d16310a330ccf5051233da32fc28503ed19666e385a31b91195e67a876919ed17e62fc827282cb0594292463f8af6165c2be8dbf0b020bc431f464d8dd21932329c1fd04f21d84310ca910f61043e375862082132efc5de8109021e07ea327c27303f119363778a128c97367c6d8406580ca1402324cdb11b7d191e18981fd0eea1f8231fc5851be618cc70086359c26388a078c0f103f518ce26584b10456152c16283db05d518c637681fc8c5f31c464245c18b822812316c7ad156e1eba315c6ed0b561b82314c60f0dd61b8a0bdc7670f5605ec3d94627940a11dc215462589ce0ada311c55d12621eaa310c6130dc5187e0c88a47032d18764ff828706e20cda305ca070a0a097a2cec3130df21672303c9fb128e08f2302c6430c8207e2301c5c113f617de32284668beb05b40fb441f883e27fa205c40b140517ce31e863b03f117a64ff8595132e178a2f3c63b0811178e4ff87670b2517860fe83130eee1f822efc87f11160f4a2e9c8b1116607e22e8c75b0a4117363ac85308b8722c42e1450f8a0a143c27b41c7838e072c19545c7922624540fe45c58eb614c203cc07913ed10764fd841d0649170e3af85308b83119c52b846e89cb0f04272443b93ee093c21d45bf9356280a2dec9ff0b52169403883348b7704bc0ca43cb8796281a2dbc1ef03da07da2d9ca0709c607a415b45b1850a0a022d4c1bd03820caa0a1c1430769169e0c68a53031d16960de81c103f5168e1cb889713fd168603a89fe8b3f22dc45c81f88b3b0e7437983128b3322dc3bd85208b2f36c46d983f31b3635fc6c4459393fe220c232459193fa18e438e84d08b1f176c4fe458d8cae19242684323848a0812118c88b04621c9c191457f93ee033451780c68aa337ec70642ef9bde372c17745499b5636ea2a3cd851b3915166c28d968a8735746b945419a66351a25bcd331a990e3e1c784b68a7f325c655453d992e32c229dc2d9190114e66368c808a4731b464342c7858e31720b8c1711871132660f8c38898b05c461942ed983e30ca164c2c90a923662164c2c90a8e361a164c2af0a8a35d2157c28d0992357a146c28d098a3522146c28d055e0b241768cfc851b0a3469a42af8a460abc2a18cc28a4712bc2a08cac895f12b429f8c98895b0b6429e8c8285b30b6429d8c6e85b30b1c29c8c5e858f09dc16c8c4884ef05c41638c3484030804009830104ed05c615f817118410f4634581d307a10f2632088b30406185c30083c8882f05440a58416880725442bf426993a61dba0a7c269029d099e291826684b309642a8427d84b22eb413e84af17890afe12c82bf095a2eba1ddc40307751536201854c8997132c2a6458b9c3238a22c4ce171c51161e70c8e268b0b385c71345839bea381a2c0cdf51c0915f66e182f48af736946db45799b4636da2bbcda51b6915d66d18db48ae335ec6c9456d9aa635a22b5cd551ad115a66aa8d6a8acf0ba469f428b996e0a2a2b2ccb90515158e6478ca28abf32346514559991e32922aacc6518f1002e0058c548aa7002c6294551975a0afa12cc55104b22e0a2a8cb7f17310aee73e82ba85d739ec15d42d39cfa3a02162ce7b1d01057e0af8c3c855b057c61d400b82be002c61f4271855a308a0afc551058a0bac169815f04e22fb22a8c2ad184d153e1568c24857739fc15d422b9ce208aa1ddce610775153672f83ba89bf397426f454b9cb6137a201ce370805132e71a8402896338c426544a19c5e128217acdd105e90bc66e782f087cb37341f284b11bb10f961f28de48a93360c2a3cd710a8b356c264cd45098b0a3469842e99a060ba216dcd0105b50b4667f82d0896f33ec164428d85da12dc2628cf9051a3422262c4c51a2d12de25b8d248517332414542c1998e0b02159ccc505650e3e66082ae85db150c17684c9197e0e3c66744c9899233722a1cca90a83325429fcc7f0a7b31ac29dcc5b0a73311416ccc31058f05c460e42bf978609f20b8c4af02e20b641638be517820afa0b8c171182112be5d584ad96fe2e52137cb1504dd0bde589826e85770bdc15d84ad1d150aee15d8e9285ef0bdc25784ad1d1112be15d8e908807100c72584af1c81100e2018e548997132c72484af1c7d132e2018e528943128472384af1c7912862018e5085eb0bd42588ddc85eb0f946f442f185e212c46ed42f187ca379a177c2ef0962375a177c3e51bc50ba617482ef051a3442177c4c51a3d0ba625b8d2c85b70b6c174828d1a1d0ba62628d1c85b712dc69542d185a20b6c1468d0c85b7131468d42d1896e34a2164c2c905a20a3468542d1898a3462164c4b71a4d0a2e14582c9071e335a164c4c919c90b0617a82c1071e3352160c4c919c50ace17882b3071e334a159c4c919c10abe17782af071e3342157c4c919bd0ab615682e902be2fa416842ad82e2305213ec27d05b60b241608be684fb05c4609426f8566128413782af04fa0ab426545378abe) (q (ReplayFast.packedGroup 6 0x1b0e4fb8b930d851e4601981c10331199e1868666845f08b411744cf93f618444a384cf155a149a3c7c811102a07e2363c4750d8d0af665082bd18fa32123c6c2fb0a0a10f22d8c2a505f216c213ec27d086a07f2207ce1b1c3a11042074757862a1d5a3c5c9f7050a07663bf857e83ab07540ec8a108a03021c280477f814a029c0fb404d8892280c0fd891d00991a2639d8e008b9b1c8449684fc8b43220c2d084bc800f001c2e645dd8bb617640fc45d793fe0a1c03c45cd93fa17640e58315140503a60738a3b01d112f644788830665072e2ed89fc800f001c10189fd095612d4260810b0baa176c2ec89f903f2072c25e45bf935a25e22a9c39b0a5512f63d185210ef61dfc29541cb8bb6080c2ec81f90b9e27dc144875900f327fc19b8a2f066100f601e80ea80ef01dc03c41298d4a262c4bc41238d5a26ac4bc411d80060e040fd4007800e27fc403820313fa176c2ec81f914060c542e640cf861a0342041c08d011606ca026c00303f9001e4fe89d10a3a147c25584bd098613042eb84770aa6117c4fe85db040617640fc85d513f2173c4fb810b0f3e04743c58083024604a400385dd0b9e033c0e586590d11001e10486a5049a27f4337872b0ed616440268006825304a42cf85c5140504a61fd81290155048e2df812306551e2e09283b4800f098c00347898f0214822dfc083065616fc04983fa839719bc2ea85dd019e02843b5802b051d047610181f90f3e27ec2418a030efa0c543c485090a660ff419783f50232050408e8083013228440fd81cb13f600ec12d81b88edf261c4bc455388ee175c4fe89d10a3a147c25584bd09861dbc23185528f1322dc3b9476393f606d451481b68247048c1da80910411154e3b787a7040627f43c685530b9e27f22a9c7630ee21e3c4fb803313fa1a9410180830326280c08585db0bb21e240fc8315062e0fd44c386090eb6154c498878b12f11e3e1da81268ec71d8c19583b501260fec08585be8f1b1e1c4fb85cf13f91e2e47688e68f13177433786688f0f04943c2c24f040d1dd609583f48ee71e7c2e8448b891611aa3b8c1d503b202aa3b7c16d08d5095612a82068547251c151476d911e220c197476983f20c543c0879f0a411d563aa89fc8b7f27f435289870ed225e42df476b8b9e177433780cc8baf01d42eb89f68ed322bc50147658b1e07e23b1c12106551d764578757935225e2337c5cf0baa19bc4fb47558e6216423a8c1350325175e2e789fc80af0a3c02b80e68217176c1aa40398ea200e408581fa815302a42eb89f88ea726ac27b475193f203cc04080ec83b7310462181d303b607ea3a7c3a301160d820c8c18f012a064204bc207012e082a3a6c0f701f228421f1ca0709c20f8a3a5c06d00be08121d8ca0713560ec21cbc3970f3610ca361c0df057e03ec5d3432d93fe0cb4539832e8d2f139c1974659911e0e9c43d463f843207f2319caa109a1154e2cf85d08a670a242a98520898b173c4fe42f78a661b0a163c2f7185a27dc34b8b93098a27ec20c8709058d158629986590ac2359c6bc8d610c7d09c617b8c2f13f6306c0e28271186e312a2bec5330c65153e32c857c85df158432c82ee894314cc25043e58cb20f92257c2f70a9d0e3e32b838e85a3195c168426f85ee09bc2578cb085b7195c16d45678cae159a156c2f705591d2617b827082e309bc17b817082bf0bdc0af428d85ee195c137828c8a770bdc137853a895b0bdc13784ac859309bc32b82f705910abe13782f70cae0abc6b9474784de0bdc262474584de0bdc2578caa8e870bdc13782c684ef0bdc1378276857f0bdc13782be81bf0bdc13780de85b30bdc13782d9190d15560058554899714cc26543bb8a660eea2a6c5330a9912c629984b08b0715842c145818ac21602178c65905e10bd632c8dc505e91cf62b08df08e7715846f942898ed20a244ff473393ee03d401980cc8e57063c02681948e5327e41d180ed051e021c02181f68cd3032c51280c88a131df433445038a122adc28147278362295c0dc4723940a124c0ba8404870732441228c9286f70dec1c18a108e3727fc03a84f106591c5e50386ad135a13da389c9ab0c361b8a2f6cbbf0bda2ef212cc9ff1b020fcc12c47118b8e22bc205446580ea01dc23246a789e21a9a386c5331c2a1acc2c5854d09621b76115854b07b61c2a330c6dd155e1b6a2a9c7990f3a07e2005c2f70aa6002c0e28c2c80170ab40054561940a37ac1e28dec85ef2f8409a8be284df09bc34b89f70ac20bda32bc6570cc227fa32ccdc91b8e196444c89f68e173a0c15d470989d2306a383c03108ee1c16099818e8e0725a44b385128e030e4c1ca8a108b7706f42dd411b823a046c1b3461d8d0e18740fd40fb977e03ec5de41ad835a144237ec041114627e205cc0bd01720cba37cc0430def00c401646f38f621ecc2b0818f085d0e7e1cf89fa835b06b428946d988ee119a36bc09d03f519f64fd867d0c1e0a5a329c3130ca518fe6bb8d8f1b3e18fa310c6210f651b46035852c8d8f11c450846c39c2a162c31986b39c4a382470746a780ea19c234cc2470dc509f664886fb192509666c48d9b1b59037e12c80df04f91a5e17b803504dd1a3669b8d4a8d13032402580c48d0f27fc03883750669071662081c518851a166d383871b511a0e0fd85a50066) (ReplayFast.packedGroup 6 0x219a15ec2bd0e150bde15e82f68cf30af440d86788b37220442f859a8e1b220442f87c68caf0af4386456190360af42b042c790be2204163457d857a15f22a1c81b0a8509be42f888104dd15c640d857087cf206c1f3417190be05c229dc85f110214ea256c85f110212b2164c81b1102217c32b82c88e8f217c3a3474590be22043a2474390be22043a1427790be09da06fc85f01bd1066440841885b3220442f82d88aab22042aa400b9102002c6328c7a84570af411543db857a0f6a45ac81b1aed22b64408c629157220463048a9903635e2124c249037e06523a8c13309c60ffa06bc5fd026a1d4406b818e914f00dc01646318dd618c2452c12707690abe09984e307e90a36440881b10be0a342a18549055d1b7615e854d0db922661198c7c912f281c12f81e90611224664e8c690a712226440885f0e8e071420c453d8a7a0aca411c2c3159e208a443c119013e07ea090c12107691f7e50388070fbd15262a48d42857b280c73589b71cd9072664582bc838f071c0e480aa910b091412081fa8287049c0a1488198ae3164357c6af13f917b62f6856290fb01440fd484b9b5a212a439c6891c2521c650383bf10df281c28283cc8beb05bc2fa453f8a7e0e3a436c7770fb921a61b48a3906d5219e42f81db01fe1f1a106c4e3041921961df84e30cd5218e42f89f9175203ec13b46c383f21e3c290411f8256047a15fc85f057e1b0a42fc0a916f921763cc8d4e90b713841df83e314c21352335c4770cd5215e09988188797141417d84e7069a2a141e546a38d421a8c0fc4855877e158a2f6c6af13f90afe15f80df0bda2ea220ac9ff1106105231fc38110ce18fa429c03300920632428c0350f61210e4fb80f51085213e1598c9b195d0be617c81f690970f946fe46f386c229cc1b145358f621bcc29a44cd899a13da19bc12707e9019e1978067066d0ace32b82b2871f195c1c742c18cae0b022b2c6570ac90a2e32b828a851b195c14642af8cae0aba266cab1099918fe31f81fa89bb0a7414042f79c12280c1748e1305ee162c6fe857d1bf210dc71144d989b2137402f450d89ba1432423c3b5108b0c241a6484393ee00cc2bf483d8c2a121217fc2ff101627fa213c7a1084d16fe40985be844b11dc2354221844a088413d48398c32280a02dc36b00b60d823a8c5fd0ea10cf65038807067920de50389cd102613da031c1eb060e021c031470b9b1236842bd87cf0b0a132c115870b07b6152c2588e231c261a243bc8db10b2e20d62168d948ceb327c15e84990ce920ce4fc804501a120c618982790ab618b2103c4f1040d0f161e28a04847327ec2b78238905f1cc43e181f90c2a1b922cdcc7118e631a42cd82c6905b280c2898acd0a3120ae441879b086520a634d89fd15421d5233cc6571c12280c2918c9b195e0acc69b8d4b1ac235dc6c48d9b1b5a0f941748e130b1614e429f838f0a82150c2a282ef1bfe383c71284b1077608ac33c83db09be12842a8ce1f1c4210dc6fc8550809b386c70e891f0099209e35a85dc8c6f00140fe45ff81320ff22f8c14b02a218dc2ff86150be1048e4e681228e5f1c6439784d088f3355c23c8d58904b18641394823940e073427b4657997a094465d415f8cae057c4108c3682bf057c62748219882310c6178a5b1859206e6b78d6d05fe202c4ff404d9c36013470e45f18b3e193a2f7c5ef0be207f240cc075049e081c40bca5d0409205601a824f032d203e441888f097a044c1974625940e0c0431246f982de1be2100c77f0401104e2098a06900327ec0b5827a80bf070c0df8a1080ab017c036805501451ff660d84c9189631340e28c2d05d91fee3a088a1136200223fcc75901a614823fbc9ab0d3e043c31886e28e7736b46d7842d1b2a15122c1c075040d073617f880713fd07260e481cd0655160664882411925158e50384e309a515662b185591922324c6448a6318f9153e2a7858285eb0bd42c142d185ea1602159c2b305a10ab61568c4e8caf057c62845838e76160a174c73b1c050b6e16d865705d235023fac2db1a791e6616d8d3a85e3370417846678042199a065c9f701ea1dfc06545b189e607dc27285b08e231c4450141a38346280a094c807025118ce31989fc8df3029c37c45098f32142220fc759083d180e3018a048b3320642cc45c591621712100c00d040105a60208168809b112c02643c187820be4142849a8a07140c4ff47278e4e27ea3f9c6a10bfa18ec13945c3900a170a155c2890555132625784c881db27e403f80ec8fc726a426647df93160b0a3edc9ad05851f6614081f68253273409447799b7e0bc2340c60104e5145650189130ef21452293c1ad03f908e63408526815302a411c89f68fab27e40768a2901dd1f3e2a7858082d3029c0b486f68f9310dc50147c784ee1d0c20c81c51859015602a805904151cf66d683e58e7a36f41f2406d80ce01f4105405f80be01b410547c38d561aa40fc40ff8042007c5df8bbd021203fc4fb85ed13f1192632482f08a93355c5388d5885df152417747bd93f20e8c02280ee8f7327f431c873109a11ea621889f70b9e27f23d2c80b05f627fa212c7a10849134e50382b714ee134a3d1c9d113f91e764fe8a9909a11b863708aa70dbd19a633489f68f2f081c030820c8f2b31f424c8c8519351e4e27880750421)))) (q (q (ReplayFast.packedGroup 6 0x22b46cf857b08ee181c2308d2f1a6e352c4858d890b2e366c3bc81330ea20bd417b872b032a0f9404e892292ef0f240fc464f8c0a193a4bac8d30266240c0c7460793f61cc450184670c0605bc0b686068dcb2a5c37249738ba61dcc0fc497193f61814175496f910a08123e5c98508ad182e4fe85cf13ed181e18486070f96182a4b6c9fb0e6229bc3e087d30c0e180c21787b292d7139c17d83b68e7f217c39f49558c0a07e42b98731047902964fc80a512a917ee2fd82728c17280c12f894f0c3620b2175ca0313f6097c305894f0e6208f430d81650ae6174c3e181ac858b0b1417549679406186c24346118c2214624b2c24d0afd258e3728a970c5125863ca88f092bf037c17649119a9e23ee6b288ac91ef23dc47d8c9b0832001448845f19a5e17c24adc0630935256617d80ab06cd22a61e488a8907b17642ee86051079115e4578122809f281422b844f009e0aba4abc89d1055255604380ee890f280c4da87831059013e5018a0513fa115c227845f08ba220c4aa824f12ae121c2e1879b0bba175425f80a9040627e4031816903ee0c24140829d061a1f5404081fb0b4a00ec019804f00b9255e4aa8a05140609fc227845f13f6186c4fe87310ece220c2ed85d90ba6170c3cd882b0bba1f0c302833904e61efc428815c92ab27f42e789f691db2544476495398d231c429188f69153170c2ee47f99b4236c23ecc1690fb1086e10d83e883af31040eb8c428be312dc15c890a8a1731a4256853f11320e3a20ac883082a2a5428543d187a23102100c013002a08022b3c79f02aa1fe22b2c1550d6217c216dc56505b50a2e14582da85a70a2c2b3422b84560b4a162c22b058915c6454857092a322a46c748ad91523632156c2ad1159057e0af88ac858332d416048ab989a22aa4a7c9b71405211e4238a06929317544fe452191621482411c823140d216e42d8a0687970f2c50347fb929a1fea333c01f0ccd14ce0a981550a650f1e2e489fc82870f1c0a1468191661a02031c0a500c520a641489fc8bcf1aa445986190bcd217e42f8258910f01f444345ef806603d40e0803b00b916b62218445061907b64fc874d03da28421d7c6ab0b5a1cc41d7403d93f203d401e4109977e2ef42f781089287093c338493d84c60a3a45bc8b71c3924ee27182b685370a6c1404745861a0a3a1c7c745071d082e1058e1a926f329c47848d1936a1cc449b42b3935e2342137c26f0565134e27084d29273185c242467189c619c22bec5850af923fe20c85228e7f1de447f43db89620f6a2d7c9b50b5e1cfc49bc61b0cc124ce01a818e925f210c195492b832a28940c9427184e222aa3fec7fd115522d66b188b489bf1cc43ce44a18932326a081cbbf02062ef21edc3bb094208ac26f82d307b60aea493c3fd148e0fda3f2c07103f51d863b087e50f6124960358500893f386c70e83ef0896112424f45ef800a17ba074c0e913f1238647089f89247231c6d6414382ce050a074c08b04ba03a2475c44907f9195e70986570b1637f46fc843711d51c2e1748e128553011c15442bd857a36242cb8e1b1c3a366c3bc844b123e1a2408e884b0cad1a0634e868087572e4460d83ab08320014385492189f20d32483cc1b13f630bc0e289069237352c48548f7912208cc64d4139827227e21c2c28b0ace23da1becda71b520df41c28a108ac3350c15c8560923332cc160420d82660832489cc4b1155244633b827c87572e444fb8c1b08321c3433183aa870f02041c3836287a30f44621490b9ac222d2484c9f909f20d743a687d4920f0bb420c490583d207ac0fb44bf874e10ca25dc1e9097e12ea481c0350f5507566d38da9118e0e141be81d48417239c70e4209841229141054901883231ca153c39b054d23fe17a83e505ed23f620c853891f7224464d84190706076a31fcda71b521a1431f48f99a72352a31fc86b0c7d19e66b088b51b1119266cf86490cf1068e0b281a28d27310462181db041e1a4a47bcd95191219d465982c10f32321464d856b1a9e32bc6b282b3115234dc2b885619a961582448cc73112106b64fd81ad140523d61598c73195e224663e8795190a2242479cd9b0e7923c665782b291df10646398c8491db367c2bd85970f9e1de42c286891c2623ae71184b10db918d604584ec897707ac25d852703ed013e0e0804f0a51149e15282808347068c293457d8c6a15f2473c449089607ea33ec9fb0e6219f242fcd8b1b361cec42f8dac8d03186434048e581021f520f6c25b051d050e0f681428937126c0fb48e380021772470c08b01d1237e30b87f28eeb138c3ba45438a82150a46ec0e913f1236e18680ea91a31ce400443b582560ed2464c61504e504e63a680d0816f30b44fd8747027102ce05b80b2918f1a140fd875f9b4e0e046d4467383d204920d6c19f094a06b433986da82731064384870c816702cc0c7411d9b4e36a4342811d0311048609c81208d17045c1b145218ebe1df429044cf93f61a2c26746938d161a4c0fe48c1992222146494125824a0ed245fc1330f8d077e30c8408830f077c0c381fc914f00bc453484990920eba45bc9191236284a440c0810b49219e48e81fc90bf0fcc6bf47f18dda1bac32687f103f9126e184849a8aa3280c7048e0f0aa1152e2a583da90371dec1dc47c789ea26141fa470b9102) (ReplayFast.packedGroup 6 0x4c412082048acf22f4139426b84d617642ed85d3140509ae1df8137092609ac217846b02ea05cc2e789f71292256c4fc426b8ece220c13587f10ace280c2f385dc805b029c016432380de0c8a3edc1e718f91f2e40387ca8f7b0f9c2ba4625920a18923d5c045074624420ddc16b0b4a06ea392c6f903ed0cee392833a89372734503849b077d1e8632686e28937273450389d1026e158c0f5880503d21c8c24d44ef84ba13ba33dc7a7110610ca12ac25104a91996482893a8c6f18643f9433d940e1a944e6833c83c7220c498826b12e50156117805503f5047e0f1811e8abb01bc051450983ee079408f43ed912a15741d94137826e281c1f68a03091e22f445d85dc88ab098c33d43ed826e273450343dd940e1ab43ed433b91260cea12ac81704a90cee4e2898109f909ae3d0826a85e702641024225847e08120cdc16b044904de2e780a90baa27e44fb806309c60efc31b828906761e9c070880509e6136c2b18203076a04ac4418453026e18840cd811507f61f0449888630865066e441862113f2011418687bd106602040cd81fb05e600cc02e433b8c6e17544fc89f70a12147428f8493008a0e8c332806309c60efc144888312da036c19d8493051227e402283a3110625b406d89f7120a05d437b433b89b60fb416783dd08e224241a6833b06a61ef407a89750e990fb624983bf0baa27e40318289008a0e8c31b8509110625b406d84db09c611ac249828913f201141d1896d0a3a147c33283bf08aa10bc23883ed0f56242429b834d005a0d4c18488470f7a04dc1864975847e0d3a26dc17509b525c6217846a92db0b9c3cd87ed0c41142603183a3077e01144418289092611bc284842f01b624424b1c093013a1d8a4aac71d0c65090e1318632847f090c11f81fa929710fc2534229827a08a2499c1c51225145e4fc804504ba145a496c72d09a1087607c821c924738b425849218bce07e2488c2e70f361fb43d948f780de033202ac06f00a9230e4988862918313fc5084863958a2024069842504d521160f38505069920160f481eb09e51fee0f384e3023e1f6628288448fa30c543c4474593f2023c3a247cd9106109425f4673826210c404f83fa8ccb040408882e68c8f27e403181f7000e03cc04087bc8c6f17642ed8636889f08b422746379406201c18a89ab10560fe43e887cd0bba186428945f98c1a17e228bc9f907462382284c4930e46101426dc17303ed113e098843087f322ec28442c199360b021e3c6fb0c6e22120cec0df057e2ea41e38b92809f27f402785cf13ed057626d8920809f09fc4fe83f90c8e28142ea89f902ba013c5628a0308ba113c5428a5710161fec3b3824f02661d440318195122e19940ce86730a2e1f623fdc3f9140a191c2278a85055d145e1cd83cf8a2e2aa41e74647809e201c503404f87f227f40278a05140e113c50189cd0c8d0fe61fc8a048a231e64488417f9a9e36540bf44d58f2e07ea1ffc72d0dc50fe623b87fb07f2201413f89fd09c60efc09983f514060ffc48b880b100e13544db85dd140622cc30c85108ff728145038807140e280c4fe8477139a191a3daca07139a1f7a324c9f71726218a2cdc01b0032007434145619aca15c229acd7f0a891496285853b093214fa22fc767055d05fe69782b91a6e35942b8856082bb27ec501894b13fa057432486a902fe201423042eb8ece1eaa0d6c7670f6906ae1df862682bb28144fd8a030c36252c4fe87310c92202440286050a4a059411e8807140e2b1423085730f360bac3d1845f150a113c319879d0ff60abc12881ab13ee22cc3b381ad0c9e267c09a815d1206166c29a42eb940627ec4a58649101227f44028605100e281c4058477077e0bac15748bf91861eaa3f8c79b0f761eca3f7cd430572150a226cd43057215b46a78d650ae215d43e7844c870710d41c183d08fbb1fbc3f847b78baa27e23a0c73104a22a842684009913e26cc3a080088e0b093c3824665849e230c09989330765192650283f9140e280c4fe8477139a191e50386ad1356123c16183c5117d183e46381d50066063215dc27d00062302115c22b0575182e18a8122834b06940d080d08827173c4fe43f988260efc23b82ae832704bc1fc809d03251436189850c8bc7009c01480ea88b31cc434d85e288a31e9c233444d915a1922209ca050826182c226845913fa20ac45189f900c605a423f444d809e2814441860b08261e6c4fe8a030f96093c0b5876704fe20ac22684510c1d0bc66d682f08c1f04cc3a885630e0e063c48b8897120621444db87b71186145a305c9f70b9e27f2226c16b08ce11da209ca0308261f2c4fe4413809e281422685050825181e3fa8d4e8a5b07bc296450d8ade1f7212bc2570a19178e30786eb12c5166e496839c88c325544fd445b8626191c2b78664889b28144fd8a030c36182c4fe8461078a116c22685c51056228c4fc806308fe07fc01887c302ba17643274461940627f43e5827f009e171423082fb0bb225c2230cc1b0e9230b461b89fd1056228c5d480df05da22ac63e815f18ee322433a800b0ab2182c502827f13f6259c4fc80fb009e1d9c4418a030f3625b46a18d9505721f2c72c8db91c5a093c6bf8ca712320b6c2b683e70b361d9c13f824f08ee181c23089748b37178c2cd8c8511ee23c43fa8d4f1aca)) (q (ReplayFast.packedGroup 6 0x207440f89ff00f214bc302837506e627e400382370efe17d40fb8031114e0cac0c8c7310b221344128857f032211cc3a641ff93fa07fc403898b0bb617643058a02846f021c10041ff87be1e8c25584c113f608dc22e845313fe05ac4fe805b0986147428f89f700f216a41ba8007049a25a40ff8075065d09364fd816b0f4e01e44ff836f06e616a435285d513f21dfc3b1824700ea0cbc28083970cb207dc450889b0dfa176c2ec81ed064a107410f826314060c5409189ab13061e820ffc9f713fe27f4517824d13ee27f43bf87630a02091c0fb81ff004a0d543f98528849b17544fc4237846e0f7c4fb423793fe27ec4fe805b098212ac261807906ea001c0b485d513f105a63bf8169124a07da104c06b01fb001c0fb405b80b6280a036c4d10bb2181202dca850a3e147425a84ab098201b4104823713fa1a944ff828101fa114c22e846300b627f430d85d90bb60c54404405b93f609341d388a3113a016c1b0836b13f202340458371038e1d8c4d582470db6098c25181fb093612044c3887708ad09364ff80010b9e27dc03c833f12d227ec0e3837706e227dc35280a90baa17744fc8763048e1fcc4958135011209cc195892f061a1c540018033094600ec126825d00ba02ac3fb87ed02761ddc14983fc867f173c4fb89ff072e01d41974281950a12ac260806d041208dc00082810736199c40f833f128e1c0c30b8764867f2a144fe84ab098201b411b851f0a3a27fc328807906e60a041a2833f13f605ac05485d50faa27e43a68473090611aa404c6a50002209c404864e8ca319444fe466793fa0a0426e80010152176c2e785d50bba199c4fb89f913f601e419f834510621f544c38417061a112c493419b8926066a3aec9870eb91b2635281f9062a1d5c36487f08ccf1a9400085dd0bb222f4405423780da27fc14242358cce08d411b8a10904f1a940fc859f0c02193a3aec8130eb91cd639a8320841327f403689ff041201d42e789f68ca3173c4fb420980da27fc26084ab096a130c4fe87a30ca227fc06d82830412211c4fc8827107227f400c8784907320e40fd46518ca20cc2423c5d513f900fe4fd816b092600fa41cc07d0a5612f41d4482793fa007c3c2c5cf015227dc12780970e6607ea328c0a90b9e17544fb89f9049e025c497406d93fa0004403806d1316177450188bd024501b63c284c101b6211c25a89fd0f46130c25580011106201c41385d513f214ac08985cf13ee1774144824f00da1e6c41584bf11420d84046808b1072280c3cd824f1106201c45e81b3135625e44fd86df1302194410686ff0b3a1882423c44313f920c645e812290170f243f88809826a12023f8c6170c9d1eae127822f00aa04b42184785895615444fe87cb14051546099848087b738246ff8e0f0aa238941ed4141900e050450344ef93f6124c02284ee8e9f14143a747758f3620c234ec69d11911d4e25789fb185e30dc499470798e2322c33a46f5803e0064040832b06cd1b76501894712cd018603e806106611a2e1ba808101e6028a328c477026616940b5892a89d711dc2dd422589d608920c7c13504a200d4328818e89430afc2578c37122631cc16c84a104dd137e30284de8a6f12c429b417f9a861fd40bf464786262142316c9f901e6239205fc8b71c3502ee05d80bf031d17fe03481e28bd701040fb45e9850e16922e8c9f9175203ec3a3450989ca14222aec6f50b3914f669787ee8a6f153436e854b13a20b12293c9ff101217a225dc77d0ba1039e04685eb01cd12b650386ad0ea5126e04480950ec5109e35684f6880f281c4d48836876b07341b8807886bb0cac03c4353849e1c1a01fc1c1007e1072173cb9313ee27e45d480fb0a1509be15f84af186e244c176841912a631a4256826f113214f209bc93105d5045e24d8137078a280c24781170b9e27dc2ea89f9059a018c23f4137822e17544fc85cf13ee176c2ec82cd093604dc173880714060c54247895b040617743ac853085cf045c2ea89f90b9e27dc2ed82cb059a1e9c09b8a07120a0b9c501856312b6114c10187750a421772173c0d30406256a08bc11709360b9c1e2848f14050b9e249819a856f113c02a41e382661e120a0c80b100e211208bc1170b9e27da08bc1170d52126c44184270282202c43d85dd0eb21f043104141822e1abc35684e3140617541df82b70a3e0d34249816b12e21aac35489f90746220c0228137092602a42ed85dd01a61d643d587f103c60a7c1ae8140822f045c2e789f684d717fc1fa414582620fd41fb84450d8d045e1358493108e0efc4b88145022e17544fc8045026e0d4c173879b0fda0ed44418493040617743ac87aa876b256c01685370c5909ae0a281170baa27e4271804504d60efc09b849311ba09840548141088629dc14f868b05cd05162ea83a313f1045e42385d509c609ac1df8137028a101c28f8443022e023405489f902d20efc29385170a3a147c27189f9008a256c25d86470aba1dd41da815d129e11c4123874d127a1b6a08bc9f9008a124c0548141053e0da408b82e68abb149c32384bb069905064fc88dd0faa096c07c80f5061a04c41fa83f702821b1a203c493108e101a221c80312ad05162ea83a313f1050622281450282110c186855d03f5211e2ea89f9077e04dc0ba817312b5209618a88249067) (q (ReplayFast.packedGroup 6 0xa3c2f180a104c900b603b802f026611dc1278199009200b203bc5cf13ed01b60fb80690b9e27da033c1e30b9e27da016c02d0a5e27e2032c9fb03f61694048876280bb1e6c01284ab098627f42e789f700ca00943d189fd00ba173c4fb84c1095612d426180750baa27e4033802513fa173c4fb8075049e02a42ea89f9098612ac04b892e80cf12f425f806700ea12f41d440678a561bd450187850f96040403c406588d201dc0f1405d900e27fc01284ab098601742e789fc80bb27dc0998057849e160a012c02513fe262c4038a0313fa176c2ec860a804b280c032805700ba0a244fe86a500b6130425584b50986147428f8a850f460094262894713ee019c4fc8083046e17d423b82870f36176c05485d901260c540aa82030c820d1c3f8893903ee04d41fd80311256035c04e813f015625641868553074e032c036402593fa00942ea89f88197011c3eb40938bb6176406e40678baa27f2012c9fd0bb6130c03280d913ee08dc03389fb02d6280c02b805d051227f4352805b098212ac25a851d0a3e2a143d1879b004a0c7418b837506e60dbc0e38345000e0cfc01880cb08e6120c1958763064a107404482470126098c4d5892b06ae0fec371858d062206143884025851227f429581010bb211dc4fb89fb02d6280c4fe80dd040603f43bf816903ee094438e80250b76038a07ec52b054e0ad40a789f713f605ac4fe86a504061dfc0b481f708ba03f413184d10c760d4a07ec9f713f605ac192808f100216940e180fd029a0204038811b0469038e186857e81bb0c540fc83550a6103662e789fc80cf27f42ed89fb008227f42e7805b00ca019c26084b5098627f44fb8237068a07dc1b38203000e0e9c06e80e306aa01c41cb866880cb017414489fd0d4a016c26084c30f46204c2ed80d913f605ac2ea89f90b9e02a42ec89f712ae0ea44ff888f08ee0a1c50181910eae0c5410180fd00ca080c22e816880cb1d8c0c98247008200ec3f981f71256019409d4193940626a43b18325083a091c13186c50dc504ee24d81fa81fb27dc0de85a5061a03b6038866881b303644fe85db1026017435287a30bb203b40aa86410c661b2450140ed8512064450140d98e6227f202bc9fd032603f44ff80d900ae27ec09d89fd0d4a016c2618a85074608dc2fa81bb000e03cc038868b0de2280c2ea89a9094a229410980a901d9064e2ea89f88323204c3b440fd81b2204c4fe86a50f46262c50189a912f222f445d85dc81b3280c06c898b100e27f42ed85d90c15036609d805b098212d426189ff01fa0e8c11b86f501b103f64fc85d513f9036600381ba80af04ec4fe805701fa201c4ff80d90baa27e207ec057032604ec542819b13fa19ec4ff85d513f203661d1819080af1e8c542851f0a3a130c255805b00ba04ec0c980fd1406204c249816b051227f423b85d513f2015c23b849302d6080c40982cf0bb617643e885dc80af1dfc1678433111e220c4ff828700ae03640dd40578efe01144d48813092607fc100808d00ae1e7c3c442018efe1f5407c89fd0d4a1d7423b89a903fe0c34094812f13fe0fec100843f088a082206cc06b040203643344209867e07da0c9c89d032506ee279872480af27e44fe805704c6097433086190bb9015e4fc816b0e8a0a3c02b81b3061a04f40dd41ff93fa22f445d85dc83270e9c0c988a312d2257409d805d051227f44fc819113fe164c2ca8a030bb60c520c9c3a7114604ec4fe89f9032227fc403898b0246280a0c8c05b098212d426186f5046e001c279816882df05ac275413b93fa173c4fb40fd8b9e27f203dc64508d5019603d806481ab11dc19b40678102021c07e405d93fa2a140ff80d508a601744ff82af1152280a02ec0d508c6114c3d381ff098a27dc02d84c10956147428f8a850f46019c0128029004e017406a80270052009423181ff098a27dc4fe86a5098212ac28e851f0f46201c40e881f076a01e4297860506e627e40c8892f061a094412180d080bb017409d83f9140504ee4fe85d90d4a1774302816f1152280a02ec4c513ee01e44fe85d513f21a941b8837306de0cfc104805d01720c340e88199025d017606882630b2201740c985c514050176195877100ba04ec49385c51405019e26084ab00ce201c03c852f068a27e2104c9f9098a27dc4fe806d061a17640c8406d898a27f4352857f01a20944131806c80cf130425584b5098627f42ea806713f20d1411b807903ee220c00384bf0de903560ff84ab150a093406a89ff04120fe4501420993fa176435285dd0c0a20f40b7c47714060fd409a830e81ab27f412685d513f213144fb805b098212ac25a84c3150a03540aa8153041205bc1fc8a0282df05bc2ea89f913ee029c453807905261714501420980ce08dc1a281f700f2001c3e686f481ab1e6c4fe824d0baa27e40ff84c513ee1a9402d84c1095612d426182370bea0a0403c888312ae177425f80a9040619041b381f700621bdc3a080d50afd019e26084ab13fa110c44e8397065e019c1044345898608dc1ba80fc867f27dc053803114221d344b24293924e11dc1fa809906550a0602d84c3098a27dc11b85f513fa147428f87a306ea0dcc003877f03ee00c4453832b0bb206464fb89fd0d4a18140c8424d83fe13144fb89fd0d4a016c26084ab0986147428f87a3100e) (ReplayFast.packedGroup 6 0x27ec30d8731135604a42ed85d90d5a251c133882b0bba181432783a7067208ec023821511c114262b7850880cf17642ed8315139a0f24085806687eb04541fa403793f207ec186803701d515be2b782348b070e7421487e08adf0e9c415446f8b8211bc301827f02c915ae61782ad001609c463b855917260afc4838c730392246416d856d0ae235946a78d2f0f311226217848883b327dc010801f061a07621aec9ff05f60d722b4cd9504b1159e55084d08abb08bc3c943779b0227fc2a3837682ff0ae46a18d2f0f32353c6b285711b2a05fc69b8d4b121623b44e889fc82f305e43eb445b8f36116a2abc1c513f51506003878c854f1e6c40e82a6876f001c23f84e7076d0f863d281cd839a281a0c2c94703661c4c4d5861b02ca06140cf83e11219022630d808887ff242c45a85490a810e36189831b128e15bc2f041f183e20ffc1ce4389871a0e2402f43d7808a0ef2092c3d7024915462e789fc89cb139431345338c36280a19eca07067a2b443da452d89ea138404a827b862a281a09fc13f04f50dee23b835683bb07741bd441989c60a5217fc2ff100e1064434452986d214ac046894f0db513764fd8c2d09d21402269c7071231123612e84d2869b1234542834c898f00c41804357877e0d5a206c273026a0e44473840c816f02dc29c441986e227fa09ec13d13f5035e06b85b687571e0436140a18142369a163c5690ad615246a742a5854a27e42ea89fc854b0b1c1528ba901be1ff42638c1b038a1064209864885db327c3ed8c88858f0a945d480df0ffa131c48389fd185a306c17683ab01f6173c16342a58baa27f2141c6bf04be253c25241b993fe0a0c00e4017802e0b340dc8015120906e650284930371035e1d1808b054a035a14ec29d09ba044c295451b857e0bb2286c28907e9106e378829083e31fa43f381f10836167200bc00f002e241200ec023003a0d744ff436b8202044c1b54501986e244a275c0d31055137e653891887fb04041fe44d38f2a24da263c1e7194e23d2261c9ff015601e2242c0df057e2ea42e58b928733080c242827303ee04d41cc434f94220d3c48b8a0289832ea42e58b928977322464f44b59a860ae448d426f9882310c3478695142506f60e682fb104506de61789fb183609ba09ec13d037a06da0bcc1790fc112ae0fe86310b561b9a14dc2830535128630685fa81c7396407140a1814236a2137c1c504dd120645d877d0a6511ce13f846c88d3134c503424d862a0932233c27f0425117e04585d513f104be27088e708be0e4409781fa88bf0a1c475445d93fe115e270861c8743095c23d8a04843b01e41d08393043a0ccc08887e488a7101c50144458baa27f20b4c37102d20caa21fc12b002e24142718796887b21443d9842f0b4d109e37181850db504de2ab81368847247c30842098ffe1a441044405813a21f20dcca0509e610120dbc9fb036e28ac0dc44218d3625521e7c3cf140510562d6874c8007108400180f087fb0dc41b243f9929e108c33043dd8c560c4a185c30b01d90f1e18983b8876b00ec06843ad89061244508439b837a04bc0cc4399850a1202175c88305d50cbe357832e849b26a41268ab109ed0e5e2ed89fc86ef0fcc6d6432f898e13da058c6af0d4a0cfa056c0ad01620cba1b7c94f075a102a1b3c94f10590b3650282cd0e450d5e144845e81db27dc18680ed03f50d1e2ea89fc868b0d54503433f849e1a9a19dc4f911810ca609781bd12550c76189831a8633001c21e42ad855a31040af874918362964621431782961fc2188c7fb140d0c3e0a5882480ef1d0c03b430389be27f2167c665140d0ad60ac850c85671f6450341f183e21572049c6b50125066e0cd8a04854f22c425d40979162025a14ac845140d05760ae8a0684af0e5412b4293928a0aca08dc30302350a46038868a851f1b9437140e784c6039a140c9350675047e1e1811e84db1bfc1e34267901a0fe2132c2cd0df103c60788da68137026c3a9424d8fc6281a121c01d0032076a11bc023003e076a11ac63513f108b620a89fe83230fec0c8819484531cbc4fe4213940a101452a846e841324fc28d4201927e09b20ffc427140d071e27882850aa106c623e805f094d03c66d4868501e1064e352898709f5064639586d682d322140968204829f0a141fb414d849e04cc3828a53031904fe52981b08277281c4e6881307ba2b3c38b411b80d614b207ec9d113f9038e6d0857b0f9e1614265822b0a9612c47118e130d121de406ec3f31b61036627a84e709f5035e00b8011061214141b040cb885e119a05ec5c913f9026e48984e90ff9024632289fc80b7016c102809b01221c9a050c85910c2284a04bc75b0f110256503869f13560c62049c63b0acd02265018947105901de25088f080db22741cc40699b5e0f92033c6a50edd0176116822880b7022404a872680af0a1405e8024805b201c4ff8287076900964fc877f03ee010406840078956130c4fe80250266001c4ff80570b9e27da003c0250956130c4fe8067004a01744328a8508ee0abc08a805b0956130c00385cf13f9001e4fb867300de07ec03485f500b627f400c800700da0094542805d08ee0abc1948865022a04cc02d84ab098627f428f802d100e27f43d38029004e0a442e785d511060a544fb84bf0cde1ea4133824f0f22))))) (q (q (q (ReplayFast.packedGroup 6 0x37c257416798ee31cc0e4416398fa126425d414f8d36054431d85fd061d05160058c770ab104e663b8c890ce904d64fc8ba901f605c2094cc7d0016157c2ac849918d231d2091c1d5039e07441be40398a0a022c01c41118e621042073c9fb128e08e205cc6450c4d024e08a83fa810701d427381e90f0d003600a800d120a17fa00ec01d0baa27e200ec01d1409019e0938167066e17a4495405d813e10c202dc13913fd015e194830c803b00742e789f6803b04a44ff86ad135602a44e685d50bb2176c18a84e700ea016c02e85dd0c32019c054812913fe01742ee861900b6018c27385d90bb60c542ea89cd05f61ab44d580b9003a18dc2f383bf0be6024c0918139026a27fc03180b90c5a080c03a84e705f6001c20681fb08ea11c4073823b040a12e4128824b09a2098c0d980ab0986015c199401d815204a44ff80070baa018c02d80b90c5a1cd402e85dd040601d427385d90bb60c542e789cd05f61ab44d5824f02d60e844218275010627fc12788430f3601d403184e705f6008c0dc8371003a203c08a81f7043a04440188359019a0dac07b84f909fe0cec1d681b0810705ac127879b0c3216940fd8219025a020c4988488810720540c283130fce109c38a870f0e5a09cc20588cd07a6177c27e406793f6020c39889470c0a193c11e8165026a011c077866f00ce13441288255040a09b4252413986e2175a091c5d5015219bc01d87d508aa0342073c241013e1b8c36f814f0bd6039a05cc2fb046a0eda02ec05b025202a42ec85db062a17544d589ff103a000403a84e705f60a9c3be85310902107c00e807907260e541b980b9077e018c00384db0346135c0f4812304b6098402e4123804a06cc07b8145061902e64fd861b128e144a02ec3ad0d8e11b202dc12913fe01d42ec85db062a273417d879b00b620742988659083d016e0be80a9000e04a44ff879b146a018c27385d5139a0bec2ee820300b614144b581e704ba0f5402e80250cde0c341ae83fd00ea139c1ac85cf0b46203c263843a80b734bc09489ff02fa329c24284af02be173c5c980fb0baa2ea40b8809b18ee26ac35689cd0bb2176c18a84e700ea0e9c1d1879b0bba18640d48c2f111231cc0e489190f32080c005855905a60ae46a183a500c6360463e889111e234dc6a5890b1b12058c13187150e5a09cc0b4813513fe01d427382fb0d82062c02d83130dfe093c102405b8f361cd44ff80750bb2176c18a85d501520c6c02380d10cde02e4144826b111621fc2d0887506e60cac091805b03c2094c509821f027102e64ff8075003a02e44b74169992605a43f98601073205d413a4169874636e46538b9301f62ea4617888913fe360415c8d431a9e35944568da101ba1de42b683e707e615dc17a800709ce273417d8c690a7214fc3f7837707ca0ba40b480fb185e22241d18db9139a27fc1f98d810bce37e471682690686365422642698f3636e46c085a106b2365422641699836071416482ef1bfe38542c58e2d07b5058e0948d8107460ae46a180a913fe1214257815f0016173c5c980fb0baa2ea40b8809b18ee1564697817d194e0b4c2b683e707e626ac35689cd0bb2176c18a84e700ea0e9c3cd85dd0c3206a4617888918e6072448c87991a9e35944568577112223c469b8d4b121636246d080dd1b721de417a8c7d05f61b6c21386e302d21b1424b860b0b7e0c6c43a85070b6a16e413484030552056c0b187b1030a2ae41554169985e329c4ff83a30f3636e403a84e71726273469780fb05f60fcc6c08c69050217cc7168c1b049e0714421838f02d21fbc2d0837706b20f946ca82e90a8a0bbc6ff8e150b160f6a140c9ff0f3601d427382fb04e6134409a818b04a20c4c10282410502094449742818b4201e4144821a84eb071c1a981f684d71884127843c8437188421e41a98e62181432784d1026a09443658255040a129421386fb071905f609489ff07461e6c1d3807500c6139c2ec85db062a0bec35689ab13f61cc430d8947035214141db81e702fa0a8c289855306e20dd43c241a993f6251c2528427071a067c0d486050efa24320bec06713f6251c30d85d90bb60c544d5817d0efa144a0bec9fb0c361cc404185d90bb60c542ea812913fe26ac05485dd0c0a05f421c821b0a81019e4fd89470bb6176409489ff1356019c1df861b062a1ab433780f308ee09ac3be851284d71774302840c84cf096c13086c683470d0427f83490faa03dc18686c704d506163d787ad05121db20bec9fb128e1ab430d8731084e19040d141298252001c35689ab0152220c0be8281030a0efc40385d50f9617642ed860b062a13d44be82670e6a1e6c2ee85f30c32024c2fc81f1026a188414487c707ee10bc23a84710eea083c21382630e6227ec1ab80f701f2105419d827486af034401d835684eb12441d2827486af239c20b41b3892209d20c2c5cf13ed05f6133817d02a217720bec17d0252099c35689ab0b9e176c403860b0e6a1e6c2ee89f7130225f430c813308ee0d5c12781f1087905f609489ab13f606cc0be86ad13f6186c398842704ce251c2848605033e22f40b2818503fa171c48e886483230fd40c8456f8a8e1cea284c9fb128e1182094c129117622f42ee4129900e04a427a812282530efc054800703ce141426b8305060e17542e789f70a12) (ReplayFast.packedGroup 6 0xa841634149829213e44ac4103975227e463e8d950ef20dc434483e51c2609642c585f10a6e14940818e2287af176c27543d5862621b40fe41038206082a15ecd951b3e15e43e78d7f057a27fa1b9cd430c0e04d21a4c3a50e010cb60a18308844717c412c4109990a09540848900834f1c6449640af99261bec64840ad865a02b4057861e826b0ae447d4113940e26ac08940979a5e34da027c901194e258200bc5d50446079c11189f7009e28140b589f904ca281400b83d51209013e4fb804f1406113404b82230f3627fc44e86af008e0bec502816b140626d43c183bf08ee1004236847306be0d6c22d848711ba184c13183dc812f110c027cd95009e350c5c9824d13ee04d41b9826d02c609ac2ac84df05b638b46dc82b90ada025c4ff8d8107e60f9c2ba8d2f10ba23ec6cf8db10ef20bd45018ca7105230bc2e8845512c234dc6a5890b003a124204bc79b11061d9c50185e70c420d243df882a809f350c1118ba9172627dc126813506e609b40b184df054a181c02782b9034e360447d89ff04d6156416d82ad0ac21e6c0e28c1b093231f44fc80fb1c5a36e40bb8e591406025c2298c2f091e34e46a5890b1b12368406e857b0ef20bd417b83e50a7a0dda0d3c443009f350c1118b9313ee093409a837304da058c26f82a50c0e09ac2ac82db055a0ae42b08d951c5a36e42508db91a86088c5d48b9313ee093409a837304da058c26f82a50c0e09ac2ac82db055a0ae42b08d95140a05ac0e28c1b093231f44fc80fb1c5a280c3e58e591a5e34dc6a583bf08ee242c23682c7009e367c1f8857b0b2e24ac3bc81a705ea30bc17b848f07ad12864ff8d8107e623ec2ba8d9f1b621de417a8a031a5e34dc6a5890b07fa124224ac53d0a890f5e1f2853d07ad114e1d7845283ab222c0ea44919cb215a41f282f6891f14ec653853e85db09b417684de8913165436a4227920209543a38c1b0eaa30ba084c2370211088e5028a0304461f2c1df85628447088c4ff82fb07c5088e00e8a02827f088c113813e82ef1e6c0bb848911721772244c69b130e27342df4485808e09fc336813e8903253c213447591fe08ca230c3ff1b11102e61b8372821f26d408743f7940626d420583f688b709fc24987e08817186420544578d4a281a22ac1c51201114e2b98976889b1a944e6875c887f1264160443d8232249a21dc90b058d10e6697885c859334dc1644419920223fa164c2ab05910fa618a848e862f143431042af88ee281c1df831701c20aba1e5ca05077e1b620cbc77f01a1064e50283bf0335044e50388af032504060f383ca80ff27e403f80f307d10146080811306c5012e447887a80931064503402b815200ac0248197031a2954502404980920144075402b8056012c075443183ee17d41a94317862e281a05ec0bd0e6e2e4c2c88c1b04a5108e4038978884300744fe42b789c60ada119c233109d107e634837c85f30be41f24417874e20aa20ac9f701e623da208c3c508a50ca62168d951b3508ee2ea89fc802701d434b400f940a004c007816d047500de4fc80a7006d077623b832883af310462181d703ba076a151cd3705450fde0fc878f0f021dca1e6c24f026611dc1b4c16b0f2105560a8814b0ba605521b1c36314ee0da204ec09d07ee07ea18cc2fb077e0c641e6440d93fe11dc1948456880b18e433e44039a7212da1fec01d13f90fe623b82ae85f315bc1bb42f385fa0be204fc09f05e507460e8894a82ef1d6c2cc409182ee02444fd43f7880a012407743db994e24621ebcd9510bd0f4e4fd84a30382098c34c8762876f094c26e8c1a85ff30b417f42c991f60b24150c5491a95010e4fc804305410ed623b84948743281c0f381ce81eb27e407a83b48373280c28c81b910cd094e12989131156208428d413f827e27ea1ccc69b0ea90e3e29f81db11f90df647f884f051608cc1a04373838a244a1b8c2e90cad0dae0e288fc853b0a740fd43598b4a0de41bf805e8533011414c43578fba18c21a6c76711061eca1a4c76711850d0e44e845a868331f447e433b8baa27f219bc01d13f90cce64282c0865f235c46c83b2862f24140e7430f900e281c271814081bf037c48988ab1042257a17fc169186e22ac26e8c1b12bd0bbe12a8901183613a42ab417d8aaa05f20c2c26b04da15640b1818482e305a40b842c99ace22b2163cd6712a10afe6b38570856b35944a842ad8fea0b1a155c7f51aa10aa63cc82c685471e646a8428b993a23c2140c2ad18e909ce1568c7680170ab4005415f82be31d2136c15f18ed09ae0af800a84d31c3429142558e1a31ca129c2bf0991093615f84ae81bf037c264424b90d214a211ec24d140d08ee2728a0484731aac3548460843f10844fe415582aa0c5a044c089140508761eb89fa83df204c17f412582da04920d5c1ab140907862e789fc8327064c50341d5932a17320e7c855140d06e62118a02836714141fc41b182ae0ad20d4c4cd140d068e503850503de0c1c1a6419d869a281a0b3c8b3094105161e2832e8273003c21f409b994e0afc257815f13f22ea409a80fb01360514145869b1232059c09c870d0eaa306a0c5c79f012f204404b4139985e27ec4fc8ba901f62222094cca7185e0ab463e8129033a0a2c3a9813882fb15640be418592320a2a0bec4d3051504e609c891882d3)) (q (ReplayFast.packedGroup 6 0x162c71680ff0a6e30bc71187310e26106c105409580261a9450189ab13a2281400387df194e071460d81131bf2395c04a826307be159c5c981610bb238b41d88db9103a03fc3028c2e812b281422a80130d4a27440038a03022626ac3ef89ff009e11dc0b589f9015217642ed83b1062a14b41aa887910ee025418f802d040618644c180570e520344023873503e20c6a027c1c713fd00e6441877480532e4c2e840278ba20daa009c013004e281c2828a05077e0db2013c5d5004e27fc50280130202281a013c013140a1e6c22a888313f2022c5038a8506220c3c05384bf09d9004e2ea8a07004e27fc17d845509c2016c50283bf017a11a423b83f31b020ae46538d2f093231f45d4816904d6157c16989f901f605ac0e280391b2a20a46178c3712260bb415483e70aea38b40d583cb1a8610e447d8d9f1b6236e43bc82f5092212d469b804f0e8e2e4c127813303ea0a442d281990062030448280e10025009e05d8a0502d600e45018477017a281c1df845113f2220c22a89cb138e0f2c2368103049e04cc157886507f200c40138029022a06641cd81a1019d040e34d871d0c1224c44cb85e70b8605ec09b834d03f20d5c24440bb940627e471682b9194e34bc24c8c7d175205a4135855f05a600e450281171a8615b40e28399185e30dc489826d02c6246442e856108aa03ec34d8e091cb2040c6bf88fb1b72173c05d8b931bf2089c15e8961025f34dc25a410380721a6c5028a0714060efc23b816b017a27e41e58e2d0572329c697849918fa2ea40b4826b0abe045c6a181c5073230bc61b891304da115407d8e091cb20bec6dc85cf01762e4c6fc8227070a387412783cd055e16cc0e3812f0062076205ec44500721e8c34d8399025230bc6dc81c51a5e38245018e5908aa329c6ca89f9175203ec0b48c37122609b40b18919055202f44ff8d8107e60f9c2ba82b9026a02f44fc83a3008a28142498a0713fe0bec01c87a30732147428f8a8502d61a6c22a847709c2016c081826304b602a410f862d0916169416e82d70ec617bc12381fb0496074405541359a86217447d8d9f1b621de417a8e2d06e20f9412c84b51a6e258411385cf1725040e4fc83251102237205ec7a300720e640948d2f194e2ea40b481c5185e30dc489826d02c62464154845513f203ec34d8a051406045c2e78b93044e258405d8df91c5a281c6dc879b110638245018e5902fe093c1e6813306f6127c3f5821a8177179c2e185dc816b173c324402593f2097401240b382d6166c20640ad938e0752043c47b04ad00e62ea8038810302f4138402593fe0bec4fc816b08ee0774270805b00ae0094142835d0b36070407a80b5015900e6503808113fe0bec1f98d81007212646dc8c1b1752037c3a48a0502d6329c6ca83bf08d2216c15282ed030a0ab41f38d2f0aea34dc1648d9f1b621de417a8e2d035612d4248408188aa00e45018a0502d6281c1df8477016638b41e5846d0102021c4548c2e8167281401c8a07077e05ac23b842a810f00e4502816b08ee350c6538c1b0e9209ac5d480df04da156469782d3057215b46dc845513f203ec0e28e591b2a257c48081c9123221742b08087026624ac05d80b30349021e5c98077010e34dc15a85f1090d021e29283a118f902061a982ae807300e44ff83f31b2a281422a8a070102329c4fc80fb18362ea406f85cf172609541f88d811a861d2413681c91232181c09a8d9f1b620ae43d1809b0ada0f9c2ba8db90ef20bd47048a031cb234bc69b84b504b20f947168370810311dc4fc816b13fe0bec270805b00ae147428f804504ca0e8c1e080a503ee049c49585bd038606fc2d28393142202040a44039940a281c5428c1b1752037c22a89f901f6329c01c83a710560f842e78b9304aa021c4fc803907460ae46a18455140e1e8c3cd85cf1726026c2b68ca718361d245d480df04da03ec12a81c9123234bc42e8561074e20ac1f08e2d140a2a146dc8e091406071472c8d95029a34dc15a8019041e12d4150877905ea0dc41f2885f0a7a040c61788a9071a37e40ac849f02fd021e0248960807302a46538c1b0e922ea406f826d08aa27e407d85cf172609540e489190572021c6a18a070f46026c2b68e2d1cb234bc42e856100720bec1828307032634dc4b082350659064e15c8d7f11f628146dc8e09140612d415e8df90b8617741018430807311544fc80fb18362ea406f85cf17260954043862d140a05ac0ee8a07194e05344b0848d0071053615c8d4308aa281c3d185cf1726026c2b68ca718361d245d480df04da27e407d825503922464697885d0ac238b45028a851b72382450181c51cb2365469b82b5096a0a843bc82f506e20f9442f853d020630bc4548df902fe0f3410541038a4a012463e408788aa18b43cd8883140a05ac0ee8477140e147428f89f90926064c02282dd05ae17bc0fd810306c6021c279820307ae17743e0875910a20532081c62d06f204641bf8359094e07b207fc9ff07e636546c08d2f049a09ac129826d0ab20b4c0b1891905520f9c2ba87cf18fa2ea47048a030a3624044b08d370592367c6d8877902060dc407f83e50a4a088a243c2a10a7a1cfa22ac5cf13ed114e3e0862087e304044b04299853227e2150cd950b2e0a846cf42b59b2a15e42ba8d9f07e635fc16442a1856a) (q (ReplayFast.packedGroup 6 0x12e4b0809706e612d46c480e2802b005450180130396204c4e685d90095013e2ec804b803a08f200ac5d500262274009869b140e27fc38e804f15420054131810f039618ec2ec84250f1e012c17d8686802b013c00a89f901e6011405480d0809f281c4ff82fb00261a6c4fc8015140a124c00b871d009e098c12d826102d6043c31d863d0f1e02f42ec85dd084a000421980f7079a281c28e804b1052281c1df89ff09c2117424d8963072211c405585a0809f013c05480f4809f2814503882913f20054022849313fe138404789ff140e1384502801513f20114009804f140a02a40b98175002a27fc2d880530531013e027819c811f023c02d81fa81ef281c1df82cd059d02f650383bf092627fc4e883e3100a084a035c1810d6612c40a181a70455013e4fc83a306be237200aca05002a04044ff4015940e27fc17d801513a2281c4148129185e072c7048013113a280c3c18d43175205a44fc80fb1b72005c4ff84e11b0237e43cd82b90b9e17642b68b931c5a0f9c05985d104da0bbc0dd8163010a0dcc0358019003e083c34285770f9e34bc69b84b51b121fe43bc88730b12053411581430962388c70e83ef02f223a431b804f027901ae6c08ba902d227e407d8013002a27442e78b93016609b40b18a05140e20a461785d105de02140dd83731a8604a415c856d07ce280c34d8e2d0a3a147c4da8e091b7227fc00b8df91a5e34dc25a83f31b1215dc3fc87cf0ef221cc2c4814d0456050c2588e231c363874220804d0416111c3a6862b0076098c05480d0809f0a241ae4041838a140200aca07140a27fc200801309c20054142834b00f100565038a05077e16cc5028a07077e0054027801313fe0f8c20089f90efe0104035805306960d6c27c84ff066a1f5407b8700808327e43bf8a07140a280c4ff8015080207dc02083bf0f361a6c009889d0f0627e41ad84f906be23743ea826301f200fc13384730fc1005650389ff140a0efc0b9817503a2005405e41b58ef206d20e8ca0713fe281420084e10026136c142834b00f107060a1822a8377329c4b040b3838a02ca0dac84b1bf2060435984b102860b140d3c3bb034b162470441a19bfa06020c9cd43057215b20c1c2e90b0d06063448e1482ff36846d9417b9b3e15e20bbcd9f1b6505c6135855e8017002c2af416184d615620aec00b0ab105662aa855882af395c265414f9cae152a0a6ce590995052672c854c828739642a5413f939a281a09ec3ab03f102d620e80b4826b0fa4503412f8d36069a040c08113f904961df84108137026c4fe411f819a0b62043c51d010d046e20289fa82030404503410f8ace27f207fc39913f903c6066826881bb07a409240cd84a60952001c00301e2116437583d2817710f42eb40b382e2244a04ac3e70aed01fe697812e807f26d408783dc802f005c0098a030792062c2ee4017802e17544fc4017940a004c03f816b012a09740098a03089a281c08d8017007e04f4249826509de087427981bb08fe0c0414d81fb061a01c42e7846b0306060405480cc80ff110c4ff40178026280c3c185d9089a281c0c5816b012a097434d89b50baa02a42ed85dd0ba61a0430c83f70a26145438a891504fe12ac0ab80bb008e005c242807f064e04fc110851f0a3a085c2d281c3037e0fac1c480f909b20d3a04ac01302760254501818b140a110c0bb80ff02d627fc1df819b08ee189c28f824f02662014495824903860bec059815d0e01025604a80131542173c5c9824d038a30bc61b891304da058c2218d8113fe05dc15c8d431b72280c0c58ca7025224642b683e701fe306c28d890112c20dcc04b84b51b12368406e857b0ef2153c08185d51751040e4ff8b93049a07146178c37122609b40b189191b02306c28d890112c20dcc63e8097096a36246d080dd0ef238b407d8e5901820ddc1f283711c1103fe2f385dc819f00c420a40c19726149429e40bd8c4a281a05dc89d0f360c7205ac1b5064a091c1318660814b27e407d8ba9194e149200bc5cf002d02562ea89f8810b31f424c8332809f11c4241846c807310bc01c40138baa280c04a804f0026280c04281cb029e0d52027c013009e02144e68a03095a053c45d85dc812b02544ff404f940a004c0278007077e25aa042c013139a280c0428113140600740094085940602945028455009e02144fc40a593fe025600986a5003a0cf2042c16b06a6047c03a81c704ea0bcc3bf8084804b27e40a1811b0049015e6978d4305721442027c5d5002627340098a03009e053c35281cb06aa015c009801d1405015e2ec83b0809f02ec4ff83f31b2a36046538ba902d2306c06f826d02c6246469781c508aa02544fc80b5120225841648d9f1b6234dc24c8c7d04d6157c16982a907ce15d4502816b08ee3824501804f00260074501404f9cae044c6fc82d1009e36e43bc86891c5a15f417b8e1b1c3a0f94224825900ae12d400781bb008a0e8c05240bb8026280c4d586a51316108c45e88bb0bb9025619d89d10026025435281cb14062814003814f06aa17641d840959a5e329c0e28ba91836037c4e880130d4a02d44808961140626ac50280070fbe27fc1f98d951b0205a4136816312320b246cf8db1030a0aa41f38575022637e416884551cae05ac4fc8e09012a094438f859b172636e43bc86891c26) (ReplayFast.packedGroup 6 0x35c1d18645011614143cd85d50bba14843ac80a9045a00f402884a906120434090830d03f603ac171838680a314143a7821305ba01ea002c9fd000627ec11086450c720d4c3cd89fd000627ec50189470442190c11386410c72175411585dd0efa06c406980a90b86088c20b8477077e1914045821b046612a4184812701aa04841fd892b00a20c3404e80ef041e011c2678004846727f4501801d077e0122086c0510702249c0868362845727f400e83a0844f14144ff81e70631020617f8081175108864fe8221139a03f41d04221847a1ae44fe8221047a08ac11985db0d42034c3518759044e164a11ec221021e1b3c4fe800313f608842c8822b0466280c1df823d07c20c1c18282470eb2089c2c942478bba080c218423d93fa0074024423393fa280c00e8100845727f450189ff003a0402111c22313fe110c4fe42278d6e1b3408742238a0a079c18c422193fa000c39889fa843f29540c6421d81e6023a0e0c9cb038108263e787790b0a21cc0a682088437238c2db421388be0b941708360841305ec0a181fd858a03f4115408f8d1a023a009cd9b01fa052421b801283db101c2ec81ec800b27e40fe83d5000a011c46d4113939a0ff408941bf8e7a04cc30740c78cb2031a027c04f1b3504be097891882ef253c0df84a4811f36546bf808f02ed07e64fc8ba901f614ea0d6c55b035907264af81c8832311dc09981910cd502f600b8c2d13f61d1c05e41f5913a1e6c441880310f504265d482ff185a27ec2e880bc820f072c2608040817b02f438488ee820b042433188ee8147386c70e8441009a111c0388375020e028c0828a108157251c3cd80ad0c361a6c398894f06ce129421386290eee1bbc37481fd071a10a448780aa820f01c41c58106814b27ec1e480a4820f041c05141f19b2a0fcc47941ef806a15fa0bfc7f9065205fa0f6c397062904265d380df021227e20e8c3f31b2a10ec079877905ea19e40e841bb9a86181c0dd41d982e6366c32587cf0e7a0bc40f641d19b361cf40ec80fd03a107b60ec8e0883a31c2c2c4815703a208aa0ecc70b0b12055c16281d1829e060e0bd818103a219fa0a4cd9b02fe1de417a873d03061c2c0a441bf8c3606fa0eac77910e605ea0e8c7c91bf105760ae8041808209ca0e5c19304e5072620c823306820a2a0d3c53f034d070644f8292837f1bb43188777037106ee15c81708337350c47c819a836f100c23041b59c1219fa0a4c17b029207020d3c73d080611846cd419b857210ea0a5c2b901f104f61f9813c81c71f0c071402598d20092035ca07029601aa020c24d0082005a0c9c2ff02d2102a0c0ce2512450526711814882f7388c49141799a720aaa0a6ce2d0299055e716815682eb15840bd417387ce05ea0b8c5610ae904f615f8576819b03340e4412f92020722094c3ff058d03e64858d8a804b03e4012412584360342078c0f901e1047e2ea89fc820704bc4fe40f981660bba07bc2db032503d60be819281c7038c0fc40b38166005a079cd9507e6192a078c1c5083d038e30a84088183281c06084f681a327dc2e789fc81832b3c16140bd819a321205dc5ab0dda1b8205ac3f30ff102ae4948208814b170c28440a1983603346348025036d025e0fc87c30c2a0a3a047cd9b057219e2042c29f03dd01fe50280070355004e3d18df91c5a004c6dc884a80d7054435883b080a70fcc02989fe80cf31a4342875f071e014e05785810239013e03f8d88807f1d9c49883ec804b009401f84750e1203c2025c8c5117d00fe119802598fa3214427838306f9005e12683b6802b35fc02b40139bf201aa001c0030886004a001c0130006281409283bf08ad000e2ea80030a2e0092001c5d51406004c34d8025000628140b58627000e101c45e88bb0bb9000e00a802513f201145018013002e281c502816b08ee0774132804b007e0c34716819b0c4e147c02780a90006234404682df01dd000e4ff801513f2006450380170026173c0b581dd01da0e4c6dc8df9140626d434d84930006360460d87491752037c136816301f62e4c066808518fa12640b882db03760ab41f38d2f059215dc3e78d37010e01140e28c2f014a17c46c487f90ef238244398589029a08ac0a184b11c46103c12d81bf0779013e5028025002e0054503847713f2099401f819b059605ac0ee830d092627fc27080451406004c4da81fb0b4a019c2f7877f05aa03bc04688d1016900fe4ff84e1004200fc033830080972744313403f93fe0a1c05d40258baa280c0098025139a204c1cb804e804b00544ff879b140a281c012804b1b72280c00989b50d36005460d87491752037c136816318fa005c0b089f901f628140b584771c5a1e0c44e81c51b02271c4e589d10f3611cc23685cf08b605e45c98357019a0f6c0dd84a505b6064c1b98c2f07ce029469c85f11b12274434d8c7d1bf200fc3f4872d194e028406085770ff2014a025cdb91406004c4da869b002a306c3a48ba901be09b40b18a05002e27e407d816b03ba38b43c1889d1a8607146c08df91c12023c2e78d81002a306c3a48ba901be09b40b1816113f203ec5c980cd010a0b6c0c983e71b72280c4ff80171bf21fb43f585ef093e329c025408f9ab20ee422d85cf185e000c5c9811f019a06ec21f8ca706e615ac2bb87cf0205014e2a387cf0369)))) (q (q (ReplayFast.packedGroup 6 0xefc09c80ab82da0282007c73d085a003a052c7390641028e00184e303ce0efc068824f08ee001c09983690f550286068824f03210076501801d13f9001600280d080ab001422b4021929e097c031847e8033006400f802100a9027623b813307ea19aa046c9f9175203ec059405f80be023200ac2b91a8634bc6ca885d02e205d41f980148133204c503409791061e6c43d408f954227f2046c47d1255021e01a82ea8103281c01e81fe80ff0ae447d40238046163c2ec8315140501962cf881f0181008e068802313f6011403a89cd007a1ab406c824f025a20641028241094a280a022c9cd0d5a00f400281a90b1e13ec40e881f06aa1b4c302869c8047000c0118a048007000c068402381a201d419d89f909260114356803d140613c41d180e90046007c00d824f025a05ac1028241094a0192038c0af086a194a034c9310fd606b2033c06903e214d2027c3f31b2a0934059826d02c20b4c2b687bd183609dc066891910ba0744346804f0141017601a824f043e2052028c4770e09013e03b8003185900f64d58a028027071c218400d89c60032007cd950e7a01a403384948017026402e400790ca04541fc4003800627f2002ca05000a104c5c94005800a12646538007109e27f400189fb1052306c63e8c2d002e146c08280fb000a12646538007109e27f40018c7d0baa0422003c9fd000e17544fc4007807a27f400189fb000a20a40288477077e002c4ff88831afe365434d8c2d194e280c00780fd0a3a147c0408db904e6058c48c824f10ca0fe4099837b022a382469782c9000e1de43258da71b52048c307886b031a08643cd8646800f36e40288df9001635fc4fe800313f600144148c1b0e92329c34d80fd01020614616827302c62464156803d1b2a0b240b987cf03c22e4c00389ff093231f443981a5029a07f40a1817b1c3a247c48e844b023a1a4c00981b70a7e17540fc400f940627f400189fb000a013c13283bf0e621a6c00780b90612043c19b8282809f01c46dc80511bf2002c6bf82b91a8627f400189fb000a20a460d8749194e1a6c07e8081030a15b401e8d9501f630b413985d5175207845c980cd093231f408482c106e605cc3e7851f0a3a001c23b824f10ca382402787791a5e023a027cd9510e606940a681fd028605ec0c08e1d0cfe112c02781be80e327f400189fb000a20a40288477077e1cc434d80711406251c43283f900c6073c0f484310022038444b846f02ed01ee0da818080e327f400e8a0280a327f4001800b13fe149c0528a02801727f455089fd001617544fc400b800a27f400181e11726126463e8ca701f6002c2ea89fc80172ea4084884f0572280c0058051066e0f046fc8db904ca021c03889fd000627ec002882918361d24653869b01020614616827302c6246415680fb03c22e4c30d803d07e636543988c7d129e06cc27f84a5084e382404686f10522028c1e8852502f205c43e78585029a07f40a1817b10e61de4079843b1a5e100a038c905063101464fe80031406002c038826507820142038c9fb128e0f2430d83670efa1772028c9050631002e653800513fa000c61689fb10521a6c040827302c624646a1849914061edc07d81e1172631f411d8109109e181c01e83f3001603dc6ca81bb17520ae460d80511bf238246dc87cf084201ec079877910e616240a681fd028605ec0c08e1b1c3a19fc48e844903e21a4c292807111f2052a03dcd43087634bc3464051994e00144fe8003185a27ec414869b010209cc0b189191a86126450187b701f607845c98c7d047604244278607007a0fcc00580f71b2a06ec5d489470f360ae430d82fb183602b421b8113015638246dc80511882310c12182370d2a1a3c1958553105a267c4d8858280e32e4c292807a80db350c33c8d2f0d1901465c98d430a4a01ec0cd88f900d900f64fe800313f60014398869b08b2280c30d88d1075e0a3c06b8a0513fa000c4fd800514061cc434d83af013a190c320878f084a00f46c08883109210ca01ec9fd000627ec0028a030b5e27e4414803d04ca0ebc04e86050002025c1df80b903c22e4c0388e0918361d246538ba905fe061461681cb02c6246424c80fb18fa042442782ad08b21914043851f00fe37e434d89b5017611e4398861b051e1bc4468808d1b72028c697805081af27ec4fe89ff1106200c06b86410c0a10943ac8433107608b206bc9ff1006220c37489fd13f60704398869b021e1c8435d86bd030e140c100816480e327f40018005140613844fd85af13f203ec398869b0c360a3c3788ba9136a02ec4148c1b18fa30b4653852507a201c41278133120a084204ec00513fa000c4fd8a030e621a6c30d828f0d7e043a04bc9fb0792062c2ee407b9a5e150a036c0f9029101460bc88fb080606dc09e80b5041100f64fe800313f60014004c89d0f3627f4398869b154217642ed803d0206043c3908009129a2504028887f0fce21ec1dc878f108220fc088405188b21cc434d864d1426025c4d0877b01760f1a01ec89d0f361cc434d86050ef60ee424b828f0cba196c03640098bb61764550889d0f36116434d8343001202ec2d586ed134220bc1ce881a800b28144fe80050baa27e2002c9fd000627ec11086450446001413280d7077e280c0d5847700fe21c44fe800313f6190432189ff01a6) (q (ReplayFast.packedGroup 6 0x1b6091801880a700146348db905f21cf4029828c802f175450283bf000a001c04f89ff022e173c5c98c7d194e00944418d2f1afe034463489f9175203ec05b8017036e14fc057843505761e6c0ad8652802f027c4ff8a05022e03444fc80fb000a31a42e78b9318fa2ea405b8df91b7209340af81611a5e329c16980170e0e24641548d7f004a0b2402487cf13f614cc31c8039016a1de403d806d140500e604f844313fd009601285d513f9009650289fd077e03444fc80fb175202fc00284e3194e00e40518b93004a001c432847702660da40054039994e03440028c6903ce31f401c884f0c5e02342e78b9280730efc3cd809f13fe220c2718c91015e10d40f9803906260c5a04fc9fd140a034400280a90b9e17544fc833f000a07a40f583bf01a201d405f84e310ca0fe4399809f019d013e2d1876d101e0a14186877f009d02fe12780d0816b05fc05a89fe817b281408b8443002902ee44185db0f361774275875908a5028e2e789fc813730bc0c98c1b13f630bc0e281c8812b0efc084848101f1024e23b80d5024e024a03dcdf90342069403d80c880ef170c2e980e280db27f450281171b2a329c4418d2f1b721e6c08d80e700e206240d3406780de250a032c133049e205c0f14055849e234c46a84650ce1002e00584d4809305cc41a8094808f110c4fe404593fe004c502404182d6028201dc0d1079900de6ca853d0296366c033402f82a2054c2ee401993fa01040178a03150a006400385e70bb900660048a8500920c14271811d01a2079c07e803713fa01142e7824f041a17d410b80dd003100de2ea89fc8033138c08e81f713f2093c0bc877f00321e9c453402f820227fc4fe80d114062a1400085c30baa00ea00cc4e303ce0064227817913f20c340fb877f005e031c01b403b8012138c0f3844f13f2093c0518007026611dc10689fb045e0c3410a8217128e1cc430d8055008e00ec1cf885280ab03740cb4041801204044ff80d114062a1402085c3001a0082020c9fd150a01042ea89fc808303444fc80630081011608089ff150a0c3a020c0490bba0c1410184308043093c0568049060a10c2004c005001227fc4fe803d02850026653800313f613145c980d113fa001405d803d02860d1c4fc80fb1052306c61680411752033448c82b91a8604fc04d856d1b7236040328df90932015400480d113fa001405d800313f628141a389f901f62ea461684c5172620a460d80650042329c0368077048601d41278045038e13c409982b1078a00c404e81e50ab901b6002806d014a280a036c005017601946fc89fd007a050c6dc82b91a86000c4fd84c5172604fc1a3809b0ada360465380d113f203ec4148c1b185a01045d480cd12320dcc02a8d9507e6076433c8d2f0d19002663e8009017a365442783f306e601b40ec40bb8bb627f2010c58f000a27f409f80bf000627ec2628b93007a20a40a18d8100ca37e40688db90572350c6538003185a057469782d30ada36541f987bd13fa17544fc80fb1752010460d80cd1232015c07987790a9e280c0108e0880cb27f409f845700c9015602a8a0280cb02ec01e8065029902fe07b80d080ab001402a80a593fa115c09e405593fa01542ea89f880ab38241f98d9513fa01546c082b91a86000c00280fd0baa13145c9809b0ada1ef46dc81211bf21f3c5d48c2d020e034407d80a5025a0082052c3f31b2a27f402a8d810572350c001800501fa17542628b93013615b43de8db9024237e43e78457175230b408389fb01a203ec05282290c720082052c3f31b2a27f402a8d810572350c001800501fa17542628b93013615b43de8db9024237e43e784570bb6176413d814901a230b42e88017020e27ec0528ca7017e0fcc6ca89fd00aa360415c8d430006001407e85d5098a2e4c04d856d0f7a36e40908df90f9e176c2ec827b175230b408389fb0f36034407d887f113610cc08188df004102fe137812f017e1614064817b10e61de402b80f2824327f400189fb079204842ee40219a5e0fcc6ca8005194e0ae400189fb1a86306c066891900ae192c3bc802110e6090c0d28677093e055a07bc5a301ed03fe00180ff13f50606041800d0cbd033e1278285050e07dc06781fa82f3079c15b4085853e021428786f282ef221c3a8407f887601fc3468d81022e350a0bac0f303aa03220abc17b0191026e04d80d080ab0154002833c8287001422b87b4825b00141188a068193050c0968156809f09442f280c88043013c068401d807a007401040e38c72038a059c0b313ed05b61df801d0621004e00980d082c722cc0ef40f181e200920a7c2fb037a281a0a6c03d035d0526002831e80ab01540684025985a27ec3a380248287050c0fe4145985e27ec0018c690501050e0a7801d028502960528a068047008c503406580ca281a022c045140d00f601e8a06827b07b45034139803a0522096c01d029902160428a06820300740804049803a0122091c01d074102c60588a0682430a9c503411d803a068a08ac01d0339044e0a28a06805b00b45034111803a0a52086c01d0565042e00e886e821300742f641058aca281a081c10b140d03e600e825e81ef0ea450340ef903a281a075c8bb140d03a640f8a0681b3201c50340d7915e281a05dc987140d02e645e8a0681671d2c47b40ad89c6) (ReplayFast.packedGroup 6 0xa2007c03b01a2280c00780170be6002c4ff801d0f36003419581fb097a01e410782890c42176c0128313002617e2014c58500ae05d2010c00d000a176c2ec802114050046006803d000a00440148a03002a00e42ee40378062003401e8005007e003c00b85f31406058c0124027801a00f4002803f004e176c00c4031801a00f40028a050baa27e401b804d007e00c400e804a809b0344001824f0baa27e42e780a9006e27fc4218075140a05ac01e816f08ee04cc278833f049208140ca8049047e070c341830d01da01641a487d4806f17642ed8005006e280a025c0d1000627fc03a816b049e05bc2cd8477026613c430e805b065609241ca83930d06089403c805f075a0f641d2846d028e1bd2024c0d1000a281404e802d0065011e06881f705e61b42000c0010149010e00080b88083000404240238002008a01ec001007900fe00080c0807300040354037800204d201ac001016100ce00081128063000409d402f80020202016c001005900a60008836804f000408240258002040a010c0010761007600081cc803300041a24017800203ba00ac00101d5004e000827a8023000404c400f800203a2006c00106a1002e00080d8800f000406b4005827e00060038005001627fc17d8000800b00c406840018016281423b800502660efc4ff84e3000227ec0688075049e0da40c0807902ee0812003c0050266138c003888f001a01cc007888d000d003e4fb824f0e96030a006c00d000e223c0058a0508ee0efc4ff82870ea20464446871b13ed00365028477026600044fd816b0b4a066412780d0800f002c5028477026600044fd816b13fe138c068824f06d20e6c0cc800d01a200140058a05000227ec0b580510266093c4ff807509c608144fe80830e96003c3cd800b13fe138c00382fb00c20a24311878a801f17544fc400d8b4a0a1c1ae400b81a20004617800f1752003460d895f000a31a44fd81c513fa28140b5835302da31f447e81dd049e166c46380071106014401a8767028a064c3838ca7123205f404d82ad1a5e0a8c6dc82b90f36110c1d9885100961d846ca88cb0fd609f40b8853f080604a4325877905ea002c3dd87c5079d002e6dc803700163822006c9fd140a0efc00789f9000227ec3cd8883001a0c3c0b684bf014e08d2006c9fd140a00044fd81171b72329c617800f000e00fc00689f901f62ea40028b9301e231a40a281930e0e24646a18d2f08860ae442e807f043a1de407a80bd05ea1a343cd888300d201c463e80270a7e00dc09b80111c16002a008c0070b86001c0178920801f17544fe400d805227da000c001000e1b72005c70b0b12060c064400180022a844fe400193fa00042ea89f8800303440318a05077e001c271879b0002079c0858123022227fc1f083050ece220c04b85db001618843e08018800300042ed800d000e176c2ec8077140500364ff82fb09c62814003800d0d5e1f0c08a894f14061df4044400d81a2138c4ff82fb00b601d40008551000e24c43dc824f01521764006800f026204ac027830d03de0eca007c00501a202a44ff82fb00ea018c271820703d2003c2d1876d018a0a1401881f6801f001c4988655076500363ad88c501c5000600280d100c6138c502824f026611dc2ed800d1106001c3b38a0508ee04cc068824f0f36018c00580010bba1f0c5018155001e235c04385a6801f220c5028477000a04cc068824f0e621e6c03183bf09c6001c4a385c30c3608e42ee8151040619040b3815511660c0c2188165052e043c46b832f119e0c140548279010e01740c7836f016602541da81d308c60a72006c9ff00ea0bec041820508620a1424e8331110e00cc3b5400b800e001421885f5040607a402880d300aa240a003c9fd000e17545d4400793fa005c005852f140a0014068800f001a02fc0568045011e07d400884b3140a147428f800f01a2001400680bf015a10c41df83f9054a03ec06d80e5000e365429581d71bf236e400280d1001e003405f8a05015a011460d874918d2057c0b08ca7077e34bc16980df0e0e246415480131afe0b2402487cf004227f400a8c2d18fa173c5c982e7036e02d46cd877900a601ea00bc5d513f1002e502800501a2003c1df89fd002a27ec39880bf10ca001c09984e300ce002c50180a10066186c04883b5052d004600280d1001e003405f8a05015a011460d874918d2057c0b08ca7077e34bc16980df0e0e246415480131afe0a94164804908620fe4070808f002a27ec01086af01f627f43988c2d0022039423b8865000e04cc2718db9003a17dc5018e09094a1e7430d846706462e4c04a86db02ca067c0ed850b009a06e40c481b7109a365409c4015940a0014068800f001a0efc05f80ad008a220c1fc843101b60384072828908ee2194003813309c600ec0b580410b4e002c0378035040a01f402c804707660d9425980ca801f27f404f89ff140a003c0368a05022e27ec31c8a0309c60efc0a081e70baa20ac4a387d3015202ec19c820304c6010c086400f8baa00e46ca809f1afe005c15c80251a5e350c34686791b36173c5c9824d000a31a40af8161140a329c169856d18fa03446fc8db9011a1c1c48c8057002a08743e7877900f61e6c6538b9313fe220c6bf80bf01a200146dc873d001e1744616813300760dec09287eb0c7d))) (q (ReplayFast.packedGroup 3 0x27fc50285d513f20f0413280010046001c06880030baa28144ff89f9000200144fd80350b1e00f427882030786006401f80ab052209142528a02800f0bcc3bf85cf001d000606889f9140a09941d183c1006a04cc12784f100ea001403281e51406011c045802b000208441e1822f0082001c049401181260c2c06a400f81a2093c2ea89f913fe210c00189fb007a00d4278805b03f60a4412284a51405000e0688011023e00dc0188a050572008400589ff1b0201d4278802d1c12003c06883f31b7236540018c69175205a40af81591bf234bc00d801f0046082c6a18ca70aa20b4c5c9856d011a1ef438387cf1232) (q (ReplayFast.packedGroup 2 0x4cc032833f0e6608140248885094a280a000c0d10baa27fc01a824f13f213c403a8005140a0004004833f007a02a400380d1000627ec2788857007a00d412780751066129450140078b9e003c399801d029e001c0198010801f03444ff84f10002002442b80a90b9e003a003c9ff05fa053c022400181a2) (ReplayFast.packedGroup 1 0x4fe8a03000a0004005802f008600542ee40018b9e0344000800313f6009c002800d049e03fc01e80a90baa27e44ff84f100ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000008000000800000000000060048010000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000008000000800000000000060048010000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008000000800000000000060048010000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 76, 87, 90, 101, 102, 155, 183, 205, 207, 219, 234] 0x4000800a000008000000800000000000060048010000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
