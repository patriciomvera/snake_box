import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232462889)) (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x10d1a7)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467891)) (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc8589310)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1be17c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e43b839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122894)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619431823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22844c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c678c7)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121812)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0x10218428821) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe618c29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac678af)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374688cd)) (.fork (leaf 0xba1542681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb4561234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xce18c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x9611421803) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x123896)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1c61cc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xca58d240)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba56d236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3746a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb255d2b8)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xee1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdf5b724c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d63346584b)) (.fork (leaf 0xc21742d855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744681d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xce595242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xce19431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746689d)) (.fork (leaf 0xf61dc39863) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e25c4781f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ca19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12781e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x120890)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15422843) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742d84d) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10614b) (leaf 0xb155b2b4)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xde1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd159b244)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12689c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2844e895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcd593242)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c32863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x73066)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f89d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb5563234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xee19c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e26c4781f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c66891)) (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11518f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da394668c5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcb58f240)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021842e851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a25449815) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629c51883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c658c3)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcf597242)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba15426845)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xda1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec568ab)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144858))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xf616c2581b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xea1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120810)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de344678c7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x112a23)) (.fork (leaf 0x16a2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e434839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd0d9a244)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11e80c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2344580d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12681c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c668cb)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121892)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb4d62234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x102a03) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd45a1246)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b9370)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c668cb)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11218f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba354668c5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da39452865)) (.fork (leaf 0x1ea1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcad8e240)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021842f851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61d439833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1a433827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd259d338)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b736c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xc21742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xce19431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12789e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219422825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c52865)) (.fork (leaf 0xea1942a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc9d8c240)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c658c3)) (.fork (leaf 0xba16c2681d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2844e88d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe619c32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x102145) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1722d41c835)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe0dba372)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x128820))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca31452865)) (.fork (leaf 0xf21dc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbcd722e2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xc21742681d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11a804)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3585b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x123816)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10e18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb836e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0xde1a433863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x122814)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa34c62855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4781f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x20220438841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c234467851)) (.fork (leaf 0xda1a432825) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239471865)) (.fork (leaf 0xf21d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc7d8830e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1942682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec578ab)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2652381df154e09d2182c2af10710c0e75181a11d49045608a8a4485fb103c567840a85f7373c6f142f99c7a066471f42ed9d8a0bb217bcad10ac10bd63be8a4885e711742ad42f1949619d43d342ef949e144c1b542b5856a3b3a176c2b51d990bae40a883685d315cc2b142e58ac62acc2ac42e38af2157a16bc3c115820f0a16aca470a2609d2168ce75099a39da163ceb90b123aea15bca4d106e2c4c41a42b59d92069476542b1916a0ac2159c75b0eb205f213bc17104ed0ac6459817c83bf077c52342af90e221cc531427784ee2922156c7f510c50aae24b8ac109310aa638a8a4a8547293c1518ac306d50a8e1b78a4e85431d5452b429f887e293a14dca490ca6294a13bc75504ed0a562ae8a568527124c24d80a3099205fa13bca4914361dca13ac1d9148d09ce43a886f030109b6481826c84e3109c206826f87560eb40bd426d920e0602135c5950ef109a608c811b02fd099e44c889d02f909964348a4e84c70e8c1cf817a84c3022c070425f87520e9c0bd425d86ea0dec0bf425b9dd63bea0fdc1fb1a8509660fd8d4084af07ec69f425583f634f2129c1fb1a7506a60d48c5c84a306a462d424f83523162126c1a918ad092e0d48c54835b06b46274249835a3132123c1ad189509160d68c48848706b462341b1836230c2120c1b1185d08fe0d88c2c847b06c4615423b836230a211bc00b184108960f78bc8844307bc5e3421f83de2f1210ec1ef1785086e0e38ba6839b07345cb4219839a2e520e7c1cf171107d60e78b8683872de40fa81c316d508560fa8b668423290437f420794821812102ca3d0bd9080e51f82e28403107c206410f821e29120fdcd37000234e20fcc77f0f021e0c3c28181111a224453141d383aa291a0e5c08b010107264bb897902f900ae526833900560d020e2cb9f174202720d8cc25030e309a0d6cc43188a05c60b886fd149105c6523817114a906ae6198aa1186906a6628819518a504f633b8a4a81fb30446078be315322f92005c00b18162fea005c1f901fa07bc5e581ed177a074c5d681cd173a04f40d581ad036207140d4800b1df23bdc596400b80162cea0d4c1a9169107160e48b52836307145b041ad83622dc20d5c1ab170104f60e58b8e81fb07bc0f681c7039a073c5ef8be1179a2f3c5e48bb917762ebc5d48b97171203f40e181ad16d22dac5b28b59027a2d5a07ecb7916e603f452241f983de07b40e38bf517ee2f8c5f281f717b62f245dd8ba7173e2a1c5d041f797ca2f8c5e68a93179d07d60fa8b5503062d5a0fac1ad16b107be5df8193178107b60e381d31755071e0f681ef038e070c0d68b7b16fa2dd45b48b6b16ca2d6409c8b5683df073c5c541ed839a2e620e9c1d3039e072c5c641d3839a2e6a0e7cb8300062e120e6cb91030a2e4a0e5c1ab038e2dfa0d5c1b103562dba0d8c1c503622d7a0e2c1c9038a2d420e4c1c903963bdc77a8b2a8397002c59c41c983522d1a0e3c1ab03862db20d5c1b103562d720d8c1c503622d3a0e2c1c5038e3bd47798b28838f002c59b41c583522d120e1c1ab035a2d6a0d5c1b103562d320d8c1b103863bcc7788b268387002c59a41b183522d0a0d6c1ab169606b40d88eef1dda2c8a0d8c00b166106b60d48b3e835706ac0d68ef11dde2c920d6c00b166506ae5a081a9947e2cf2005ca3b165d00260048ae30015069e0048ae1001506960048adf001506860048add001506660048ad50015001e0048abb001500160028a73000d06560028a71000d064e0028a6f000d000e0028a6d000d00060008a6b0005061e0008a69000506160008a670005060e0008a65000506065208a3d14bd05fe51f8a3b14b905f651e8a4114b505ee51d8a3f14b105e60058a39001105de401800682eb200400341738ffe001a0b7c70d000d05b6385800682d31c2400341678e0e001a0b1c663000d058632c80068297186c00341478c32001a0a2c617000d050e30a80068283183c003413f8bbe000a09ec5dd000504e62ed8002826f001c2ec8004826b001c2eb80048267001c2ea80048257001c2e98004824b001c2e880048247001c2e780048213000c2e68000820f000c2e58000820b000c2e380008207000c2e18000820316d400440ff8b42002207dc59f001103e6290800881eb147c00440ef88a2002206dc44f00110366226800881af0bec00240d585f20012069c2f70009031617a8004817b0bcc00240bb85e2001205cc2ed000902de1758004816b0ba400240b3856e0002058c2b5000102be1588000815b0abc00040ab85560022054c2a90011029e0c38004814b060c00240a383020012050c17f0009026e0bc8004813305dc002409382ea0012043c147000101fe0a2800080fb050c000407b8176001203cc0b9000901de05b800480eb02d4002407181660012037c0b1000901b6057800480d702b4002406981560012033c0a90009019603f800080c701f4000406180f6000202fc0770001017603a8000806f01c4002402f80de0012016c06d000900ae03580048053019c002402780c20012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3ba212dc25b07fe0ff476f43ff844a3b9a181c3031d420ffc74b430386063aaa217c42f1d3e0ffc74a442f86063aa21f6c3ed1d3a0ffc74943ed86063a9a12cc259080638ea12cc2f91c8d095e12b84031c71095e17c8e4484ab09542018e3484ab0be4720424f849e09541fb8d6084ab106c6b7424f880e35f2126c24d049e0fdc6af424f883635b2126c4071af5091e123824d07ee3572126c41b1ad5091e2038d78848b091412383f71ab5091e20d8d68848b101c6bb41fb83f609142298d26848b10a469a423d84b208f42298d24847b10a4699421d84ae08742298d22843b10a4698421984aa08642298d20843310a46974215842a093c0e78c3b048d08561fc8c6483eb07d41268245047a30e20fac3f918c5071610e83ed038a08640fa8215085d11265228449149e257c529429f902a2064405829f0815069e0d38a308103061404480808293061c22d815102910d3e265834e857300041618459057100260048a368343141c0d084cf0702148a0c4c195099605940f18157031115860dc8a9d0375157652b856115a615722acc55914ad157e2b18a56896f12dc52a455b8ef629222a9c777149115463bc8a488a931dd45244543800e1f622a0c0010fb906960d28a268a7f218c5274539834e16da072c0e5148514de3548a428a6b1a9c52145338f4e292a0c9c1930cc914c647d8a528a4f23d4529452191fa294a108c1710421147e00082b88a2306644b5450d907e2932285c83d149914164368a4e8a03219c52744f5830e052219cc185010103a60748a4281c3038452140e381c6290a073c0e71485060e19c8a4c8063060c01841db83b6291a19bc337149912e625c8a548983130452a44bf897e295225ec4bd14a913be0ca818889cf068429141d783ae291a039c00300e50da61b48a4e86830d04526433f867e2932272c8351499138e41b8a4c89c3069c51844d9907629321b8c371149d0d9e1b38a4e89ab23e452944d391e6294a266c9eb14ad130e4f28a56897727a452b44b193ce295a086c10d1489042e0858a44895f156c52b44a7830a187a11fc0090b75087e26784d514c1073e11f821f1832306c6088c0f01fa129c10f8c1901fa306c5fd8bff17d2073c5e6813d179d129e521812117f22ffc5f481cf179a032c5e7421f843e2fea252cdfd067a37fa251ca4b15fe1e9a250c0cf019a05ea24fc42d124e103a247cc910e6e324a230c46102f504460888a44890b290c061811f01c510be2178b76843f087c60142c7858e3afa240c2c71d7907160e28ba287db0fb45d9447f9072293223dce991d36146c52a44799b560df46d641d9830a0e8c0ec447799c21e1c67144739bfa24246ff4469907a17ac0218a428677293419c80bb0675114e68e81ef1a3511466d588771b59113e3b98a48889b102c548841481bf290c0708a8f01bd112e137856487c309cc1f0818083bb0774523444583de1f145238a450a32015c0e9444182d629243e28a46887b27ec4fa8a62887318b43138a43084603821c7c411158e102a1b6ca4f060210fc1c742e5859a161c24942a78592132424b4237948603a453b80e48443106421c84148437144c0c784ea83ef28a42f741ef9496291415387cd148d07b61728a56838f29340a2814b106906c61b68a4e835b1c94393817c835712ec52a41a9898e0aaa076ca4d101626fc41f40d19b560e346d6400b835610f40d481ad039a31040d882210436002c0e381ed03de308461181f701da2f3c5e68c11181e2e7c5d080d10d0a290a076cba7177608dc5e68c0f175e03b4522423797922edc5e38bdd17e22fec603421b84362f5c11b80fd17d9088611b80fd04422fc4604800b184510f61fc8c68835731ec63c843d035631aa21ec1cd187a0924128824187f2319a0e6c241087a087c60481cd04422fca21ecc1f043e300c5fd421f839a2fbc5f681f7039f070c5e941cd8386086c5ec41c3843e10f422081cd039e10bc0e14441838a2e9221ec3ed176910be5228b7300b22dd2214cd29000e34aa20dcd63000a3592203cd71080e35c41878d72880f29342038d71063635ca203ca4f101e35ca201ca451c62111471943ff9d1e0d4474843fd9db6069c76e42259dc60024772422184362f7411283ed03da2ee210dc22107fa071410d43fd87da2eda1fccc5f0e52292a1fbca5307ee355c6aa82e114a90fde5278d550ff2355a1fac16503c607721f7ca4703ce012c13a428799c20a1c67143ed975e0a6c5d843e3981e304437386e503010766046808083ab291c0ea809903b10f863f3883e87b31e0c3c0827286d70dac1ec439b87360f6e43b8a4c87b3207c412840c87270e741c9817e8773295c4f28b1913d50ebe033806b04610e6603d807504610e5e58089b68723157c52b438f949e09740bf804d05450dbe4b7897102f90dae4058427149900f6134803d01c50d9640e882302f9016e0618a4480b3016c02c8a4686c713cc22f849286c312541afc4c9099605fa1adc4ed09ee29821acc88b112a06021abca550136029c25e4353812e03821a8c501138e29321a7c15705550d2e265815709310d1e2608aa70975016e02d8603149d0d1637486eb14c50cf6489890f03010cd62c383bc86671e4c531433191ee294a197c813106d0c761b58a4e862b325c656411382262912174c45705d10c4647e8af511f5) (ReplayFast.packedGroup 6 0x1140e2469b9c4e389434d87018866290a37fced904491bf6034806701c91bde0ad81b68deb266c4cc81808a3b147428789b68de330440908c0e8ddb25b44f746eb943628842af46e994ae22b437046e3806a00c2370ca57143612ea024c033009200c236fc50f09d51aee4df86ba8203125424981010cc51b764e88a468db726cc26141a79386069a36cc2c50dad05ce23f817309c51b5e16f851e886725142198a4c8dab00e4018467b949a09cc0c087e90a1914861c1817e80132864004416189a619ec290816103011b4e73d8e7d05a2399473446b3812e1aca368ce691cf11b3e0b8855a8d9b33843c88ce28d97059427741f58cc60d1a0e1cddb1be2381a07ec1c301fa07d2364c25b00860712363cdb50d8b36246cf46c381ca00a407041eb992207ac64946c182fe180c01d863882bb30d40ae8c32835729540d58ac3097d02be0bd80af09251afe3ca81808d7b023c1af46bb86a21aaa35cc24104a11ade65b8cbe8d6b00d431c46b382b608ba358c11b14891abe4bb86a88d5b33843ca8ce28d57056c24c41698aa205a42274009939e0022354c7e10a811a9e28e8a468d4b0c64189817a84cb293c2808b1104c91a8e6e98dda8d43295473382d10b9a39b473d86668d3f35141698d468d3b0b140bd469b9c4a10dc7134663898e198a34bc52102c2134a345c77f0d151a5601d817e8d1f1424530468b8f0a298a342cdf51c15020e04183388cff382c70e467d887e291230ac0550c2919ee5278a530fe614840bb85048cf3293c13981810fe6141233bc423081919b621f844c8cd70f440bf46699d32147474d4667885e100c15a859704820bb41284665843e05fa331c4c514c119863fa87e312de150232fc7830301195632a8a548cbb1044564840c8cb732fc66a465988fe2c2c26c46578c56129a32ac4c50a1212fa329c627094d194652486f90f02156a327c16f02da156a325ca4d137e19263f6814789c6051c28646458af212ba321c4f30435031e06380c902f518f64e689b9136d060e52684f90082060a31dc9cd137626da31cc1b9153e06fa2f7c2730f1e17ba318c1ff03fa17e2317c2910a6518b622d845902f5189601a835288e325ec52b847114a9187e0a7861d82d613d230dc7e30a810f861f08a4c8b1316242b984ba88c3079c01f856088bf117c230435394860a341a9461982b613fc16682e515ae124230bc2c10a3d185601a80c9031a00c2174c2e914ad184e2bc808d0779184652b857503fa12ba307ca4d007217fa14cc2990a651836237846d02f5182627f815b0c0b06d455581b68c07078c0f3817e8c03025c1de45ff949a0b3427f8182868f0d1c52a45fd807e079c0dd45fb94ae27f44b684b08bf30c7c190817a8beb2b9452180430bbe038404b45f392e625d40be45ef855e1e2413945ed92e6179e3fa85408bbf10cc4998a4c8bbb1c3c52545db850a08b21bec88b06fa2932074ca4301d22a1407145d9812203922ebce571cd509567268e2904a917567018e148b3f375c6f9459d9bae37b22cacdb11b8d086610c8d9a8b2736146cd44299b0a3682203c429080d163e6738cfa8b07339c68043f987f233422bfccbb19a115de65d8cd68497092c656423b847632222b1cc6f1911148e11d8c8288a731bc641441b88361654702441b87ee164c6f743f787ee163c6ec43f784a6160c6e44253848a114c6d942458432106c6ce421987ee086412282531a990fde1fb8d868433148c10c857f1a25148e283857719f9141e267856319d1133e1fc852319a50fe61fc850719790fe612584cf195d092e12183f91931090e11d824b1909072e0c2801304be072a11dc243047631c201ec01d0036290c061803c84ef0a6c0f7827687ff259430643fd94461c0a181ca2b0c110b9e2ce82e68387070c2cf41f583862ffc0fa83ff182d090e0e1824307fa3002163c303058d16661818598885f10bc2cc45d39ce63a022e8ce711d01173e7398e7e8b9b39c473f45cb9ca6398a2e4ce531cc1171e71082588b8b37ec70845c39bf238422e0cdfb1c1d16fe6fc8e0e8b7b373c6f245bb9b4e36f22dccda91b7916de6d38dbe8b6b36a46df45b3849e36420fdcd0703f516be68481fa8b4f337467945a599be33d22d1ccb5198d002e0058ca48b43002c651459f97fe090a0e1c59f03862f522cfcbd117d50896769822484a33b4411242499da63b5a120ced11dad07360e68c8c842b0734645400b839a002c64741cf842a31ca0e6c59f0482094412481cf039a30fa2cfc21518ed166e10a8c74844b3b5411242b59d8e0ad2163ceb7058d166675a82c689033acc24045979d621202181ce8d060510be745830288073a1c21743ed9d0a0fb212cce2f04b1095e716825685f338ac17c84031c6d0be617c8e428b2b37ac2c9cdd50b1f37142c1cdaf08a7366420dc3f71b05093e6a9824e849b354412642479a9e091a203cd4b04890fde1298407083635241fb8d588837106c6b34407880e35d20fdcd1903f508f668b823c843b345410e44299a220862129c57f04a610a468784531a3d10a62148d2c8aff33e42bbcce50ac7333c291ccb90a0f32ac267cc9507f33204125c23b18d9090e60a81f484770ffc1fc824b048630dc609823a87f30fe463043ff97fa0ff65e88be6838b2d940e2425b96c60712112c25b044a0ff47704225844a))) (q (ReplayFast.packedGroup 6 0x10c14681be907b293426c85f50a1920ee38f8a4a878702d405c83c29073035c06283c28f4f249c2ef87a7017a0ef2130ca4302f6031c13042db85b6147a41bca5704be191241aca430862010406f41cb8f86072a419ca4f00ae10fc1b3483183d2079453046298c52129a015ca4d083e0b34015482f98d6158c64d8c9d03d631f4229460b887e1a9417e43fd8c160ff4108405980b22912170c2e114a520b645b8a528b9733841408ce28b930f0c54483c48b4b169466c8cca84b309642e5424784b2172210ec21d048d085610a8c9e8ebb073465045cb8eba172a127c75d1cbd0936126869f049e364a414c24d1b1d200e1268d8c84af387c12b46a794a62884524451b8a36293c4e986a68fd7005440146d9820e1faa167c10912ee0d9434d82cf0a810e7e189839f0db11fee44d87fa8c03161c30040e38f5e038a386c28d0e19178e2f08a430bc61c5a39fc1970e7d1e3e22c86d88d5f204c3574661902619822f6c8b30bd9187e0c5861e88d311a452641cb801a072a060c05101810bfe23682fe8c3b22e43c7446b88d61872311c7430c4618fc253400992b6002232cc6591499158e2cd85628bb31764521462b8e8618aa364c6c91491209e414882702f905ce4e2817290571fb44df84e2904b280425d4823943612ea40cc74b0961015602a836690231794285480f82b608b2188c31114a520363f68a4c900b387412b48038c1a1b5a400c4fb098a126a370ca57113628043a286e08ffb226c3fe47ff9136295a3fec1c90ff728043a2879a88c7118c232817a8c5718ac3e7413d887e105a065c0cb027a290a088ca45022229f4089447b88f617223fccd811b111fde40a8a4c818303040c686e28fe7090c125831503d631f211bca43011e08da3b1ce0705f31d8c70c82f88ea31d4c3a8817c824f37f41eb8dfe80ef30446078127148901be03780768cff37d433f82568fdf0b4452a47eb86de1f942a047e7949e114452647e19b562b346d6438b870e0e2c530439b87360e2c52745d58baa095203bc07704611eae52587c10f5614ca3eec80b06a226da372c1bf14f606f2090c1210dca290a3a3c55115f6154a329c7430c9a194a338c6710c4e1d0c3e7431b8e8e290a187c31b061e293c4078a4c846b034c0bf4071845e01c411a47db9492332c23b87d999aa33aa3ebc587012e08e23eace7b08050fd61fa8a468fa700ec0f381c08c4b290c2118a43019218923e8c8ab115e05f23e7c8af0f9b193425347cb8882111217fc3a705820bfc36b421f823a047c10f82688f8f33c46658cd48d5b1b3435681808e9333843a48ce285c30b8452a47c3817e03040bd47bf8eba39723dec51303a51ec63d889c909c11ee652a850f097d136e26d8a548f6b1a0c340817c8f670b2c3cc410d82162a3c08647ad8536134a30ec1970c391e9e2ef892707811e7e3aa879b943627ba3ccc3c5150a0efa177c05705dd14de3d786370a6d1e5e27c87968deb1bd4001817e8f2f01040db404d809a044a3cac16b096d1e4e4ff89ee8f1f25cc3c441dd948e076c53e81dc829f053c3c6c28d045d1e26408861a8f0b0e24530477f8bbe249c1de477d902215020efc4a30a6607bc0ef46b18cea1ac452140e394861ecc01d80e28ef71eb43d981b88ccf0bc433381ef04e91de60ab84cb093901a60878069021507ce6ca8a4f1b6a36dc2288d810b2507c66488c9303e207cc0bf4777845e02841194775823a047c530477381ae05fa179ca570ae60bca37fce670b9a10bc15a8e6d1cf6100c2cb82ed0dfd1dc603b806f04590b863fc82e1149d1dbe2bc83bc8ccb291c0b281e303b5026652a84b70982026433246a19272250c53142cf859e293234dc2d30cd21502333ca4b0cea128a0e7c15d18fe291c63581eb039e321c64d425b84b61a822e3c25b0ccd11ee34d85c684ab11ec34d825487db096c1f642f98d360be22cdc15d0b35101e34f8406848f1a7c123450782ba07142838d00849b1a7c12645b38d3e16ca10ac15d04291dae0ae81ce847707140ae823a839b05740e643f7838a1a7c0ae83f71bd909160ae869f038a091210cc1c502ba1a7c10c43f982ba07141fc44cf82ba07142674253838a057434f82531b8d148e0e2815d0a451d960e2815d0a0e33ea125c15d038a092a121c15d038a090a07ec15d038a03f22d1c00b0b4510be12d842e858f096c163459984b61662201c25b0805172e23d85ca8b9311ec2e442578d36095a12cc69b1c4609623b1c47b1c9d1d7623d8e508eb719bc339817c8eb3250c270474f8cde19cc0e4474d82fe0d7c16584948e931e6c3cc81808e8f039c53a80e48e7f143c0b581d28e7b291406181108e7702f40bf460980820a34304473999c20a146714737860e0c340bd43bb812e161c1dd472994ae1d5450d84c28e43294c50d864706611c6621182d68e2f0a34070471386ee0de4530471192a224821b8c25d05ba0dc2387ca4301c62a0c073470d82b61c32359c5870d651c3602084ff03811c2e23c8d9f0e1335fc6c447079b6a36dc23c8d7f0b251c0e12d8e6f0da6174c2cc84030dbb0ad42cb82ed0dfd1b262a48b03089d19a6403880d02f9137626e8a548b4326fc4db400b82ba168400581eb18f9002e10a800a88f739242388e4a84b711ec5278a551d3619a436e41c58e0607143648a430bd6096a381ca4d04b6) (q (ReplayFast.packedGroup 6 0x13924cdc46311f515de18a85768b2f100c1f68596837706f453a81ba839f073c485482f905e242a48dcdb7123525ae4df87250e4e205c4b5498b9316261c4db491d8f7e2472240c663090120662388457103126665238c7f03d609124cbc41f08251eee4e187bb0eb1070e4028db504b2070c12a46b9856a1ae2240c25b093504b6608812d181d0bb616383ed056a120412482ed0449126e24d8a9f092915b627e856d08560a5c29c46c78cea15c2097cc0f025e1b1a4c4c725035a205c354497d832a1bd22c7c58f080d08661f182188387246c0e182f892f7017c0704975849e39b24b0c15102f5081e02c82068b1f25542c7475d9b5636b426e875c8fc331ac5238c7f03d625820f9c91b0fc207ca4b9cd9f12c508be2a7852d045d214e28d896d0b421c74405885292d70dbc4db4281850213ba35eca430996087c35e49699a0608f22b8c7410f5e14ca212c5a9084a15c24b3c45706be2412429c853148d00de01b823492cb326c48549639b6a246a4b0c4530629257e0fe81ff02f52576021804109c5256e6ed8df0808f24f4023423383fe1a92118c231153a08ca4acc3151981255e2d089b706a2124a4aac3150afd1ae635c894f87da253624082ec81f336d448d8dda81eb03d407c81bc870736ac1c18dac8e0f1c1c48d4039807215824a4c645000a1ab2451ccc11145251e38e8a4a928b00141f149338f7e3abc4994941843a330467f88a399961f6c66a88a2927f37c43b1493b99fe087249bc085067124ce7368e7b125f100c36e46c78262298219fc33f149915c6147857086831b1c48d433f868229ec19f492d8aea056c27f84630925011e13980469257179423f46bd8e1e290c01d86bd063517c614e810e86070c0c2f8407d80fa124a494c927102a24822cac26f0815086610c82450b2a248e23c8d7e9207164c2ca490188762912086c10d1489206652b8a01103123ae0a984f48c531d4c31447e58e2a292a363cd97149e29346c084790d8d0d961b287e48c53193431448e98cea24023f2c7e512de179a470c7e50bcd22a62f587f3927a1fb42714597858e12042cb47079b2e293c6c58d9f0e0d094e44b82528c8b33844728ce287c3295c1d08644808f19642f283e0806700cc023475d90f6060234fc9031495159e52b85670b1a157a2cbc2b505da1ae220dc59705d9096e2b3856d14c10956475824f04b5071647088a90fe5057647488a911c21d7412a869f038a057420d8e148dff23ac37f470391d61c0a48ec8eb04b5171e47585c68b2b23a42ca45079152238428345bd91d216f217dc8e905f508ee454823a87ef23a445488e10eba0fda10cc8a911c208621fcc8a911c20fe2267c8a911c2133a291c8a90a451d9645488e10ec9092e45488e10495090e454824281fb22a407e431591c20c522d1c8e10b45002e470800b196a332215ac8eb05690bb647582ec923723a46e5491591c232ca485c8e1196124264748dcc85130a240f281bc84a7207c129490582b615d424e490394aa143c38e8a46808f011c0184901948a10fc2054415881a2a5420a465f8f02197a47fc15109e923f601c805091f7056c2ba849291f312842054253925619d43884183949a109c0c1424591c223a445482450b2a23b412946dd91d6166436e4007800e2982451cced196e15fa2fdca57114617ea47bc8e11152148c0f583148b07160c10e48f594ae27fc40c40d781ae029c0bf4027804e00b4184448b891612341de48f3949a13fc19b48ef82b621b2476cd950fc2365a475cec10d4e3b0a474cdc1074a370a3e3ccdb0f8d239e522835f00d210ec221866285df0bbc527467d83de14ca0e3c0cb0cfa0bf20a5ca4d038e052c58a850a91cb0a14140817e8e471c8c0c88a4691c3329c3ab8ca891bf295c2b983a1095d1d5e525875714910bce52b85b107420bca1becdab06fa36b246ec49b1546125a442ce071109236e21388c691b31efc7364821903620840be48d78b1e101a46ac2cd0ae6126a467c59d0ba92336521809108620c6a464c41315961042207c43f0186103a463c43f0186104a462c8a9148a2fec37882428a4f294c1988b1b0a4d23060be87d10a8122de41688ad083e104a458c9310866105244ac89511532f340658bce914b200c6d1477d91561df2355c4f30d55228621180c30821205e409881702f9227e12e827b0e25225607e8bfa912305fc1658292911b290c08d80e8872736ac1c98dac911708746758cfe910b0be472c488382a2124a03ac3bd00ea0f1210ec75d0439101e3ae8406847b1d7411e45af8eba16ba0fdc75d03f509163ae824484331d7410c42538eba094a248c58702b6124456b849280a3033c0288030910315a42b7883090ff15bc29c40e9948600ec074479b915a1e6a43eca57115a130a43cc1590996126235bccef0f8e11dc35b486d8b0e08ba435ca490f8a1d440be86fb05e913766d588851b59136e26e84da8ae315c429c46f59b5636b4068852089b7136c37a4869811e03aa433c0a30935219600b801104dd218e6d583591b592176527851900ae0d9a11bca43023208da42cc1ad1495215634081ac90a7146452748518b1615cc266475d9a1a0a4468541cd8eba07344248c86839b073464f48499922324c63f8aaf18f9146e28d8a54908716c4420c3a10ced02a611780a9046120fe38e8a4a837f) (ReplayFast.packedGroup 6 0xc4239cc73903e11cbe4a68a550bae1cbc1f642ad92a20ab253fce0905f11e4e3a5879294f70b4c2e44a79858a124a53bca4702fe180c04d81dc94e70fbc538ca470c0605fc0b281dc8d2f1a5c1394a6f9486078c301826914db024418d4a6b80ba05ea534c07b02fd020e04f808294cf022c18d4a6583de0a623d4ca4b0f521f0429948898c06077238bc67501961c5c521436382b60d8a443cac506d10bae52689bf05d507e6444888703f1297e2cd8a4718fe321c5124a5d997e292466d86b6944f18dc49e88e2878f0b341e34053948a05ec250805300d115f62be8a26914722542cd8c8712ca228a36ec4030db9296e21189dc94b3295c2ba8457095d275649e89d48db319a436c481190ea2042203cccd080d2946044866c9483110c21d8830947f0b2c3014a3d948a2fec378852293d311541af86aa8f171e2c2f747019afe27a2320c641094d10b6216870084bf003412f808d067128ee14d810a901f1ebc2c380950522203a51cc7550985069e3db89f7034d28de52a862d068d04a6522835f0cc6012c14e8129021d20d618b81c69037290c04b828d1069174e40d87b4862b399c2e98a54843b22542cd8c8712ca114c18a88a3196e08746654a358032006c00e836c9467205c34d817c91131a2c44481f894630d7c4d4c2dd0981224e0ac84cb0929223e40489a88f1b223c449466d82b61e32290c5b10cd90e361c6852090cf219c2494a2f82f6257c3e189368dfb1bf40884367863a02dc1b34305949a202c182485785be257a41bc2e110ae0d9a277c1ef09dd176e04785da8e93290c14687488fb70bec2df4713884e09bc4ee437586ea0dec389478592be20da327c2a5047d0a1e16e837506e509f66708ce3050e191413e83850f0905be0b782f50c9d1036063840c8e2703fc38943838c6a0942068c9630fb60e0c068864511ad19263248a4c945b257c4d1482394ae1d544114a2b809e0c72514c4a10825209652b874b1049028e051822c944f03fc116472f85a239e2315c6810c551b4652a8e6705a21b42277c1710e5e074a07fc28304fe05fa07dc0fb01fe13ba30fc1fd0c3d28960f58964870f291402b839b070e17c2511ca231499224e4498a6283c305940f045498a92154c5838a4894470d9c1b9880910ee1432040c1ff010119b618b866c8277209c4904073827601ca3ecccbf0fb224ea510c4f90435075652281d5133d23ae0cb81fd02d623aa50cca1914a9287605a80bb06d128660b284cb035523e621f88f88d5b015c21f883310ee0dca2dbc96d0f3d13766ca8a4f0b7616dc6d58dad09ba368c43d88030d5a2856675823c942306240bf4a0d81fa2fea504c9770359270e40189c2940b049437982508ce726fc40589b68a17290c339850a940701c40bf41178eea298414e811694031f042ad48c594862f9446249f98036006400e86c093eb36e42de49f391ae11dc44f49eb913e0fe44f549ed88a236024f5c47711ad203640684e29303260427149e9949e3654228890293cf1d6c36f49e5883a10ec20849e3883a198a4f0ca4d1016011a4efca4f1b2e11e44b9491b84c6246a1d5c31307551bde14686f689ab1dd407242498d5a000c322422584920892198c4d516220cc22fbca490f8a1d042fb412f825e304212bce0704ad1b3636683e293bb030c09e497d9052368a37cce0904ad19e64be88628ca30a5c43f45f794921be43c0865084cb293c13986790bee099217acaf505e9275e250813c868b30441a28c0e93ab18cc48388e28fb7365c5278d8b11d2367c6bf847912c5060e526830b030509463a0865f0ed9090612082508ca30bd457a86508bc31f6c49d450b948624f42f0850a85c70f8456d82e293a72b6c25749cb92de1b624e4c28d042e037a4e3c0fd08a5271607980ea9387368c4ddcdb9114d26e66f3859c93630e8448dc41f08290b8e1d082e28e93010421380e08b27258c48d84dd0b261d2446b492f9cb639a473e8403058e0924112894d07da0b4473c49159afe23a2485c7f50d5d24266fb8e0a91d310a44b1891b08a2365c2c942ed9cf20bb244fccb71996101a145c28b0cc515ae2c6856b0ab91c4e44f82790e250d963928365035918a6337862889b739d426d8e768daf286c37645d3849e39b41688e7b0ba624ba1c7c26f071d0eae1d586d68b5f060413681928397004c00a81ca849b16bc12641fb83f609322d9c5af0b650ad60fd85b284930ad41244241856a09022dec9090b7923864848de0914f24246ef4215842a24520e6c1cd122908f6682823c913332744854047808e2932363c6c714951fae06588e88ae315c452546df8ae2292a36cc89911c1071e33a81c68d37041436c467d80221faa167c107059d15b608381090d35140e22a818f09e61b7a191c30f064511662d4856c884b140c212414b819619f20a2c14502950e7e22c839e8e7f1cfc52346af914e1aba101c2e10405035e03d80d6935700ec08d81e7009601ca450c3a1114126a649387108be329143ba85f114c1269e1d084230cb926960618a44934715d425742d985b2147a4cfc269021d23f618688fc8caf193432b499d819a24de04f89368ecb06340c5817a880f1d9420348db8602109c46d8ad3081d23f60c688fc8b0733ac2c145378742265a283cde71be108061d08200843b141c10e450b8a6e290a272c50b162a)))) (q (q (ReplayFast.packedGroup 6 0x24f40b941d383ae074a491cd97149e16d42dd892310052c36187830115062932415c82b14992c2e08d8b09807603aa05bc833016e0c72583ca4f087e2bc2434c11910d12b9e45d89208677293402084f9084e0c2c19d48a9948e31f42478afe8fef29744b4432f937e1f8c19747bd812e03aa371ca4d0dc600c44548a42885b10b432e461f831e1ef2309c7f70cd516e65738dfc87530ea4309446f88de187a140c1e302aa0a02206c423081916d62da85b911da368a582c6a514592c0e6778ccb19b12c0621f80c30b29114e44a845292830e8457a47e18fc203f45fd482f8f5e18dc50788108fc320bc52589410e3a1f822f7c7570a650cce2d485ad14c105e6439887102f20ccc2f7467b8cf62932234ca4d0f020f642344add825e13ec47f438f91fa0e3a2cac6a50c2a1652086c057087e0432243c47d090e06ea495c6750ae119ee1398469925619ea109c3a105d1083656e8468837301d41de860301ba06e20dbc20d042606da57fcc8712c92bf639b8afb884e103257cccf712d1250667b894095ef1f2434545d38d021a0c2e98aca95eb1a945494af38042008c00e857314b5278e522821f022117a621589e282e729342f48172918325443fa84d28fbf1fc43ef88c0932b33646774993932626545314973825a25221e6ca4f1b2a11444b9421d98fe291c635821c814b1a9c26940a1814202940de40079bfa37fc1e6800712212bc652782df10b924964928a6295df050c2824aed8ce206b2575ca4700ae28ae523816b0a32074a351c4730d4527de6fe83cd1bfd26f6527825d0a3228ac1b847f38fe629323dbc0970af22ac2270c9bd0f6e24d44fb84e095d3293c6cb86f50b751cd602c851b0e6a074a54dca9b14ad2b9e4888dfe843b07ac10e44b18b1615cc2584ae5949a10c402085fe955f291c0f38aae95c7078c31c469f89e21a7c27542d9857e0b62268ca531bce11cc6f88e0b1c0e0c5640282f904b20c5210fc21f09a2135c3ba4ae19042254429f4adf8e2a292a56ecb0d08fd164e4b185931b592b6650687e095af376c33c896295ab0d3c47f8ad18042279a0a9c153002e257c2ba8070959f115c3318498959b110c3ba42ad855a293a565c17d0fea230224bc15108b6125a54dc96d15352336521811911990cc61988a52958f1294001866a8be717cc52b4ab785621e7a556c6a714360bda2f9c5f3153727fc2584a878846279a22fc321063e117c2fc48ff869e28ea411c58b0ae6208a22fc16b08bd030619080c0919310ec20c88c888bf05ec22f88fe8383078c0ab81c0901b2934493880c86e30dc40bf46a98cd21aa22e3cddb1bee171423d85cd150e171a43dc0c30e1d164e4b1859310f636aa536c2f9137326e470449d38b620c5c51649cb8eae1d2c359481d903a272a1c8ca5713a60e4252dc457147705fc1af8ab6889f05c42274a2d8742296a502c4f3069d279e521826914da05fa4e4ca4d15361432022c04514991ace14686b29347055c0f181ba809301240bd492f90f22afc44944a3894614cc52381ef00ae06440e948a39346295a10ac215192207343b58c6b155a324a102ca4300860812145c4cb05151cee39d8a4286b30d64526471386021c4a029c0531489092e12588a291d706b452540d181a2293a44eca2d14ad223e4f38a4a902304dc502478b9392290a36bc8ad0dad016e4a8805a8207040c0d6417982f21e2a12fc1ff04bd069e4a181a682df2044526416d82da05ba3a3c897111d194623788ea886b10d43284657913a195a171c2e314ad15ae4978a548ab71c7452545598e3a292a266c56b14ad0bde52b82f70ab112c652b84cd163a12c205fc7471491020e05f808285eb292417a855a93f707bc51d4837889220da30ac3190c291eee4fd87ba875711b41d54629913a18a2335c66b1bf92a065408a5e8c1f293420f860e864b007400c81f085cf0b9c19240b3816202cc25b491d9caa2472562c04301c123d61cd84e685cb056c172464192da23d2310c6210c810b9627f82e4922b24545264a3988e6374c2ce4a219472295a3fbc195094917662ec830f14421fda2ecc81f149d0f8652b895f07c10d8e2c382c506c5014e21f80528517290c26482690bb20a5c14548438bf2210a561c45d0c8509861628260958302341df4abd949622d445981ac9577108420c88309573108420c866280b7112402d88c8956f0b2c24d466b9bfe049c3354ab5859a1802558c2c107792aa6527831715512abe0278274955706b452545d981d217641af4aa98a2620ca552ca45087e015c03445ab82d605ea29cc5ab0a711cee211808b153a0c6c1e080790e752a8e08c85d8954320e41e184bc953b108c04583bc857b0af416d4a9b95ca136254cc2c509290d660c08359125528a62bc83a107791bde21f8a28836b0a340ad86f7155606d254bc4ef03af2aac0eb4a95819619d42094a938846231a545ca8b14ad2a3e4df80411499221e527851900ae221c42e4a8d94ae22b4545c82316421ca2544cdf70b8a11ec2e6842f044a106c2018a879cf639b43df8805150b141c7064a83937e0e5a540c965091e20ba38fc71f149528c652180e5078609a2488c90d1222298a366c9eb0d9a235a4d4c269043e26a21fbc3f70baa05742398dd285932954518817e85770aec16d429382fe0b2414948a3914624ea188ca5312a2) (q (ReplayFast.packedGroup 6 0x1b5a59dc5910886193a443c733032229345278a4503de016452a851905fe28ac3328aaf087e221c16e817f094201a234fc2cd0ae601d2232c41f0602275a231c69f167611942314b3d8862022c4fd4b3b85ca293259cc97d0e152cde4ac85e094b33624424469f948a293447e8a550d3e11bc137469f94aa29245228a4d11fa1a7c2c28a588d3f294c314813f0ff914d62d88535149a1174185869e966b0b342b98b2700ea0f22599c7250c52099c1b24b3180ee0e4a597c3e313d51cfe281873f0bf12cb64ff86530b6e22cc4754849941a21222e3cdd30b8d2cae3e884bc965311944414b27859a15cc1e241f98f9207e24fdc2cd0ae60ef2307c9fb0dbd118e526841f059a0ea423187370c1d201e4038552964b22b425e4b1b899e27ba56bce0b150a049c56b470b93761c2c4534b158b22163453048a388aa29523b7c0970edd205e40b882a88031004709440b962e32dc52e423394ae102c308823311452c3652b895f05c52c1e146815b09e6276e0c787d293b327644ed89ff0ada126a56dc5f90a0512e64bb8a4f14aa2b6c25c8a53116629243cf8a4a8973294c45987f5149a201c2a9846713b215b425c4adb861629542d88a4b0a061c7452344bd92621c420a0c14109b10586527816114a512e627988fa814f295425c8adb0979028e05380a2850f146402b843f050d1c7e0108023149e0c0421f89bc85b705ec13182da8aa71f8c2f6453583361c7c52340bf8aa202fc29a855290c733dc4b444f9831e13e423047e789f213aa3aeca5705622a2a37ac8630eba293423c8a4e87271bd41c987e69597295c4598728957f27d42f585bc8d9f291c1f781e703de1b3c0ee43cb90622aec1e583c091db10a447488a71bb62262454cc7d115122667338a88909326ec45385eb91da367a0d8c1b115920da2277c55109de15222b1ca4308460d4a115ca4f002e00543528b06808b17ac02242278ac6259444c884908a50386113822b01c101ce301807302fd2ad61a5829283a7074c523468f8a2e1a3a1e4c3c90c0505864a8816095471c7438a8609148d2a5e46b81f112a92a062bb893b0cd11806211860094bf07ac4b241778c9a29220bac17502ee1362514c4a3148919a666589548c3719a430d49df883a17c24d4c499157e12523b9c8d510ce1dca4bdccd514291b6636c817c80c7018c4bd40fd81fa259444c8849138d22a65918c87113222a463589c6891f20844ac8c6b091e277a3fbcb2317f5168e2d187f6864f15fc44a85a5162e2c92100c427012e08041938a288dc726a452a46d58daa1b8a234c78308d108ee591823a914f36ec45348e19b7623822decdbb0b7920a66dc88e08b6b20a42da4a0d90523692401c8030b6908f6676823c927733b449d4215842a330a495c2151989002e10a800a839b07346614895839a33122bfc1cd001507160e2857e904307146604563912a158a2cdc8950b3503f607e85628fbf1f7c0be445f831e117a1b8c371149d18d600a8634828b051452146a990422b2a084c1090d51065e40a8ab4829b065c0a648f7862e2c3230fc61f148d0b5616a8a46888f0c0422348c191562302106c20d149904360868a448f6324ac52547439546290a1a0ca0b0f61034606883408c83190452b4149831605220c9c64703250cbe1978a4c858700441614153801e054a081c105020505b60b68a488caf1d0c32b48098e2a182440441fb99ee22542cd81cd148a2fec58886f115022c540fd8969163623dc0e285dd18d520262ad8a468e23202438848f798fe291c5228bfb0de223da35bccf718fe08545248ccb152e28340fd8a5f0d6d2b6663f8215039e2c5467b81fb12d22b6458d4653916a194a3fbc5a50fed2c964b481fa8fef1fdc0fd46b78d6e25a2591c0fd0b352c76131892c9637331466087c6963325dc0d64b179492332c23b8994962b002c66285a4838313fc0e04b1385621ca235bccc519b21ada588ca4517f61bc411d4b0f84d203aa584c215196e002c66185a4952f332c524800b0b4e169423b8cb7198527ce1d0892c899f226c529414982d605221d7c4cf075d1c063808a4c8b2736546cf8a4f0b2607cc6bf491d9caa170423d867f123910de521843701c9103e18b840e84bf004c12f453786be295229aca4703de05c454b4407860214da0b0c53502c1053e04b857903fa053a1d7c9f3080d05760ae83ae95df172c5634a51802a00344af8a50956b0c3c4058a93149d13962728a4c94cf09a45844a0182a2062c4418a3f037526e62d4842108211dfe0b881dc8e5f05440dd43af9caa39643698403058e1cbc112406f80de0ebc08844f5934609a223aca4d09b211fc169877e83070314249415f85a61fb40c1414d829a057c23a84f4920f374c2cf89b88c6b290c0638a668a6b2bbc29f41938c6a1e0c4838192828b29342f281450a6921ee43d8a4293bf07ac52341f393be07cc4b149d584ce27524eeca471062063c0ee4565905a295a28ac5790b62119c2b24447884e277211fc4470a2a08fa496c4311569209652b88b515151eb652180890e910b0e00a82c28b0b07fc4af82c3858624b21e7c71514950ce606687ad06710cd60468334867b0cf45294179949205e450082ae87930f3c1e488308a73161414784210a7113ae18585b109d50b5602b82d48f231e4452441d794ae226c4124173949a) (ReplayFast.packedGroup 6 0x101e5248406885b25b43fd440788ae294c46f8aad12da1e4c45a88b303590f260c787e6878b299444643038c92138c103830304090d0e28784f109d50c4602c81710e62076a17bc62302f90b96498842c84bb321c52f42518d160bd211ac1eb12b10696169876e816f0c5c2d88ac280f31e8452980790622292203cc0790b621ccc11a80b700f201640f78a551016294c0d289bf03220c240f181e70cd61e8c392813f1656384c5248b2d1d5e33dc63f8bfb1646321c52f892b03d61c5463589c712b21f1c4b48ad90a6a374c2d685a915a63a0c2288de70bc216d417d85bf038635fc6c488491bea382c18a8e071be2376c4b18d9f1b2a21844278673130a27220d2ca490e6608d405b807903d629545298cf71d0611446f38c7f17f62c8c6438a5f125601643d1813f03221c543928b2b18d62b6470989c712b21f1c4b482510c521ff473385731d5e07bc18481e303ce19ac16884571caa379c52d81b71b2a16ec0d2425183de0c240f181e70cd6079456c8e5519ee16b42d48ad31ba62bcc2b986030bc216d417d85bf08f6094422b8a450b52153c32988eb0562052400087f5059e1284473849a84a33abc0db8d9512fa26ec6fa8e0b100a1efc3818e5905f2381c6f88ddb12c6367c6c48d7f0387107c59a41b7948a0e7c5528a2b094106962f0897d13ea16fc23d85cd0dba39ec73687bf100a382c1728df4807f15cc27f82cd083e2c9c34f830110ce09743b9803f068501e652980790622292203cc1a5027e02dc11a8a530e66016452a8a4900f218a439289b3035a099c3fa810880f307bc3d1872516560e842878a4516760644184846709e61cfc2b9821b030a03340d684b905ee159c030805f1576045416b83bd00f228fa0d2c1b7034a115c52a41b794a60c4452441a599ee1ccc63f8bfb1646321c52f892b03d61c5463589c712b21f1c4b48a53046a02dc3d1813f0e4a2cac56c8e83032211446f381ef00b206941e48a55061206dc5998a48836f3abc23983a11c26237c2b382e90fc216442da8abb148a10541288d95165d069611a805903de1ccc6f38e830e2a2b6452980b70f4604fc3928b2b1c2633dc63f8bfb1646321c52f892b03d631ac4e389590f8e25a4203819114aa0c240f181e70cd610f44df87af1ba6292452287c90f823abc1d0880b11be15cc2b382e90fc216442da8abb05f610542df81c30742016439981ef032231fc11a80b703d61c5456c8cf717f62c8c6438a5f125631ac4e389590f8e25a42038a550612379c7418a530f4604fc3928b2b1c26078c0f3866b087a15cc17485910ace2aec1e28a49148a105437588df137e1f243e0880b1286069411a83a100b21ccc0f78191061215cc2c883c5137e02dc405884b0e6a2bac2558904834b16844c5897f130a260c0d28b0d004a06da0e1c34108d226fc40581ef1096218439a8aeb1b2a11041de897d00be1cdc0e1446992d616844c5862713061db4234821713f50f2652987a3046a02dc48581ad0ca62922128c31304a10f1627e848d00ea0f241e2443d9d5e374c1d08af30ace0ba430187e10b2216d455d82fb0d3e24746bf8a58880f0e8439280b7046a202c0c8813f0f46294c39981ef00b20ac452a830903ca07a452487c10f92194c4758a1b165a29140e487f515e618ec42889ef0ada180c21e89d900ea0664263842115722c5452085170c9d086e18b821a84a329140f7851903a6110444388f8834b00443d782c5123627240a1886f10e60f641578251034a027431b8911077d070e4308d95109626fc4058de71afe27246c487ed1b3e374c4538df503850bde52b83a105ee12bc2c6856f1576101a597c97d13ea2474172c2e51051221e522843f0d4a033444342e592c6367c6c482e51afd2c966e989ba9237005c00a873712352bae16982cd139124d64b188e0910f018408543ef8cea2c9205bc3ef14ae02dc2d48191149e1ccc0f78059148a10fc52a851904560c2457581e503d21284552860305ba0da41bf80d5162a115c1a340b7949e02dc18c8313159206441f78a570e6607bc02c8a4514aa146459d830915d607940f486a5094209bc552810b0c06018416e839106d20dfc12d40b78322293c39981ef148a02dc52a822b110d0df652789630e0e0df459740b7949e291421f81910e6607bc02c8aa514aa146418480b70c05221e57584a09107172418443ef949e294c39981ef00b2292452287a3027e1c940c883110ca610fc59682b102fa208c0008a550a321114575816507de12840348a5a86230c4452b4463874a0e8c13188230c5a220a203ca41082108d65268a53046a2a6c27f82cd09222952188c7a3027e1c9432981c916250b2650c82c8846b1ccc1888235080e294c524853514aa07bc02c84628b93180c2508aa48a6b18a440e81ac88c7293420f85ad0b522b4c59a81910611101e52a8a4d08ae0b9219fc43f080d08d65228a4d0e6607bc02c8a4f060210fc52a822b0a32074c0b5816509422a944de402b949a107c166869f164e00ac11a833e815702ac199431194aa29341888a4513620c341838b0d08c6292452989ff0b6e22d445981ac8387379c52989cd109616e46d68e0b03850c462318535149a294c33a8a490f821f24338888704a6207c4a883a1027e1c940d6836f0fa21aa43fa863d083e248418882d3126a24442e446d793fe))) (q (ReplayFast.packedGroup 6 0x16c14c8a550b221164527880b137e374c0f58e831afe36241e68ddb150a37c4402825904aa0be44838e070e0237f46ff8127000e0f4430184fb098a139c43b8a4517f627243788be502710c0e0618a4483af062c0b581dc834b09bc44e4193949a35fc303415f87420c1c59e8afc827f0e84213809713f501e65708a4e80b7294c02d85b10531016e39a8a531492016c0788079148903c652b8a1b03ad01e60618a4f07420dac02d8a5514a62924527815f079229344df80791142011c3b04079949a030c493874712ba19d42b1405b9492294c02d8a45062e108c2078a2d1519016e52284231492294c0618193074a0c3c1858a4d00b603c403c813f06060e844df81a50ae1016e529829914a6292421180c303260e9402d830b149a0c3c52a83a1114226fc3b081a58d1a1a440d284e2874b105442083a51515016e527831f0642292452a842314a60a641d0805b0ee614fc3298b0c8ee7064c529829911421d8452a419394aa140c1908a4914a60c7c52a87410dae2c32023c0470fe61a640c9476188460e84061846f108618d40798080870704d41c1425194921d0412847318e620ab2330c7270cc108fe6e98d970e0e376c6fb8a850b8a0c54483890307861d846f38df0840b1644152823e80172f942cd8c8712ca225458b845312b21ccc6e98ccb19aa292423b8bfb07f2160c1888d950016169c12685bb05f608143b9814397ca27ac0a146618fa219840be46c983b609d40b881ef0d911dce6ed89071bee2a142e283148ed319342694761920e381c48183c50c251cfe25e87250fa11cd652980b7053114fe52789ad136a14fa34fca53149226cc5658729116a06b229fc53f0fea06b224ec74f0ca6072221cc7c90011054618089968057295c015805f860e13fc166841f14ae0e842b9845711be27ec34f805f0e6e1d940a8843909391cce5248ccb08ee25ea396c7270e4a294c52481170e96194c0e485c915e62c4a015c3a109fe15cc16684570ef200aa381c629103a06b2373c62903590a1e522841f07421ebc529830105fe10fc28c8287152a128c0b58a490dee19c42e4c5590a32291402b87af0dbe128c0f78191035a05ac18480010b9107e652687af130626144c389c903f21db20dbca4500ae146457981b714e51a264ac87c712d217842e3ca4f08a2365445289f51cce0b4472a8eaf1b120f342f585c708e6379c48e46878d121a1c197434192860d0232fccf70bc1193e03b812d14b5125616984948c9327ac474461b9afe29345278d9508a2270a235c95f08d605ea303cd890799011e417804680e70e1403945eb905217ac47045f38042007c00c8a4301862a1a1becc110dce303a0d7cccb14921c1c4b1837d13d604cc0d7437b86f626aa2b4c28714e10a4e2ba85690525177627f88cd11fd164e48d8b0c81c3290c0618041084e295c3c587ad01c218342ae43119b2a293c4be831080931a94024420597ca089c22989590bc2290c5248ccb148a2fec378820513d60fe42c945318a6223fa2d5c25f02f507ce6c58d9f03e515b62ba892e8ad315d443c455f89fe23f4166830703762a744b0453194e2146c3ee452f8cbe02fa21cc5fd06bd10d6671879119c1101e011802107250f1609181250de904de09a81370de90f0e00c801b072504e65248ccb08ee04e2188c9bb13da2962078c0f10532294a181ca570e9620942f9429994ae1d2c54d42059b12206c6bf420192b233dc2f041f79afe245421488e083d320c4440860301220f4c1e041af80ee19e209cc3f919ee235a078ca4301e204e452789a7134905de6f88df5150a171418a8e0713f219aa0a0c89516062be209cc4070e2a1f842cd872d039e22540f58c6b18fe114c4ac87c70afe169457c824d0b6a1c9409f80f1148629145fd80c314a6379c09c8451035e101c09f872d0e2a04e440589bf14a6290c5228725103a099c3f681ad0846050452180410f1505060a08303040e181c0fb820509b2211c42288c30a6205da0d7cdd3134e0bec6ca897d137606bc52180c3040106be6bf8d891b3e258c6ed8a491bea2a142e28477022e3abc6658e131486030c4d388410de231fc0f58be507f206bc483870119ee235a0d7c3150c623a0a09cca43148a293402084270f15045e4ff82b10b6d03c652480f1080e290c5228a4f14aa1d5c52986d70456185458640f7948a290c0ea83c513cd03c62b68a4d102a26fc09f872d0e2a1c94078868110aa0dbc3f18141040e181c0fb820509c6136448b88450c3503c60c887250e5a04fc522856d149a04e452a84070eae290c02c8a530dae1f4421183a101861c44330817d030a1f3c326809d0636047c0788a430636047c08e8a550eae0a5c14c81ef061207a45378b150f4e20e41e1852f068d03c621c80350c1a06bc18481ef054a03dc07885330ec209ac17a855f062215bc2b48509022d06be521831b023e047452a81e903c606bc5378a31086a2c5441c83468adb206c52241398ada293440a89bf101a04e43f689270e2a1cb4181406180c216aa2b6c4071486291402084270f1514d62ee8c7e89e30384137839089d72564410852318d6177463f44478742111a257c3a1148610c423780970f6e290c06387488793143c23383c8880f101c52a44ab853602fa17bc7d105ed11a61b38602887b1da43e7414390361c020a0c1430281) (q (ReplayFast.packedGroup 6 0x26fc52a85190532291406180570cca04ec1f282230076010c53a865901ee0e3453882dd06d20d941ec81850cae193422b86a50f4609ac3ca422381860d4a09dc809148a030c01e8ac9061e017c5298a4d137e0a6409d8043101a228209dc13b07ce269a09dca5300be2924522803d0c2a0a64061842d027629520fcc0c306a503de52281190df9038652a821f0a321b8c0b281aa80b7294c02f829911b618ac44b830114aa146430a8713030e209c02d889706c9016e41982e10d3606b201eca5300b6017c2398a4f007a29342288d9517ca166c2bf8ccb149211dc2d381eb1622259444a89951afe16cc2dd871d18fe28f44ac8733114a27d45228cf70bc236241e685eb0b8203dc70986f117f610b47578e830e2a31ac4f587011bba37dc268403d948a23f402084270186017c5298a49085a295414c81f90b522b4c2d6846f051a1d2411b87ad01c221ec0bd803d090a08a4111860d0e6e163410f82bb10621b2c0bf41f9948a23f402084270186017c5298a49085a295414c813b88de1e2c27840f78c5607e2052c1eb12b233dc2f0405f94aa017c11f80a5149203564d28a530ce21d0433a85190532291421f80570c1e0a1c081836f149a24c440a86710e8219d439287d102fa1f7c09d832f0f121794478852e814b156c529829900be08fc052847101ee035452a8a450456015c28c86150e460c0e332832281ab291402b843f0186295428c83a105ba0d9c50e8369080a03541bf838101a608141a387990b1a15bc2f840f780be02944b8896f0f6a08fc52280c314a60a642388a490e82015c21f8a550a320e84211871d06062934391866501ee0b7439381ad0fa2061432684a70e22027455088390f4e05ac1a3852516090c0e2f987230605029652a8a45014a08ac02f805b14a60a6411f861500ae10fc28c830b149a205454181910cca0c54191c5f30846180c13481d70c6a05ea18ac3a1084628743b7430b94a60a6411f8a450be6015c21f80c314aa0c0422389bd054616a42d6816506f20ddc2f8858d09ae115c0d540a594a6016c14c823f0c2a291452487410be6015c21f80c314aa146402f83a10846254438e87230cca0c0c526867303f2216c0c28681115e1934253860d01ee027416e8839014a0d1a181c51906020dec2b442e78cea294c393873e847f292402f823f14a619c452782990742108c392872706de1aa4169876e847f017c5278a4914a61d0436b8a5505321f94173868103f2293422c823e85cf017c5278a490e821f945228a530dae295414c80c3103e25441d084230ae60b9c22c83a1084627ec04e87cf03f208fa173ca4d03f222bc3e78191124202743d3831b091613d211fc1770b5a00aa0fcc7250cc1017e02f80c3148904fe6c484af1afd045e1ae83550825017e524874114a60a6408b8a550a32017c4b8896f0742291409f87af0eb6128c0d6816b030a2bd209fca5300b60a6408b8cf7148a1bc40f58bfb17ca29243fb8b1112ca13ac2f08895162e1ccc19f8d7f1ba611dc665857f0b4e0ad440182fb14b2017c4b68eaf1c263a0c09c823f11ae1c5463583f90e3a31fa09cc5730be60e845498a550a320d541a489ab06be029c0b2816b0e762bd208bca490272045c5264139949e202c09c874100be25c44b78b1f027e1d6c36f81ad149a0d0431381f9149104fe52286f100b633dc0f58a4f0e3a31fc228805f12da3abc7098e8300161c54635413994a627cc14c411794a604fc14c405f948a017c52a85190c2a384c529805b05320e842118dd303d6030c21f805715260cfc524830f06261c5447b8a4d1afe31ac1018c7f15b2168467b87f7112a02c46658725162e25640c8872712d217843328117100629646c48eaf05f604e402d8a530532292467b8a4d137e0c3c1d0842303d63a0c1a4884d135619ac2e086f117f6374c6f38df51c160c547038df11bb624544f58be515d61dba09cc46f051a1dbc04b8a2f143a299c538405f94a60a6402f85a90b5a1c5409c8177949a0e8457284ff167a070c18387370eca1cba09cca5300b60a6402f8cf7149e1c54635876b1492080c44a8b1712d20c9c6ca8e131ba607ac4df845110160e5c2dd872503221c9c63f82fb022e02c475789590bc20c4409c8a4514a6016c14c8cf7149e11442d685a91d061bc40208c7f18d6384c1d0842303d627ec0e1863901ba002a09ccd7f1b120f346ed828d012e0e842118e830916268c6f3817680bf017c38a8a53149204e417385b7116a22cc0d642e7949a00ac52a4255860e0e842b98b3d03861d942af420398d603f45fd4139949a29544ff802a824b0f144b1405f82721c5402d8a4f0ce6274428d830300bd02c64e38bfa80bf294c02d8299074229241d28c6b0ed6073c44a8b171c2619dc5228de718d61dac2bf81cf112a16942118dd314aa3a0c757805f0fc22be46bf824d0b6a0c446c482fb1bea0f342e28ddb150a37c4402825904aa0be47038dfd1bfe049c1e8830b024a000c563835f14e2062404d80a7031a02c410182e706450e962db872506d71c9c158430b8c2600ec08d828d0f7904e638a8a4f00b619cc28d89cd139e274463f87e11ba6073c635876b112a2c5c57c83110afe169412685b505f6294c14c83a114aa1f844ff8eaf141631ac709842308ae084c4c685671bce37d42e2813900be1054522413994a6) (ReplayFast.packedGroup 6 0x36c09440918806396416386d10d71022618685928103140c18f846f0349001e5248741000e29540448ad30122020430a8a550a32291402b843f0b5a16a422b80c314a61fec2a7853d00fa052450c86e30222043c14e8277035612dc2f482df14d60c6a048cde701a9020630a8519148a015c22b8a49018615cc1cf846f0122257c4a08787052a020435384aa81ab399c01e8a5505a239547098a4f08a203546bf8ccb17f62c8c2bf8a4908ee169c0448cf7056a1c541018895162e25a44018d95114a27d4529800708e6291463581eb014a17846c483cd0bd6170423d85cd0b623a0c6fa8e0b100a1efc7368e7b0dba3abc07940a5814a2562079c097007a2bcc211857502b60a3422b80c314a61fec2a7807d0fae22344f38ad501ca03fc13c84fb023e0cca044ca450e2a0224079843b114103ce5228a550a1e2cec01e84f3031e11640ad857501ed022652a8a45018602241d680f3087e11bc2ca40f785122b3a044ca5514921d045228a5301e610fc22683130c2a146402b84571492030c146815b0aea11bc4af86eb16020224040823905361e1c05f40f399962fec591857f149211dc2d380d51afe1c5463580fd112a2c5c2d98a4f08a236542dd803d08b207ac52a8a450186001c146846f01ee108c4508097088615d40ad84570c4a1af40728a9901e503de67b8e83164603f444a8a551c26294c2ac81030c5231fc3fe89c70d1103ce07985aa80fb01f452940dd94aa146416440d58e2a1822052c9c70ab231fa003c00713e6293202fca4d059a15cc57284ff00bd0246146815b12be1f5a041c5190c2a015c181405b86ae0622003ca490e8200f41d08007148a10fc03688db032e15cc72a8a5508ae1464579805b0ab2180c0eb8941030a2a742e482d30d1a1a4427284e306a20d2c04188fe80b707ac52a82d108ae291446d8d7f0186269c67b8a4908ee2fec591857f1996169c15a85ad07421484741843f13721bc42118dd31c262f942f9813914de2c446cb8a25112a13ac58b87330bc2200c52c8d8905f6367c02d8a551b5636b41c983871432055c0b280fa80b7258c6ed88991d5e153c29e814901c2016a041c38d135501b652280c302320244088806d0e31016e31a8940800f2fec5918a4500b6001c67b85b11d06295401e8af303d6115c7338a4f08a2202c6ca85730742108c6e98e5514a629242ac810318fe1adc64385bb12ca0bec44a8b1712d2064438a872518d602c44ac80d50a9e286c24e82b10292020c3018531009627e418480dd03de0ef444782d30bcd020e52280c30846046403a8083014a0b1414d817b022200d41f8805081ab0b446e98e131d5e197c1888a891bb60f346c489f31afd0296048833107ae1c6202dca4919962f942cd800719ee16c474181eb007a29541688e67149e11446ca8dd31c2639545228bfb162207ec37889650b76225427582fb162e1ccc2f08311014a291400380c30b5a00f422c8a5508ae15cc211805a814b31ac09f83cd1bb637dc54285c5100a091c3df85cd1cda39ec20182c7044a25341f686d11cb20be448381430e3a31fa02dc35302b61af40d98498800f108c1d08a55007a001c28189a5082213a42798af308b229144f2844303d22b7c0ad81ba800f29246658423074203544d28411108211dc01e8a5502063a0c579845903d60b447338a4f101636542b98dd31c2639545298a4517f627942218b231bce07a42bf85a703221c5438e855f18d631fc0e78d7f138e22544ac80a5132a1ccc6c483110b66200c4be805b157e0f346fa87bb093a10e46ed85c50c762a146f8847b100a17343df8e6d1cf6100c1638225129a0fb43688e5905f2381c6fe8dff0b7224341ea87c1000e0944284877e81ab292401e8a5508ae2bcc2b9871501aa140c5028a4509e6108c2f98269140218d42fc40d59d061c5401e8a450186035202dca550ae60e84709821307221f8402d8d7f0b8d035621183a1082221042cd8c6b044e225458b8ccb0afe169422c8a5505a2115c7338a4f08a236542b98dd31c26395452288c513ca110c11a8863014a0a2c6f3825519aa093430d897d093635fc26e8df513ea36242e283cd08f6376c2e68a851be220143df8e6d1cf6100c1638225129a0fb43688e5905f2381c6fe8dff076a0f5418d811b159a13ec56a407d8206127202fcb290e6d016e22b8573074213fc166805b11aa2ca425482b915f5016e2b982cd065201f40af40478476259201ec03d00be2954529829914921d040238ad30e0629145278287149a1fb408181970e4a293449e8a0f0c9620bc133826d144d011e52489a514a60a6402380f7149a016c5298299134a011c06a80f7861e205442040479492011c526805b1492011c06a405b80b6291206ac05f14a600f45278253149a010421389a514aa0a6452288fd08de0a341378271071e1cdc04080891389011e01e89a500be2954529829901aa0a641d089bf134a10b412980470cee0c341838b0c81ab293c06a89a6807b29142118a53053204ec569803d01ee017c4048a4d0fda26fc4638927102a25740fc413b807a03dc52a8a53053204ec061803d087e017c4048a4d01ee127c529805714921fb44df8a550a32225c3158a2305c21c943938a32827710fc30a844d08de09ba07bca4910121c74529805f0e4a1c9c1338191007a2b241878741149a))))) (q (q (q (ReplayFast.packedGroup 6 0x2914527806314aa0164004407d800e291452988ad007a030c211805909e6294c56a8823149101b608d80c308460c6c04e8a49115a286c510897712f21ed43e788ea80b3001c529874b148a00f41f78a4d15ca0fcc1fd800b00da0d7a004c00714a6030c211874b14aa00f403e8aa7001200f400384230186161c52a8a530e96293c03e851b0be62b5451d87dd0046078c5048a490d02294c02c843d0dd100260048a4c80fb22b42f98083115a062c0c68a5500fa17cc1af8ad50936067c0d182608107295403e8a3b00461c74538407d90462922031c00714a6293c4a880130846020c522881f0186046c0718715135601f402581e7007600f42b9874b14aa018c28d8517154e14140ab87f501d2039c045816103be1a040d64063800e004c2118083148a030c08d80e30096079c3a5819d000e294c00988ad148a293c06184230e2a020c08d80e9052e26ac01e85730e9629541d0810902ee036c03182d30d061a040e487250d5106760c8866682c31d940cf819d14f1020e0038a53002629145278715007a2954041851702ae2954529803d000e1c545228013010622b4527881f018615cc211874b15aa17741a88a4d0a3a2824340806282af0fbc22c8176810722b4527895101862954579842303c2293c40f8a5515e615cc0ca801f02ca06240ab84cb06ae2a6425f82e10d4e15142698161053627440e5808283c3279c22c810907de05da041c76514ed004e0098741149101e630181e102fd017e58a81f48027001c522801300ae295428c803d14ae2bcc1cf83a108b2030c21f8109149201b4015811b021e07bc391871d0d8e020a015ca4500ae295428c8af30ae6037447f817f0d4e163427d81890eea1e1c25581108027004c3a08a488027295c52a8715007a00ac527800714a60b9c00988af115606b2009ca5700c6001c48c8a450be600f452b80c30846293c009851b040e1ac401d870e8027001c48c8715007a295452b8af30186108c53783a1103e294c4a88573021201e435889ab0076004c43b821101b60b4c162850d0eca0d442b0402b949a017c01542078d062924527881f14aa2bcc2b98a4514a605fc56a85dd06be06540c4835109361e1c39288550e3a1e8c16982ad05ea051c1fe820681b7126c3cc80db051508464d580c308460e54145800a80f317cc061842314aa2bcc2b9817f15aa17741af819502ca0d4424d80a7097e0b4c17086a70d2e1432031ca49148a1c542f9803d14aa2bcc061842314de293c003881f14a625442b9855b00b20a44446817f15aa17741af81950312055c1a8849b0f0e2a6416980630a361c9439387230f3a18e417a804304221364382887504e60ffc31182f7040e01e2031ca550be6030c446817f02ca0e842118a77014e12fc3b281a305c21a9c0458063067101e63fa807880b3156c527881f14a6254429987250e4e1c8c0f7830900b2012c0bf8a71032a146c28082ad05ee09ca12ac47108ae1ca2111cde7044509360fd824c846f08dc3698403036e095411242c983d62bfa15dc1b704490ae64f58a591b1224546ed8287845237c423d8235050d011e0f58046850f1734402893284d719d4595424183d239ec135824084f31f540db4271847224ca135c403036d095616385d104720b4473242519b2a293c2dd89ed1005088e1148df108f6088c2e6880503f62364126c2251cf60932127c47b100a173446c81fb1cf60904126c40303f108fe12785ce8477093c73742398f7e173a11bc7bf1cdd08d66fb8e0c845337d42e142239bea3832109c57f0b4d080e2bf85a483f73ab421741f99d5a106a0f4ceaf085d075e7578598836f3abc20d41a5813a129a0ccca9113bd057e091838282a31c94525414d8f0a295a0a1cb1314ad04fe0eb8a4682771d1436b41098b5a2cea009c0130c69041e083810882731c9452540fb83fa053207bc71d149503ce27b853881ab230452940a596720c4204fc227104101f61ce83da801713fc47e82cd11ba11c431684b107462a72004ca550be60d7c16684ff11fa125c131800911fa29542f9835f09fe0b3424b82630846030c2ee834f0b0215ec4f3800b011618d4550811d023e1a3a005c73705b50026238862d09622a72003c03d000e29341668a5509fe1242003ca45001610fc6f38a5517f62c8c0618a53000e29243708dd314ae00f467b81eb0c2a027c44a8b1712d21c5463580a50bc201f46bf8a591bea1a7c01e8e551c2633dc5fd8b23000e29240f5809f112a2c5c4b48a450de202942f08a530dc2374c0618a55087e185403e8d7f14b20c9c2da82fb0b8a11ec6c48a0d05a2332c7568e8311da1bfc3df88051c1637f46ff891315ae367c6cb80d514ae291421f85191016294c1f787bb0e96064439287270e3a1cb4158875b01961d3c3d18a4912162b2c2a987f5059e18ec0048a1b156e06dc2c583a108ae0a9414e89d91372198c55c819900ea1a2c367853681ab2f944f5871d18fd01f616684ff08c60542005ca450de2001c38a8c6b0016156c63f400b9c26295c5248a5314361d2c0058abd0db5002e67b81eb14ae29245298a4f08a229143708ead1d06002c03e81030e4a2c4a04fc965040614d464340919cf60242003c007149a1c54304405f8b5a2b4c22b8a4d09fe010422c8427148a030c2b982cd0bfe017c46a833707e2022c4f183c7013e) (q (ReplayFast.packedGroup 6 0x161c21f822b094229243aa80f70226096a13cc301083e10fc1d082788227044c552425b8e4629c20f8c23f016e293a0d1c3750461049604a83ca823f047c09281a2833735fc5268d97149e32dc2ea8dfd1bfe049c1e8891303e219e40cd83f6847b0a3c27e842110fd081e6cb893b0d8a03420cec59b196e073452e8995033a011a0eaccb717f603f465f8ccb19aa29245f1859b039a29745228a43142a08f410381c4800b32dc5fd80fd197e33545228be303aa222c49d80050c8a04b40e240838e3a1c5463f8c6b1caa166c65b828b056a07345fd80fd14ba25a449182fb149e32fc6658cd51b2e229412d85c108f62924522845302c2086454087071bba020a108ccb70aee08420eac0fd197e2f8c5218cd5111624ec21a81d4852f0ea40bd411383de18bc033c771022601ac033822c85170734101403f9cce332c1688a571caa374c01f8af305f635fc0f88d8914b22554114828708f6376c01588e9100a235c0cd868481bf37c406f412197f6291465b8d7f1b12367c0fb85eb113e09144b18c11181e065409086f484f3161c4978a35059a01d41b8421997f6086452242459afe36246cf82448357107c0d542719cce39546ee8df1046a201446c8e7b0b2e1b4472c8763147229fa132c2d3013a234c1df42618832105a08fc5eb023d093e21f84a105f9047e114824f023e1a8c3424245848a245210cc161043109164b18b31075d086665b8be31486240c1228137032a172c10c41338cf204cc1f14091847223640484245996e240c20383c307261914122425b93761c2c20383c30c8a222a0efc5c10ec611ec0ef424580ee0912126cccb02c1091e2c38618848327d455f84790e11058665b8be308a625540b08a42847f292c11bc71d148d0846334823c820f1fd408341df9cb2077a103c37d12e50586366812b02c1022652b8089136107d65f18a43148a2fec1fb81e1825a0df430941df847608fc12641d587c607120e5c985130106e61688a5483570e8c19a41a38452374c08f824f1bb61a144b183c30c250686540888b0a460676096864480e7293c52684511caa379c114859d08f629fc11c8e5904761b4c2cb8e790bae17542528613086a04b4039419b886a2bba0bbc5d10ad5058665b88d712e60eba0abc50701c1047e6f382291be208d4127411d8326256a017c02f0361016e02d8a54810325f4040405588b6146431686a500a9043659b819281cf0b8407340e9887e0d9c0ea4003894a000c6fe812707620d82073ca5314361da2071c1f90449038646c8e7b080617043b1847b1cb208fc73482ec810724242cf8805010500f652a82d11caa399c1438de908e61704484803c81b7036c52a40df9caa170412b82470055036e2e38a5281173a0c201406d83d201b2031cd950326399c52a8de7014a1a1440282591bb637c4031405f8b7e01f402f4083910a002203ec82900fa17aa040c9f5157e01f622887f880c71d8c4ba82d100c501ce6bf8de714a636540e283f711ae0c943808613119d01b6112897504f1018e2e682408027374c3b18a7f1bfa37fc093859d07a22a5c38040099caa08da003c009000e294c524862b0dc2004c52a88971032291405b80c10b62293c03186830ffa0202031c19b0e8e0d0c52640618bd619fc015405f8d0a00f623d88050055004e5228007002600f40618a49154a07bc3d885f2807b294c0048007149e094c0098a450be500ae72a8a551cce0b44138401394a6002400986e11491004e52a805f149e1464004800714a629243158741112e20645228459018608ac30a843f021201b414e87270ffa00ac00d801d007626ac08d83890026044412d8663162a157403081aa8057294c0048a45007a001c44b8a55103229243a0805f149e030c28c8109087e1164015405f800e29243a0800914a6225c52a8819148a030c22c80630a320424036829d00e6006c00e803b13560e24009834d00bd01ce5228a530012001c01e889714aa206452487410186018c28c8109087e1164015406d94aa291428c8109087e015c22c8a49021a043c14d811b023a047c07086a70b1a2c5405f883109f61e1c0d08a1080c7294c004847300c629342288bfb16461c5463580fd112a2c5c1018d7f0b662914378800704a62f9404f87331006365445289f519963354524847703d618ac3a3868300e631fc1fc85831b12367c1e688e10b821ff401e8a551cce3a0c67b806c80e7294c4a8881514921d042fb87c513a20994323878310d61cc417a406d85a207ac72a89eb0e02377448482470b9a07a411281b7080639ec46c82571bce37c2031c7150c11016627f8ab4802705fc027807280171464332400994aa001c529800908e2115c52b88ad0e522922004ca4501860024522800b14aa1464009843f148a046c0f3805714a60444524829b0e461c7450d86c8801700240098a55000e002c33a872c8017291406184230012004c3a5800714a622b45228a55007a018c06e86a70b12002c02c4063803e2b4202cc05714aa146451d871d0cc9002e56a8a9f033e068c3a180df06be022c54c87648013004c3a5800714a6291452a8a4f00c60024287818f09e601f401d81e700961dec333806c8013018c0038a53149e004c211874b148a295438a803d0012007401d806d07de06445268ae5059a13fc2fe800b07f6120c0dc40098026) (ReplayFast.packedGroup 6 0x7ac5fd8a4502c2332a039ca4b14aa2924039847108ae095456588b5035901ce6e98a431496293400683ef1c2608fc0f580591d062fec5228a5505a235fc72a859b196e0a2c0e680731cce379c0548c6b044e32fc52e85b319ee03dc4b48c7f1006114c17d8a811b1229646658a0d023e058421440a98e2a292a042c915049901ce6e98a431496293400683ef1c26016411f81eb1d062fec5228a5505a211446bf8e5517c6166c65b828b07422bcc6658cf701ee00f415a896918fe200c16482fb197e33540d08d8914b21c54635816111d2376c6f382291be211ec11a8805047202146ca87010b3a01cc53f812b06fa3964124823b02b9021611e846f0b0e056c102839f049e128435283190cba07fc046844b083202a4032c0691629016652a823f00b2295c17985b10c62140a02cca531496292450d875500b20e8441686da80b3290c11f8a55148a292c0ad8363001a29345248059019e03344d9872508d61c9c0a1405980b21c545254059831e13cc14484550b0e1aac079875507de286c26281a90a1e23245308109157a1b6a02ac4fb0926126406284df02fd011e1248998805f00bc291403f8876098201ecbfb148a2f8c2cd8cb7039a290c52e8995033a011c017c4351289003652a802f001a295c2ba8457125e293c11f8a4502b613fc161846f054e23f421f84a106da1614037400d948608fc52a802f001a293c1808a4b09fe056c28c8a4500ae28d447e822b087e217418e8a53015622dc02a817b149209543aa858700b2124c4d4806700de0214196832b095a0a4403284130e2e128a017ca53007a0f0c00c8be30b3632dc1458d7f19ee0ad400d8ae91b2e08fc5228bfb005e292c5278a57199600740ce8969114a27d409680b71d062924006847303d61c5438e8c6b18fe087401f8219024237744848de701bd00f6527802f14ae08fc5218a4b149a295405b8e831996292400681eb0b3632dc1458d7f19ee0ad46cb87150e3a31ac63f800503aa00fc10c8d89124622942f58ddd157e00f4709811281a30d7c099817e810729240be87510df60bd201fcd971afe00146c48d9f17f632dc5f180d1007e01dc0e2402f847e290c52a800d149a04dc5298a4f0a32291402b81e7010608ac0558191149e291421f822b00ae292c28c8049027e061438e81ad03b61abc13b82e1005e044209bc23f14aa290c0068a4d026e294a041c18b010504de0c88a4f0a32292c5228057045602ac44d843f00aa1c743938a490c5209540d681c90b0e1abc56582e110660c64352895f04de24dc1af8a710267287424d40559136015452540ab9136292c250805588de29243948629163100fe65b8be3044e32fc66a8d7f149a293c521820712c6071409b8132801b2954123823f149e0154027858714aa14640558a5708ae0e7c0ad846f001a06343b2895f029a02342ae85a90b5a21b4054819f05562b3c25481de801b29540558a57074233dc5f1859b196e07340a58c6b044e29744b48a4f047e02dc741846f02b601541e18d97051635fc15a85bb073e115c6f38a531996293402780190b0e290c5228bfb000a128409682430092003404681ff029a02a407f8e13007d077e1c281b081ff295c2d48a4f0a32042421f8457102a101441980ff0639052e38a8a4a815708fc02a8a5514961c8c5278519009e006400e8603073e020c055413f81ee09d2055ca4f009e146452284a10e3a1c9c024830903b6061452481ad0392294c13b825f1595020e0b580f703b501e6199806989f62b3a02aca55048e01e452b823f149e291402b8bfb0b0e374c52a851905a2365c72a8be30b3632dc1458a431afe292c115843f00aa07bc67b8a4919961c5438e82b50eaa31ac63f819102b607ac0ea80050cca086449180a5048a0bec6ed859f046a07c4741806902b6295c5248755054a161c1688e550942052c22d813f0e9a049c04a880f04ae0a0c03d81df157610041e040698466049c03382570522077c1788e1280ab293c522843f047e015c52a8519015601a402a808302fd08ce527843f00ae146402a8a7083e31c9439389b30286294a041c165010501562c38a4f0a32008c16e82cb147606c402a80d307462b02055ca450456293c02b8519094205ac041c0f703a501e6522823f149e295428c845704f2292c14781f11d06295411f8a4f148a374c28c8a43149a35fc0f58af319ee08ac0898e1300f207fc4a387650106049c5384079847e291452a8a43149e07c45258a4d051e115c21f83a1022611bc11584a1046601e414e8e131ba635fc67b81eb02b63a0c2c384cd00de23fc27d833313ee020a03cc46f148a08ac2508a4f087e2bcc22b80570b0e146455280ab11fe01e418e819f0eca221c04688ee822711bc5228a4f0456128421f85190212015c579815b08ae161c33a8815022616a420282a310ba02ac0f7829d01fe1d5c4a381910c5e019c538411388de2914250843f00ae14641718b0d0eae251c0c6811314e103fe2c384cd0aba0e2c254849b0d762baa055ca45087e2bcc22b80570b0e2a940878a3b11fe03bc0c484fb01fe02aa147ca43047e29545258a450b0e293c0ad8af3051e153c2a682ad012a0e641e083dd07d201ba156c5190e3a096a147ca4f0a322914579846f051e19d4065860b074207fc4ce80f704b50a3e5278519148a015c579846f02b6))) (q (ReplayFast.packedGroup 6 0xad42dd81cd149608dc004871d18fe0b2452e8969114a27d465f8e671d06379c5248ccb0e2a3354635802f024205840c980730e023774054872712e229342288d7f14860dbc13586291c26374c40280cd0b3a09644ba81770baa37f46ff81f5121e0f44124403d8e2a19cc31d872518d6273c2298a810242293452784511b2a166c65b828b1afe33dc15a85bb039a292c11b82c914ba25a445289f500e632fc2298a810326290c393826b1c2600245248ccb010a00f40b08dd30e02376c06680a9100a09644ba85d103d208940db840305a239ea01ec6290db100165228a4300de002401e896f149625c452a857908e225b42ae8a490e2a31ac2c686a71cce16c47418cf70b5a2b4c52689bf0e461c7439389af035a291c63f8751030a18a432681eb08de146402b84ef0d4a374c002826b009e0254062404f948e015c0058519087e1a9c526804f089e12d40f783730d5a0c2401b89c9157629ea027ca4700ae146402781db14e22aec15e86f6800b166c65b828b1afe0ad40e6822714ba25a44018ccb000a36245068abf14922fec522816103ee01cc35286a70a32015c277843f1bce2934521822b10ba0c7402c817b05c212d470980510a4e1114498804502c605d40b48358807b00f452a40cd8b3e29b201ec0cf148e00f2062c285046100f62378a43001201bc2d880cf14962b4c01e80ab148900f65f1859b196e0a2c6bf806f19ee0ad4665803d12d2200c0f58c7f059232fc66a802f1b12283455f8a45149216c47418a4b149a290c6cb80c5102a204c7098de71cce0334635812100e601646e98629035903162378a450456128402b843f0a3229240378a4b15a615e4526800914861c543928c6b0e461c9c00580c501b2384c49883eb0cea1f44490840506ce20dc3c48751035a1f3c0c2809d009208c453483c081b3332c0378cf7149231fc0f58d971afe2f8c2cd8cb705160ad401e896910060b2465f8cd5005e36245068abf024201cc52285b11d06374c6f38e6700b1033e38e8a4a815729344df880b0ce61c94081884d0e4609ac4e482d30fc60eac0d681850d4a05ec37b8051086602aa066c715149503163938723149a26fc3f6862904ce27244c482e1017f146402b8833001606c4352899d071902a6283823480e7379c114406f949a01cc5278a4900122954171896d149601bc4058673139e1c9431d8a43074215e452980858e4e1d5452681a712da26fc4038ab705621d6c0d689f10f5619343508305055e298c25380ed12961a4c132890d0a2101ce0378a4b14aa0b8c004896d074229344df8a4301ee291c2378073101619cc392885f109a272416987e307561d6c0d68a45030a1a9421f88f911622b9a039ca430012292c52a806f148a0b8c07b8a4708de293442983a10af21c945298727149a08ac250829f05ca015c52482e30eaa25b44df8a1b156e0ac44f880730d4a061404681d9035a08c414d87e30a8202fc0a387f1010901ce5248a1b149a08ac250829f05ca015c21f8755034e26fc3f588f910660a8c3d5892105c2254c30e878d10b2272423f864d034a1fa42f280bf010a08c2037ca4b1486293452a806f046e11bc1718a530012293c40380730bf2061442c407394962954281823680df119c52983a10a2a16342c880f305c60c5c07b8a4708de063c522807307de10540378abb015101ce5238317087e2aa411582ef096a275c06c807281570114106405997f6365c6bf8d891b3e29345f18a43199606bc10c8ddb0b3e167411a86f914fe09644ba805902ed02a614e82d4810b1e4435f407380e6291a027c04f148d01ce28980570c3e0a944ee402f97f6291465b8be314860684540802f1115013e0f3804f03b501be18b822106b6086a02fc2b30562188202cc5d503c2066a01cc425058613fc023805903861d9401c405989fe011c166899a801329540048246808f0b340d5400d8ebe22d426140099486294c525800d00b200241298e1300de293452484730b3632dc1458d7f148a08fc67b82b5199600f44b488031bce07ac7418bfb1caa1c7463f80470e2a292a023cc6b000a05846c488e9141a2afc02f400980e6384c5f1859b196e0a2c6bf8a4500de295c11f8a43149601645268a5319ee0ad452a8ccb007a25a44018dd305f62bcc5248de703d63a0c5fd8e550e3a31fc1648cbf19aa06846c48a59045211ec004871514950026635816111d2376c6f88235100a002472c876314fe37f46ff81e10b3a243c02340739486292c5268a53001a24c433a8711115622bc0d6406f80de294a014c0290c7101be5248a4d001a01bc4858a43149618a40d6406f9492374c5218a4b149a00341f78e13047e07ac02c8e8317f6291452a82d11afe39542cd8cb7051607340428a4b00e6374c5218a4d001a0fbc7098059047e07ac7418a5505a235fc72a859b196e0a2c0e6853d0b5216b42a78cf701ee1c5415a8c7f039e31ac2298cbf14ba084454088031b12296417d80a911d2376c6f382291be211ec11a8805047202ac1d0846f08ae161c1f78e1302b63a0c52282d11caa10fc1cf84a100de031428c85871bfa27dc094849b0766045c26040c59cce0382055c7010b3a29fc72c823b0da6100c16382250da2253a042ce6719ee03dc38a82b518fe073c6358cbf14ba114c4b48a811006362452c82fb044602146ed40a9847e) (q (ReplayFast.packedGroup 6 0x31fc22b8573148e07ac4f5812d0c9e036413f818881b301dc56e40c593fe0e92030ca430a1618a43fe405594961c7452a8061000a009c5258a53018a01542b987ef1b2a2934527845119ee35fc2cd8a4718fe0b2444a8203056a16ec6e982fb162e25a430d807314862fec52285b10e4e037c7098e8308ae15746f386a701b203b652487810e82293440587af137e1c94070898d1306281c50589c90c7626dc43889cf14c605e43d487c102ce1d6c343854281c3292439286f3149a26fc3a0880b0f5e20443ac862712d60dbc0be89cf0fc627244c8887102da1f044c9406194a611cc5238a43149603142d88a4d00aa07ac0ca8005004e293c39380df1c2636542288cf71afe2f8c2cd8c7f0592225410182b50b763a0c5248b17105e25a472a8a55148a2fec45289f50ae6193c2918de712b216fc2f0847b1b12064c030405594aa01540138d95149a293c22880c519ee35fc2cd8a4718fe0b2444a8203056a16ec6e982fb000a2c5c4b4861b00e6290c52585b10e4e15cc5fd8a4514a6037c7098e8315a60b446f380cf01b1037e09c826a81b3399c72a8be30b36291c63f82c9112a2c5c4b4861b149a293c2288d951afe080c15a85bb114a27d4521847b050e00ac6ed880503261a142f081e10a46123a067ca4d149e11446ca8cf71afe2f8c2cd82c9112a080c15a85bb162e25a445289f51ba6186c0398a4314922fec7418e670e4a07ac1358e13019e048c09a84a507c61a14291880512b2096401e85e10239033e526880b137e1c943a087af04e619ec57589c90866250c49c83bd0fc6263c4c2898d013a223c3b6863b15ed01565268027149e11446ca80c519ee35fc5f1859b148e31fc164889504060ad42dd8005162e25a445289f5148629245fd8a4b0b62202c74185a90b5a294c23980cf01a6384c72a81eb14aa115c2b9855d1bce16342df847b005620143428829032617844ac80550a4631ac0b983e281a700bc52140cf8cea1d1a062ca5508ae237a058c7ed141e1bbc37989d50301009e5218a4d004e00140588a4b0a16292452986290ff902c60628a4914862934013800514961ebc33a87410e3a294c3a3857514aa291421f8a4708ae14642ae80cf0a3210fc20280b10945033e1c884a307f602c2062c0c508ba16c418b8a4b0c861c7452340c594aa00142ac86b71afe33dc5f1859b148e31fc1648895081625a4401802714a63a0c06280cf18d6291c28c81eb0b3631fc1648895081625a4522805717f6384c6bf845312b217846c48a0d157e166c5238c7f0592225420589691afe362450681eb08e639546658a490e4619942b98de70b7e11ec01588050d0a07dc32789ea819f1c5452540c5800a292401380bf949a1fb45078a43127a18dc52587af14a6142c417814504da238c3928266813f39545f18a431cce09c4070890303c227aa013c0270ab202dc523405597f6291404f8077025a04bc0ad8054804f009c525404f8d0a37c440282590079009e52980270e3a291a013c0051486013c522805717f6374c6bf8be30b361c7438a81cf112a080c0f58c7f18d6114c4ac87c70b661ccc40182fb1492286c66580bf0ae6395439187270e4a1d2c7418cf70bc2362452c8027000a290c065865311d60004250814914a9009e01386750e9e384c52a8e67156e146416886650c9e27ac48a8ddb015220143b386cf0cd6055a013ca4500ae290c21f8a490dbe07bc552810f14aa1464579802704b502fe3938725056225b44ff879f149102c625a885c80bb14640848057087e1c7439183a1145214cc0b581ef01560c24557822b09422a94087810b14e20b741b38a1d03621a9407780d300ba22041df404f817e290c52680b1009e384c09c872704d5013e0278a551ba60014524847717c6166c66582131afe291467b82b50ab231fc1648895081625a440182fb00ae2fec0f585790a32379c67b8e6700dd02fe4a38a46816300145248a43149a013c522855900ae02c470986c7032207bc52a82e30612079407f40b183d6013c2cd855918fe0b246e98005149211dc5f1859b1996084c6bf8cf7056a2254205896910060bec521855918fe2fec6cb8e551d06293438a8c6b016225642f08d8914b2367c03981af08f6376c0548805005501be1688c7f1caa3a0c6e98d7f0e461c543328c6b0c9e092c15c404f800a29243a08579148629341d089bf128e291c522805700de202c52a82e308de146405585ad0b5211c44b789710aba1334447875b0e461c9c0d681ef1656061432682750d4a0494027406f948600145268a49128e291c4df8a45074201bc7098191102a19c439381ad06de1f8c3be8a5513920b8423780be80df33dc6f38a43000a29340f58be30b3629142ac8c7f05921c5463580b112b22fec6cb8dd31afe17846c48d9f035e376c73380599be2374c524847717c6166c66582131afe0ad444a840b12d2200c17d8a430ab231fc7418a4d016225642f08a59045202a44028259007a37f46ff812703c2244c33c89eb09b6240c2e680cd00d900f63b189750ba207a411281b7080606e473d402f903a18a40d6400594a615e4526800900de2f8c2cd8cb7039a35fc56985b1149633dc7418005149e365411b880b0e3a07ac63f8a551cce0b2465f8a5d12d222945228bfb007a2fec5228a4d149e11446ca8be30b3632dc1458d7f19ee) (ReplayFast.packedGroup 6 0x29344df89e1149a26fc40582730cf6272421982d3042e0ef2019c671035a0414019403f8016292c5298a49001a03145f1859b08ee291c63f82c90282290c7418123026a12941f185230402018a019c0df149900c601685b1128e00b452a8a47000a18c4281402d81ee290c5298a4b001a293c5268a5707de384c0058a4908ee166c665821308a236546bf8a4718fe0b2444a840b0b6616ec67b80f112d2374c17d861b00623a0c38a802d18d6376c0f58453021900c65298a4b013e2922017ce671ba601cc05480cd08f62014048400d805e001400683190626257a006ca43000a0034525800b0f5e294c01780311492251c3148033148a10fc2a58a951486292c002800d00161ebc529802f006229244a38629017e00cc06585a90b5a291c295854714aa291421f8419076e126c400848102520a745524033948a291c29d85470bde07bc39181ad0002295428c87cb155e128455280dc80631564017800500620c4c18c895e8063290c52581c70016290c5248a45148e015c52587af000a1d5c29981ef0062221c04387cb14a900c65218005001600345258a53005e29243d787570a6600c40f78a45148e015c21f862904a606440d6800114aa14643e583090942221c5528468806307bc5228a55148e015c28c81d300fe00c4127402f801a294c52b800b149a292c0308a48801b003438e8a4a805b0a6472a8048801b291c0c8802d148e07ac6e98be30b3631fc1648895040635fc01f8005149633dc15a840b12d2200c17d8a43149a00bc0058a531492291402b800d0b5216b429d85470a9e2fec0198e1319963a0c52a8e670a320fd41848aaf0cd6379c02285230402362438a804f18d61922022c1e514aa14646088c0f00ee04c430182dd013100b66bf800514862934525802f0016291c5298a49001a1ebc01f8a450e2a1f846c48c6b03de054444788130bde19bc0f58dd317c6166c63f82c9112a080c67b82b5081625a440182fb00ae14ac2a78bfb0066384c6658a551cce14646f3806f137e25ac3f186871392304442689eb1b2e24540224029805a00a2024ca551cce0b44111403f94961c7401f8a54808b376c02c403f8016290c5248a4b148a011401f8005009207bc36f81c706320c4c4af4049948e146402b81d300fe221c1278015022d0116521800b1496294c089403f94962924019ca43005e002c5238a53000a1d5c33a87af0a6606440898671035a00040198a530ce219d43938a450f5e044c1b7805d14a900ce52a8a47148a015c0f787cb15e6220a017ca43149600bc2d88835006602dc52340339486002c52587af000a1d5c29987c5149100c61d3878e805f292c524809f14a5004e4ba85d1002600ba005c00b14a500be0f484030575004e0dc8e7a8017251c52a800b1496293440a8a43001226fc5238931000a004c55981fd03fe00bc5218a4d1496002c33a84bd115622bc0d6402f949e1a9428c8a45045610fc02b895f09421d940248367054600c436a8a71008a083402982eb07360a74169802f15a60fac03a402f83fa08ac2508a4f0a3204240ff86a515660e8401f813d0842025453083d3077d004e5468a488017251c52a8d7f148e166c63f82c9000a042c65b81cd14ba2be40098d97114a293c28c81fd03fe1a9408e8e83051633dc15a8803199632fc66a8a491c26292c0048a43074200bc2a785ad0b522914419822b087e015c16e8de712be128437b82a3086609f444582410e2a31ac0f5876508a62554005803300a2081c335804500da374c733804e80db18a439280ee809f29640398ddb009d00be002810b03fa07fc0098a4f0d4a291c522822b049d004e004811d1d06166c65b828b1afe33dc15a8a4718fe0b24002810b039a297457c8803199629245598e131496290c7338a450742021438a8c6b0fc207ac2298d89141a2afc00983a1149a202c4df81ff03fa1a9405580ff12be1d9437b8051086601140e54013832601f4039802f1ba6376c054880504b2047c2398de71be200f46fe8dff024e244c48783d109b609242e6801300d9047e01e859f0e0205845fd40ff8a3229341d582df05a603fa042ca4d101625b421c87250c7a021208bc6a5022e291208eca55148e001408581fd03fe16c456d4117849e0b141d5410b94ae29240048a4b151622cc41281ac80bf295c02f84c2800b290c0028a4b0216294c089ca49001b295c0898a571436003456581ac82271d3c4bb86530359042e0048a4b1492001439287270eba294a04fca57143626cc04f40ff8d5a2722077c8171499027e52b8a210e4a0daa02fcb210975015602f817c804f294c337865314910016002871d1495001652a8055000a009c52385b10972140c22f818515550016526800500aa292c5238a53004e293c52480c514aa0b4472a8d9508a235fc5f1859b18fe0b2444a8203162e16cc2dd80611ba60bec6658e8314860fbc70981eb148a2fec04f85ad0b5233dc38a896918d6186c229807312b211ec2f081931bb602a4402823901b21c040668e5904761b4c20182c7044a1b444a7409f949a001401380551496291c5298bfb148a293c52480c51caa36542288d7f0b3631fc164889504062c5c2d985bb00c2374c17d8ccb1d06290c1f78e1303d60b446f38cf70e2a25a4635861b08a601cc4ac847b0bc2064c6ed80a91be2201411c809e81b3)))) (q (q (ReplayFast.packedGroup 6 0x201452a8e6705a200fa01cc9bb007203e4054805c80c3054c0bf40598d0a02a4239805880a7201412c805280bb11ec402803f91b208e401f804901c5013e49a80f9007202a402740599ba603e201ccde7007100160028a44809f11ec402804e80a725d42e88047044a06dc0dc8048809f236411c804f00920aea028c8a916460972027ce7b03ad012673d808a808f3a0c0f4403f9d0607ea01ec9f5045100e62de8228806727d42df403192c63772017cac5148500b62c5898d092900ae2158198804f1c5452540138362293a005c517021100264b485a304a100165248013074203dc5238a550012004c002846f05fe009c23240098012001452a82470016292c5298a1b12da1e4c45a88b303590026005802b14a600140098027149e2954004823f149626c4187841f005a11bc017818507520b4c2f68858805700ac0058a5314aa04ec12380048057002c004896d047e293c40f801314aa00145218a4b0cea13843aa87ab14a622b4015843912a20f24490863d124900ae4f88a1313dd009e2ac8a470026290c0058a53149200c40158027000a153452585ad0e2a00e2013c0311486002c5298a491496009c50d896d0f2622cc0d640318026290c0058a490012292c0028a53005a1d5420f854d0a5a00c40008ab1013a1c9439381ad0eb60ac43e64031847e004c0058a490012292c0028a5508de294c01688fd008e05ea005c00b000a091c52a402f8e6e26c2005c01307422954002800b002615e41c88947148e00bc5218a4b14aa0014005808914a6094c0098579072229244a38a4703fa107c47e8032805f293c17f88fd12bd002e4a3800b0e2a292a005c0310016292c52a8a4f14921d0452385190026001417f8a430f5e0e8420f8a350e3e10fc180802f152a1bdc2b884411451002e52480130b622954523801308de001412385791496290c1d08a53083e23f400582ff06021bdc1298032801733dc5f1859b148e31fc164889503d631ac22989590f8e25a4009803115b2295400288fd0bc216d46658de7083e3a0c23782470af2290c5fd83a11496294c7338d9500161c8c0228dd300660294709803d1bb607cc4f58077025a00fa01ec073015237c44028259007a049c01f84ff08c101163938b32806300c438e8a4a807f0b3427f896680632954523801308de15e400285a90b5a23f40248a550026011422b8a470026295400288fd083e0e842378a530af200c401f81ff12be1cdc16082bd156201d4301820b041e1c8c372403f948e2954002801314a600c41d0846f0af20a543918047007d0126527822b0a32015c21f830112be05ec18e808d0345011638a8a4a807f291c47e841f0e6e05ec1608617057a01d425984b5111100ce3938725000a290c33a803306de05f4354800105a60a5a019c1850c9a22bc3a9817b034a2ac2018ca4914960024521881d0c5206b2017ca470a321ec40c8840903de2a94538402d899e25b44fe879e8057292c31487270ff9004e00980091496294c52b896d1492209456581ac80272954002824714960a64529400d89f205fa005ca4f1b2a0202002ca43000a29240168a4b001600bc4a38a470062293401981eb032a003452784511b2a1adc2dd8d7f17c6166c23b8c7f0592050445289f514a61c9c06f8e1317f6291467b85a90b5a14ac2a78e8319962954733802b14860014524802d1496002c0178947148e00c4526803303d60034529854f149e11446ca86b70b7635fc5f1859b08ee31fc1648141114a27d439380df1c262fec4058e83199603b406980e1143e285c6e987151306282c30d8c6b0fc218ec1a28073032601146ed8701015203344028012805739543278523040236240c985eb00e611ec015871518d5004e12c8012806729340068a4f08a236540058a4b005e290c0028a49005a251c35b85bb1afe2f8c2cd8477148e31fc1648141114a27d452980310e4e037c7098bfb148a33dc2d485ad0a9e3a0c665871518d61f846c481930bd601cc019802d000a00bc0058a4b006229240068a4f14a6251c523872718fe14ac2a783a101a6379c06740339caa11ec015ca550056036440287011bba02a2017ca4b0e3a35fc0058a4908ee166c6658213148e31fc1648895081616cc0a08803001a00c47418a531496290c019802f149e29345248d7f007e384c06d87150fc100fe33a8aed115612f2017c0331caa00b42b98a4703d600c452a803f032a29143278a4d14a6292c0058a4900c2374c0068a4717c6166c63f82c917f6148c10081931bb611dc0a0861b14aa0b445218a4f07de384c2288d7f1996084c44a840b0b66200c6ca88a513ea3a0c38a802f18d61c04022ccf713d500fe0068a4b0e2a1f840c98a4d001a002c0188a471496295416880331caa290c5298a4f07de384c2288d7f149211dc2cd8ccb042631fc1648895081616cc00281411006365445289f500c2374c30d807308f6399c2e68e831bb602a440288d91cf6165c3688e591bce37c43b18ac704120622019c02d001a293c0058a490062290c5258a530742031452a82e90d4e00cc08180ec8067292c018800d149e29340058a531492379c0168573148e07ac2288d7f08ee166c665821318fe0b2444a840b0b6600140a088031b2a22944fa8a4307421ebc0198e13008a048c09a84a517f616fc081803f1ba6283c058815e808b) (q (ReplayFast.packedGroup 6 0x943d9404b94aa004c00283470a7a2c544f28a44807729542648a4b0e3a291c00385750eaa02442378005016e09bc04482bf004b024c24d401180762934525804b0e3a291c2ba880b0e2a00141468a5500fa292c38e8a47000e1c540ad857514921d540488005051a29542658073011e01c411685570a8a01ec00880930e310046008851b14aa131c265801314961c7452380070e2a056c2ba846f000a0a3439189f90d82023c3b88071045e08b42ab88e501ae09ec38c84cf004a11f403f8a490122292c00081ad012a02cc0b88a530c9a152204ac013000a113428f844901cd01fe05b80c7006a03ac20e810100162912012c00702b615d4037845914aa11bc01281bb089a2904522407d8d76147439189f900fa00ec5268a4b00961c74523880b14aa001c2ba86bb0a3a056c5248091000a0a340478071045a155c2a2828500f60d1c25f871905c205c426789890a921934529407d94e22912039c005051a1c8c360401194aa131c265803b149a004c525801100961c74523800710161c540ad8575000a01bc22c846f051a1f744ab8723036a009424386c1006a023c137822f089a2904522402b82ca113c015817e809b07bc522843f0186015c4cf404b94aa012c0028a4f009a1c74525404d948e185405b822b1489012e52580070e3a291a01dc005149600ec38a86088077251c523402d9bce11cc49f40278f862c3a009ca4b002622ec45c81ac802701cc0268a4900fe291c002828d148a07f42a285570aaa00ec01680270026025c2ba842300961dbc16b807512be1f0c169807d000a025c0ca809b0146293c35d883d068e21d413982e1067a1c8203ec269006a03aa039c04d000a1aca025c00510ca0b143b7403b800a004c4f9402d800a004c4f98a4c804f001440a830f15c9004e0098a52803b00ec0da40139496009c34080110d0607243d28a5508ae15d40028919123e004c00f80230996056404a8a49149a1e6c38a86bb005a0e5c2718a470e46180c0df40139496004c38e8a468027009c5258675019629140268575000a004c134804b14fa0a3438a801d07be01cc387404b9496009c0658013000a29141348a49012219d405280570096293c0bf80ab000a0f7c146807c81571cf414d80d510a902965258091019629140878115087e0a6c52780d510a901ce03e8694803b00140ad80670e461b02009ca4b099e004c0528a48802729542648027123e292c34080110d0607240658457099e01342ba8005003a293435d83970a3a01bc24d846f0e46215405a80bb020e029c00981d101550076010801d00e5009e525800500fe291c01387150c11009e0138a4f149a1d1c529402794aa009c52680c5018202f4522843f099e24a403f8a4715e2254452940c5800a01fc30a8a46818301340028a5500fe02dc52340bd800a29540268319062601fc52380b780de11bc0bd4027800a01fc52380270c11025652a84571496133c2b680a5149100460088a55000a16c4030409393fa25b458d402b853600aa03ac0bd07810186003865100de2b6a008ca4b0e3a291a007c00f00220c84206404d80c60012015ca4502360132006ca4b001a01fc523400d94a60014003828d031e003452b802b02b613cc2ba845d0fa6031403a809304de03ec0304093801a295c22e8007000a01bc2d8861115b6295203ac00501822912015c02b115622bc0d6402b801a295c2d880050126295423784670792176452689bf148a030c060800b04de07b42c6802b08de0014060826f0016030c1e48a4d0b62119c2ec850f051a177c49885f5012e03cc2bc80750f4e087c3ba847514de13b447a402b8e2224845278449062e015c10d813d09da00aa049ca55000a29140608675019600341468a5708de09bc233850f0b62063c1718b0d0be6223431882bd0e3a29c2006c00d0d061a0452488ad000e001404980b703921ca2049c0930b6212e403787b514aa061c56d4093915a0724394400d800a2914061800d000e0a340668005000e2924456800d148a2a3404b845d051a0e842bc89d3149e0fbc38880750f4e09a404a809301461ee2066c15b09e6228c2c389db018a1aac06688ad051a0fbc38885df13ce025c05140cd949e10fc02b806713d22952006ca45149a00142138041051a030c4348adf051a063c526800d02aa1e5a006ca4d06760032062c4f302b6060c35540bf8d021a0c1b78a530e4a174a052c9fd01220292058c9c90161021e4e08086815f02bc52b40bd817a1dba058c02f09b102be0488a4881572914527851900ae1a9407440a9915a295a052c7550dd9027e49e8436813b2054406400994ba002204cca4b013220fc523409b81321c7452340998136146452a40938126026204dc71d000a025c14681550132078c522819103b90266003809b0b0e08b2003c0070009017659181cd040626542d98cf700fe25a463f880300ba01443ec40958a5215143bb40919436294a012c00514aa06d40ad80250c5a02ba046c021004600742c38a3a8117073452e89950e722bfa044c2c50c01021e1468351151e1812042c213040611dc65b81cc8103030c434407f8e3a292a03ec08f0232039203bc58713d101d6061842301c901ce27f829280df15d4528406d8e4627e45234007800e292a031ca4b000e1c74523403f8fb626ec01f405d8fb6296401fc47b0d0a) (ReplayFast.packedGroup 6 0x21c3048a4d00de11bc30a86a5016609bc33e848d036a010c04e846f16022912005c0111492115c2ba8037000a18245268a53002600f400c8021032a0594265889305020b4c00f8a4f0a32185400580b2804300dc003801114a6292c00c80050aea004c037828d004229243148001035900863b289f914b5007e526893d101627840b782b7026a18cc32386990b5d006600884570aea004c5258019000a0a340ad80250e99006600280070022115c2ba88930c4a007a009c0110742001c002828d02b600442ba808f045a09ec05180130b2229140328005000e0a340ad8575011e08b40358771018610ec0884013800a001c008815b051a15d4038808f045a01ac13d8019004223943ab857d0ee2294c22b8037149601f400980c31489004e011841d01d600d40598001002607bc480873c804716b405180788027292417a81710caa0ccc20e86e701c900465258005051a009401b8a4b000a026c04b828d14920244028815b0c1229342c383b9002229240488049000e0a3404b84230ee2011c01f80ea8023012401d806d08e2108c02b8351002606540118099149e011c405871d016200bc52587a3002100be13984e30bc600bc02a8a5280af292c002809b006e001c1468a4901220ee4238815b0b0e182452681b510f22244249877105a6011c01f4051917a232c25d4049917e234425d40478186291201fc0910772025c146809f135e26844ae4037800e0014146815b0006025c3598587009e00dc03b822d0eae292403d80910e32159436d403d800a0d4435d801d06bd00de583800480670b440234029926a0162013c033007a11cc592401f829e01bc34e400b94aa0b7c05340098f8a020a001c003074200142118a45128e291c003814f00de025c146801f011205ec01a8027079e015a001ca4b0e3a001400180c31489000e0028097000600fc38c828d02b6161c5238007045a01ec6658cb7014a31fc52580490052384c52a82d11cce18041658423125a35fc72a8cf7006e374c5228bfb16162c8c028864502fe022c32d809912d2222c5278d95001222943628451001500a6036803b005100465238603000a0a340ad8587012e001c116806d0122292c04d8723134226bc38a8025002206b436084d911ca065404c8551149e18fc139404980c20124002809700061c64146815b0b0e291c003822d00f61804165803706a229140028423032e030c585805c80c31c74525405d936e1c8c28d8a768093291c00180050c020b2c04b8719051a056c2c38007045a01ec3018a4b0e2a1c8c0de403f9492292c39287270eba294a001c003000a159401f8641149500fe3598757015e017a014c7b50035000e5258565000a29546f383a30846395402482471afe00a4316808d00ba00a413183a3149615945298a550c5a091c6bf858702b633dc72a81950b96000c38e81871bce00dc6e980a501560ad45248ccb015a02644ca806d149e36544b484510b76229401f8e130f6a006a02eca49199602b4002828d012e292c6e98a4517f62c2c4f3866b0c8a01fc07b801b148e384c0038cb700b900a62b2800514a60a3404b8423009200d40758029107e291c15480568053292c002828d02b6161c0148771000e1c7452340298e46161c0ad8005051a292c52a8adf00521d3412a8a4880af06345714037800a015c0308063051a025c52684310082056c166870d11e6161c11683bb00f600da030ca4d00ae001414680410382291c38e8a4a80af015c41d8a4680af062c526818d163a001200fc0970af20e8421180748037007c524801b149e026400284230542024452a80070a320a3404b858714a62914546887d087e030c02b84711616056c0688066803f1c74523401b94a602a400d8a8b1491006e40f801b14aa00144a880a91242177c1238a4d1262018404b815b051a001c5248255003e030c52240618e3a291a00fc5870d8603943b880128037295440f8005051a254405489210bbe006c00f802302b21c7438a8aa3148e29340c4872312622914050827f14ee03d406184fd0a2e025c26a404f800a16c403040398e3a291a005c0390016013a012c715004902ce00380b680b3016452940ad81222882051c459000902160428a4880930014056404791b21734023804901460892056c0c3148902ae63f8a47000e2c22052cc7f148e001c65b821480c7018c00240a383f2002c0db40918122295a029c00b00a5011e005804680ab015452b409b9396295a04ac00b07c1024e005889c80ff1d3c52b407d801607b2039c00b0ab901b64bb8a5680d322cc52b404b916a295a01dc97914ad00b60168a528027161c3a640118e5606fa005c5750076008400c801112da2954009800500960a340ad808f00e208bc2be822d0aae09ec005871d1495002e5238a450186002c22c89e500d2002c4f28a608097292c003871d148d00ee525803b000e1c74523403b94961c5401d81ff0a8a00444b6847114960014039828d14aa292c025806d004a0d7a039c71d148d01b61a3849b015a02d43b286c080970a3452a84cb1126078c1a380ad016e1d9435a403b800a1aca012c71d00d9004652a84571496001438e8a47000e15d400885570cda025a008ca4b0e2a1c745238005051a15d452a801109921c8c524803b006a18e40f2815b0c0a13ec06484590eaa024402580b9016a))) (q (ReplayFast.packedGroup 4 0x379c6358a4d101611446bf8a4b0022384c0018cf70fc21b14014880500a609640168009006226fc3f6871d0e0202c45238c7f10ea07ac4e389490b1d006e00d895f000a018c3594023800a030c52240218e2a292a00dca550036292c0108715149500860058038803f0a34012401b801a292c0018a49000a0324211803506a60114529400f800a2a8c525400d801a16c41d080050846003c5228415063e117404a40118022295438e8a470e2a002a008c01b0022295200dc00300361e942fd40079492001a004ce550065001e0028a450232001c0478a53003e293414680030046027c52a8021029e15e421183a10be621a40cb8629008600d45178001004e0014003828d14a61c6c0ad85db0011009e415846d058a291c47d81b30015008e0618004800f001c38e8a46804329240018a530ffe2914056806d0be6292c31481ac803f0014020828d084e020200eca531bce009a00cc07310ae1302008c019000a15d422b801d149e0044525871d148d0076001801d149a0064525871d148e002c3f68a53017e1d1a00ec0051546292a00cc7151495004e0058a46801300245244011809e002c003806f0a3211bc14680110c2a1a9456980b305be19f416c848d0912007400940118022000a009c00702b628dc02d853b14050046003800b02b6) (q (ReplayFast.packedGroup 3 0x600080908013000402f4007800201a2002c0010095000e150800194962954006800f148e002452480110006292c52a8519000e001422b857508de1854059826f00020c4c1d582df0ea20b6424480a700b6013400c8a450d4e030c21f802a80231c9c525400f8e3a292a001ca4f0005003638e8715002500260048a4b0e3a291a004ca5500120c7c19084670b6219441378092801329542d885028007292c001801f0009000e00d8cf7001e35fc0108c6b0ed629546658085056a2fec07e8895081625a44018a4500462924002828d149a11447338097149600340088423002a005c4a08d95114a00740318cb71b2a) (ReplayFast.packedGroup 1 0x524800b1496000c000800914a6001400381ac801703dc523800d00162952006c7151495))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000000000000008004000000000000020086000000460200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000000000000008004000000000000020086000000460200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000000000000008004000000000000020086000000460200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 58, 85, 86, 91, 101, 158, 171, 230, 235, 250] 0x400084000000000000008004000000000000020086000000460200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
