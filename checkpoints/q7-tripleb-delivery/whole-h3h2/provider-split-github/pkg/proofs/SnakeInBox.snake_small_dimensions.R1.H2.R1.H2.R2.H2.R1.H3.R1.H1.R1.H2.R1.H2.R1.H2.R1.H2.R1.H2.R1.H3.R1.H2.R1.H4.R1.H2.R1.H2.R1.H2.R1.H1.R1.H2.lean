import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f637c6e8db)) (.fork (leaf 0xfe1dc39837) (leaf 0x13583a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f636c5d89b)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d2394718a5)) (.fork (leaf 0x14224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x102169) (leaf 0xfc5f13e0)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15226444809) (leaf 0x139842))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xb6565234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822844f899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xed5d3254)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x20230440841)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x132834)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021f43a83d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ba36c668cb)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xce595242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x10f18d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbf57723a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x5a034)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf4de2258)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56831) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744681d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe3dc037e)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d2394628a5)) (.fork (leaf 0x1a625449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xff5f73ec)) (leaf 0x1ea35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2444688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644b889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x10a60d418)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14622c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xb255d2b8)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xe95cb252)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c63867)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd1d9c336)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5588f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc357f23c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xf8dea25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239464869)) (.fork (leaf 0x1b62744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c457831) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x110619268)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1de39c578a7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x1422744d895) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe2dbe37a)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea39471865)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc8589310)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x19222424809)) (.fork (leaf 0x15229c52889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13623445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xb8569236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xeedd63aa)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1418d2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1de2bc5382f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10116f) (leaf 0x10960b414)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021fc3783f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10914b) (leaf 0x1d239c728e3)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e25c4781f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe7dc8250)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de3a473867)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x122894)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x73066)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x12d8aa)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23a472869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdd5b3364)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c457891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10e615428)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3946a8c5)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1288a0)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a626c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121812)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x130830)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x7)) (.fork (leaf 0x1c22844e891) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12c828)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d239c72869)) (.fork (leaf 0x1722644a889) (leaf 0x142854))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xdb5af24a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1b235c2c857)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0xde14427847) (leaf 0xb4561234)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xeb5cf252)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1ae2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x123896)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45782f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ce394718c3)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xc4d82302)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfb5ef25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1da394668ad)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x10615d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16e2d459833) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3945a8a5)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da394718a5)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xc758730c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xfcdf23e2)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1922a444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11b806)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xee5d5254)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xea1942a845)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x108e0a264)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f636c6589b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13783e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1b235c6a8d3)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe75c7250)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c718a7)) (.fork (leaf 0x16a2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xcf597242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc05792f0)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xf5de4258)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb2362)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1021e43b869) (leaf 0x13683c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba354668c5)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a2544681d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe45c1380)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcb58f240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xffdf83ee)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbc5712e0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5)) (.fork (leaf 0x1422744c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf1ddc256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12581a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e41a)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x14624c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb355f2bc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xea5cd252)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x13e2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd2d9e33a)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc5582f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x202384688a1)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12e8ac)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb824c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a268)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17a2ec568ab)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca38c52865)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x120890)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xba1340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xb956b236)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1822844f821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12b8a6)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x110197) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x154878))) (.fork (.fork (leaf 0x10c16f) (leaf 0x109e0c416)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb155b2b4)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea19422825) (leaf 0x129822)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a815) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd159b244)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x103e003fe)) (leaf 0x1be3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11e88c)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xf7de825a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1b62744d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x12689c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e22c457891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1348b8)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b634c6589b)) (.fork (leaf 0x102a03) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1de39c678c7)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe65c5250)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e25c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260)) (leaf 0x1b23544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c237c6789f)) (.fork (leaf 0x19a2744680d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11d80a)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x4e01c)) (.fork (leaf 0x1822844e821) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf3de0258)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23a473869)) (.fork (leaf 0x1722844c889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xdbdb035e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xb5563234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a8a4)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd4da2246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x107607262)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11f88e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762d459893) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x111e1c268)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be3746d85b)) (.fork (leaf 0xee1cc33857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2d4568a5)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x16224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc758723e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb6d66234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeddd4254)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba15426845)) (.fork (leaf 0x1de2bc5582f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1328b4)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1be36c678cb)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe6dc638a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xced96242)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x102dfe260)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13e2444788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbfd782ee)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5d03a)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xf55e3258)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1d239c64869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdcdb224a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x106a0b) (leaf 0x115623444))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec5a8b3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c124e)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da39452865)) (.fork (leaf 0x13625c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xffdf825e)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644b889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd9dac248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10ae0e264)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe9dcc252)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239c53867)) (.fork (leaf 0x10e195) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd259d338)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x105603262)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023846f8d9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d452825) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xf95eb25a)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdf5b736c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110619430)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee39c5b8a7)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1de39c5786f)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca38c62865)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x120810)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfedf625e)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c23746a89d)) (.fork (leaf 0x15623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb8d6a236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x110a1f)) (.fork (leaf 0x14227c48821) (leaf 0x149862))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12b826)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x10d197) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a16f) (leaf 0x109e0c264)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xb0d5a2b2)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd0d9a244)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xda19416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1be35c6789f)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11e80c)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7506a)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xf75e725a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12681c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x1de33c5788f)) (.fork (leaf 0x1822c457831) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134838)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c698cb)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1be35c678c7)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe5dc4250)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121892)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126645274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbdd742e6)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x87)) (.fork (leaf 0x14227448821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12c8a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xdbdb024a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x20238440861)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13224444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xb4d62234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12a824)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee39c71867)) (.fork (leaf 0x16e27c4c897) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd45a1246)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ce394718a3)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3946686d)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b9370)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11161b434)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2dc578a7)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x148689288))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da39471865)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc53827) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12f82e)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba36c6685d)) (.fork (leaf 0x11e23445883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb7d68236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xee5d53a8)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xbe15c27847)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x10960b264)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021fc3785f) (leaf 0x1378be))) (.fork (.fork (leaf 0x10314b) (leaf 0x1ba36c6a8d3)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xe75c738c)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x122814)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14b866))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12d82a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc54831) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10e615266)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da394668c5)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4688b1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14585a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x128820)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1a625c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1005f93f0)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x85)) (.fork (leaf 0x1822844e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf25dd256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1422644a889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12589a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x133836)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18624c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11a804)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xeadce252)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de39c71867)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123816)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xfadee25c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xdfdb836e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6989b)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec578ab)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe3dc024e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a4728a5)) (.fork (leaf 0x12e25449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xff5f725e)) (leaf 0x1ea35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13a844))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb9d6c236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf05d9256)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13225c4a889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x10a60d264)) (leaf 0x1be35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb1d5c2b6)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1298a2)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c244)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc558a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x131832)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xf85e925a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a472869)) (.fork (leaf 0x1762744d88b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdedb624c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc48831) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10fe18268)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b634c6585b)) (.fork (leaf 0x104a07) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1a233c668cb)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcdd94242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13b846))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x11d88a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x4f01e)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf45e1258)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc56891) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xb5d64234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x14227c4e821) (leaf 0x148860))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xecdd2254)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ce38c53867)) (.fork (leaf 0x16e27c4b893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd55a3246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc658523e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xfbdf03de)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xe0dba372)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c436)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14862c085ce8a3b0aec15b838a8a2b193c28645138e9628743a7450d8eb61d541d144fd8a3a257227ac40507b1137e3ed84de89c709ec13e837089c30c9c3d284df8fbe0e8a26ec52112b9136e1068370880f1014203863289b312bc255895d017e135e07080e30715135649583e089a710241ec44d18efa1dfc1b944cf87b2133613b827506e10c9e4b287a1064e1e92265c95d05de132603580b684d709b41358370896b37bc6ff443d887a3132259c43d189512c621e8c48895b10f46234499887a311220cc41916c9125e20c8b62892b10645b0449388322d7a248c41916b910962128b56891f10945aa448b884a2d4a244c42516a1121e2128b4e885310a459c448588522cda241c429166912062148b3288ff10a4598447d80162ca223dc43b15a111e621d8ace88e310ec566446388762b2a230c42d155d10ce2198a9e88bf10cc54e4435886a2a4221fc435151d109e540843f084e29ca22cc43f14dd046e4ac811a809725640254455905a288c418444d8bb227ac2eb444b8af6175a224c6c911aa1be2223c3c509461e1424d444581b2257a221cc5f0dc6318221ecc410002310a21bc63b0c7a18fc32083a30ee21dd44bc403392be035401980da88632a9c554842f895a2582214cb2d079e2cba212cb4b0b0e2d32210cb3b135a2cf220ccb5907a62d6a20bc4f512c5033658c8b1715d6269c57640c79602031c581400b80162c4c5808b0302fe002c21c843b162603345608ad115c6002c21d842d1626033458a8af915f62bac5768adf159e110c55f417f95aa269456b40cd96062c0455b899d1571002e22280cd08762b4c21c8ac5086e2ad42198aa502fe106421084250852105c0058dfd1bf628d2005c00b1485105e20b8a50885310bc52d4425885229a2210c42514f1106620c8a8882ff10c454b40cd887610e42168433086a2b9c5748ad515ae2b445608ac3156e2ae45588a9f15220334213842114e229cc5368a6102fe297a066ca8114f629f4066843c888b10ec21c842d15fa2bfc5758aed08822b8c5688ac308872abc5538997155111065768aeb15aa268c56b443f887e29741df8a5e887f1084530443d8a4e257a21dcac707a22b2221cc42d086e2aca216c439087610b4213842115062a1453e8a7114e629b4530817b14bd10ee21a8a92887310cc5504437886e10d42188a94886f10cc55144359516000c546443395320f1454d4431883210b45434419884a106453b4425885210945334429885e10a452c442f885e10c46fd8df9146510c60058a40885f105c527442d8832109c53a4419884a106453244258852109452b4429885210b46fc8df7146110b60058a3e8853105c5264427883210845314419884a106452a4425884a109c6fb8df5145d109e0058a3c884b105c52544218832294c21084251be637c45154425801628e2210c417148d106620c84211bea37cc5164421801628ea20cca49082f2564522400b92aa28da004c00913c6002a20ac00913c2002a206c00913be002a1fec00913ba002a1eac00913b6002a003c0091382002a002c0051312001a1e9c005130e001a1e8c005130a001a001c0051306001a000c0011302000a1e7c00112fe000a1e2c00112fa000a1dfc00112f6000a1d1c95b12ae25d21c5c95912aa25ca1b9c95712b625c21b8c95512b225ba1b7c94d00150db649f800a86d7245c0054367922a002a1b2c91300150d5e43a800a86971bdc00343298de6001a193c6ef000d0c86375800686371ba400343198dce001a186c6e5000d0c1635d800285b71ad400142d38d66002a162c6b100150a46357800a85131ab400542838b36001a13fc599000d09ce2cb800684df165400342658b26001a12bc591000d09562c78006849b163400342458b16001a120c589000d08fe2b280028477158c001423989c2001a11bc4df000d087626e8006840b136c003420389b2001a100c4d7000d07fe26a800683fb134c00341fb89a2001a0f0c4cf000d073624b80028397122c00341c98912001a0e3c487000d071624280068373120c00341b38902001a0d4c47f000d069e23e8006834b11ec003419f88f2001a0bfc449000505ee223800282f3001c222800482ef001c221800482eb001c220800482e3001c21f800482db001c21e80048297001c21d80048293000c21c8000828f000c21a8000828b000c21980008287000c21880008273000c2178000825f10a40044129884e0022093c4250011049620b800882471054004412187a6002208fc3d1001104561e78008821f0c6c004410d86320022082c20500090406101800481ff080400240fd83fa001207ac1fb000903260e680008167072c00040ab83920002051c1c7000102360e28000811704a40024089824e0012043c12500090216091800481070484002408182020002038c0fd00010196045800480c702240024061810e001202fc0830009016e040800480b3018c000405780c2000202ac05f0001014e02d8004808f0164002403d80ae0012019c055000900c60298004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x159a0e1c007038519de1c8896a8ce710544a7400980122542337c67712c51846308896081af035c4af40d581aa257a29bc3db12d9126e1e2849a8a6314dc4af452d8a5a257a241c67912c511c6298895e886b19cc4b1442b8cde258a1b4c00908550d8e1b1836912ed05fe241817f16422c8c58c8b17019a11c40bf8b21019a2c5c58c8b230a7e2c0c5838af1086a2b5420b8ad688e32574074895f16022c1c578843515aa140456b417f8f2e11c45818b0102fe11c458087e90f2e1f9c21a8af315b2118c389843108be10fc3b2845914d6263c53647e988e22c043cb895d15da2bc43f3843482ff2bac578817f08691f9e56a809715ad1f964b18671141e19d23f1c84109e611523edc21504360dc21e0c969081e25a408c83c0813f027c04e83708fab257434184ab09f91ebe4158a2110611eb64af81b5008603522f0cb990bc22e6a12fc25f0a3a0a823d4c8670dfa1d3a06dc0db12bd113e1df86ff08e6113a3d0c7f30ff625e23cfc38f12d51d963b28a7e88e311c458543f187e2370a3ccc3f11b811e5e2388b0c886310c455547138e262aea3cac9650d9a21443d0478f92c212a43c0c9610c7e1852129ccb104a632ca3becbeb0c862fb23bcc96b07360edc1c747779a061f8468247738e4e117401d895c8ee317bc0c4876f874600141c54767984e10b461246f397f22fac4df8bec8d7f32c43ae8cb28d471fd44bc40b592ba02dc4d080b48a4b1a7c33745098002098437a44af89fe19ba1dbc909076e25a223ec1f706a911e628686f307450e1e1c789cb070d11863ee87d912f1110627a896c887712ac257895d017e263405d4439877a04c41c9442d8d46258a214c5850b9d10961cc8334869f0d3c4b443c187821afa210c3bf089d10664b08619140a185215ac56b0c21037e2be863d0c61031e3c2878306e5030e4af84451336037a050c2b9056a25da005c4210ece10642128433169210a423c8461001610b421c843b16522c5c5958ad50882030c56b8ad516322c5c5538aa9014214244ae40c3955e2b0c0638ad715aa2c6458b8ab71572030c292895e818f2b4455f8acf15ca2be40638b0e88c3118456f847d019a2bd223cc47d019a11e457c8b1100162caa3b3c13716e510865c28b830ece10845ba476788662d142478497090b04dc5b84433890a1d9c2388b11086611e457d4767964e11c45858b0116062c9458c89a9162d11c62198af715ea110421ac42715b510ce213846115c1109e23887670ede10cc21a8765084d1dbe2188aac8ecf1c4c55e476594f611dc53e47419866001c61a473998da0014637473798f61c2463e472d8e5a257c69a83131a651cb669988711a691c7e6ca839d1b2d0fc64b68dbf07e236f238ccddf082a378223dcde7001237a223cc46115ca11ec38984391581118623c87190862118238cc713157d10c65538961155210c4037895c826f2d9c5b4813712d5110e630844312d207e462f47158b0a1a6431a4713956e01fc55c470f962e2c642ad85558aaa0e8a386ccab197e33046588cb3194a273c64e470b87461bde1e8838a8deb07bc10a81ce8de71b1c39446f187e20f8a377c63f0c7a1432376c76712f11bae3a3875108d61b941d1876112f11b963af86e48dd3185c4b046e791c6233a1bacd7906ea35ea372c7650745072e2e9824503960e8a328c6530ca215c2371c79f12c9183e30789608caf062c4bb42458b9e09142e946538ca6195c28646d38d4e15fc2e746d19a0634142dc87fd12c91b2e0c4814c87bf0f7c4b640fd854e03f415646bf83ee0d3212bc24104ae174235dc53d07451ae64b583a102660e2228fc51f12b91ade1ae835f07150e5e1cb839f12ed1ad63b7877907451ace4af853103f614b2358c7a112c91abe2ab855912f11ab646b88d311a223541d185510d57154c4bc469d9af223646bd468b89be0aa4344c7f90ffe0e8a336c833140220d21cec39d12d519a6084854e8ccf0d7c08483388cc325ac1c789cd071104ae1e9835f02120604095464f90b221944bc464d83da0b1c15446498c0217fc323c70106e519162c289688c531fbc3f483a28c4f09e413884e90b7d18965cf8bb48c47219c41b4621897618ca06ec0dd12bd18764b1859f0cf118364b583b30b8d180e3d489648bbf1b8448385468bb315fc31645cd9192287446645c9870e25aa2e3c38712d517166d483fd1b5508060f082010a7115260ff85488b7f1bf441945b99a060af468245b79af235ec47188e50745169606f895e8b470e8c263c6c70f5103664af899901b101fe03f84c712bd168666a8cea8b3734fc1ea8d408b2f37242cb459993a60f822c5c58b1ba5165e2c58dd0853b0a744b2459587de0f8a2b0c8cb12d10c1618285608b2718f431b44e589ca126a2c8c5fb0acd162649c8588853b0a6c4e2829c8b1f35e41b08d7a8b1b1d444f5874e8b1737342068dce8b13161431645658aca25722bac867105d15ce10e8265074515c63ab875912f1159628c89f70a2d158e37189688ac308ec1b9455f8db61d1a2a7c339138a0cea2a4c34b0745151e3a48a1f0e8d150e4ae86890a69138627089648a830d444e483528837103420d43dd87ba25b229ac95d108a13cc28c420b8416081c1b845338746143436a874e80df01bc25789648a5f0cd419e808706ba0e2a26dc21109b5149e1da83b70b9d) (ReplayFast.packedGroup 6 0x234a46ac8d511ae0e8a46cc6c30d7910be217895c91a71b1435e48cf871226dc33b41d383a61f9a466c1f50fcd16562ca896c919704240aa48c992da10243fe88c7831e06341b846978d2e19f433a48c582d605bc28e48bf835e19d2089c1130f2d22f60b5816f071522e627b849a85e70bcc4288964916f087c1108370916b343c68885b919ee3364671484d92ca20f4358483192c6167c340866e9053258c2d48505085520964ae80bf132a02e240fc969081e045c1a644ad9a9a34ac256481d99be33e2409ccdf19e5201e65b8ccc900b110c6504771991a32823a0cc8d194d1cde3a087368ecf2fc4602476597e2302a39cc41d17b51c7e5e38bda8e332f1c5f0441388262ed209bc13717211c4e5bc8b908e1704dc5c545c596f22e2a2c8c4991062342224cc491105233d2248c491104a3382248c489103e333a244c45f0ece32e222fc4430e72328a221c44308be122424c8c568887110c647445f890e117c40e8c1c890f121c4098c06890f107c4038bf2883f10744028bdc883b10743b28bc8883b104c38f8bb6882709742488ba084bb04dc2438b8c826f11fc09b8b7a84b309743b1876904b21c2a18bc5e703021dc20e0c5a710f60f3c2c0856b0b2106fe0e081be80a30704028404f862e013a114c31704510476209811c837b107c0de404d883e01321c0c41d0701079620e81e4884f109c426443f884e2c1c21f8719163d11fe213847f0e262c221f8c5c507e120fe41f83f0908f171442348b3907e211a458cd771b0d22a66ba8d86914f35dc6c2489f9aea361244ecd531ac9226e6a98d629133348c25948979a02345244accff1a2922466808d12911f33fc689488d99aa33b2444ccd719d5220e6568cc2910332bc661487f995e331243ec495193110f6608843c90ef304c21e487597d22ff2439cbe717f921c65f48bfe90df2ef45e9486d977e2f52005c00b1759215e0058baa909b2c1c23f4427909a109c56e484d95b22bca23dcdd708f5125e6ea847a891f375c6ed44859baa376a0bfc17f172911660bf8b92801705fc0058b96886711645be417f909a121424b848f02fe10cc5a3484d88b22e02424c45916fd11ee6ec847a8b17372c2c543f19b760fc2423cdb907e11e666da87988b8b364c2e2483f9b221712376cd8f0dd91cb66c686ec896734c425944b19a5e12c22cdcd2d0b361cb469c459b8b363512418ccf110533374412cccb103f32d43b3cc9f0e73110c645449598ba1252249cc5b0925122e62c848a8e6f3154244444389321cdc39c8c530886318a39cc73918e11cde39b8c7e887b308c21e448198421202231cc1f08c51d0660d845e8933207424c874118321d9c61447418e8230da40ecc0310272fbc403cbd9100b2f143b2cbb30e3f2e74248cb89090f04dc5bb447f963a10fa09bc719026e12442438b3f163611fa09bc13716d51c66582871395b22bba218ca6d086112d6535843088f712d423d87191bc911ee23d8dec896b12d438987191bc51c4e23d8dea8b8b17146d3871f1b3917162e28db08ddb1bb46d2871f1b351bb62e28dae896712cc3968d3c8967166c6a444b189621cb469d44b18b36351a256c4ad0e5a34da256c59b1a85125624a84ad088631aa256c73918f1125639b8c868927124c24a844318d1125639c8c7689271cdc642448b8916124c2218c6689271ce463a448b8e6e320a244c4890916110c632448b8e7231ca244c737190110f621e84890ece30c2244c741187d120625984810ece30ba240c7411879118e25884630ece30b2231c7411875117e256845f0ece30aa22fc7411871116622c849502fe2d0c2454459826e2dba21fc43f092612242408b40887f04dc5b6443188c61c4c218845f087e11643b246eb9b3e0edc6d0431390e20c4c4af46e58c7618fc320863d0dd61b5c1d1846b0e961b9437644cf92da100c267480392da102426746a39a06341436886a28dcf25a436b86e68d7b000438286dd0d7912be4b1869f095d11f64b4840308f91bd600086f482070f3c083810280cf0f14048807700cd0f8e4b683ef07c51b2e4b6826307de0f8a01bc0370d951abe1e2807b00cd19a61af86688d5b234446986af0d59073e00081d5039d13961e284e4837710b40dd427992da09e42694449800a112227ac4f512d9111e2f3818116322c5c2a2853f0ee203cc4ae4387870e25aa032c2ad13920aba031c5030bfa111a02dc06300b60aaa02fc05f00ca0aaa400c2b113360aaa30cc82d13fe20d230bc9610c3227bc30b40d981b20372047c3d1011d0f861f0896c8ffb0f644b647fb87c625b21a6c34d12d1185630a89608c27184c4b047f38c32258214bc29712c91fbe00086bc87fb0ff448c47ed918e25a23f5c8cf12d1103620689428df3001437c47e9918a25a2211c8cd12d1105620a8422817702ec4ae45198a32257228bc51712b9146e28d895c8ceb19d44b146718ce2258a3d3c7a712c91e8e3d189648237161c08d47e78002073a3d2c7a512c91236001848c87ab0f5443b4797879e040a14ac29512c90a6614c896485370a6c4b2429f853e259218ec3d5063916761e9859c8cf30f1403340bf817e257205bc0b712b902e605c895c817b02f44ae402b877e00aa1aac35512d10d4e1a9896886a30d444b4405d800601721c7c38f12d50e261c4896a871b0e344b54567879e))) (q (ReplayFast.packedGroup 6 0x1bac5c3895d13f62bb43858625147a104a179c4b505e6352c6608cd31976261a4d4c4b51351260625a8980907f12d441f489985e62262256cd4b05e612b22cdc2f30b35212637588488e6f0d6c39b44438dd60d6c2188443194d122e1ad848a89270d6c249487d86b621f222cc6eb08b110ce3758432826f10c4375813682ff1bac0bf449188620d6c375849119e5117e375835b0862117a402c4310dd60d6c40247398dd610c439c441f8dd610c420f449988620d6c3758498891310c4375835b09123332526c4310dd61c2a243c6eb0862121a525c6eb0862104a12ec6eb0862097223fc6eb086211fa066c6eb0862033220ec6eb086210745f0486f801621ba436c00b10d922ce25a88b287e312d41f84847896a211a376c4b50dd91cb625a872c913b352c44e489b9a96226a258c2f3096112ce1798d25096529266a58d4e8d9f352c6a8440b89d613bc1b941df8d9e077c4b2430b88160ec418581b706d1291e4ae80e3006a02fa50ac1f5054d19660a7804702a9149629289628cab196432a83a28ac725842f9863f083107e64b483a311aa1b5c2b040bd83f2158a05dc0bd131602ea3d2c7a3142a1e92522c95f012a036a521c2c101fe0e2a12cccb104b232ca09dc96b077a04ec2e34a33908228ca164c475120e1d1a160c2c1059225da037c06f12c1290658c853f162d269e4b28cdb0b7227f242bc85f106d21562c587990b2e2902317c62f142218b237dc6fb0dfe0dca2fcc5f912c1002e3758857001627cc5c3400b88b2002a375cb3b02162cf225ac6eb12d510c621889fb12ba117425a435b86b6269c4b242f39a52349c179885512b929066ee847a92af255c4b24a3f89f212fc24d439387660e4a51ec5e116e928ee4b481f707660d3248ec96509521ffc37148cb92da100c2ca410f82d6232a086c10f021a0ab214ec29d123a0e2a02fc74d048a143202dc05b00be02fa51cc07f098a0aaa51bc1ed056e200251acb1901d22c5a190c321084527b617282e0808b0114015493d927a1fea015c02f005525664ae853d08ae25644f6851a92b325644ae4a3389561ac2518ca2f13da23ba4cfc303062614344cf88f289cb12fc27248ef92c218f44774a2f92c218f42b786e884cb18441328614945b1b741b94a2b849a17422a0c6b70a810c8619087e8944b0f9c1f24a2387360e22510c08b0715287e2ee85790899261e6688ce919f6261a50ec50d07461b243944a19876e1d2a506c40507c9282635b8338940b35cc4588981140736046c1858f1ace35b24ffcd6d1af9192e5f5864b17d90fce1f9841493fb338c310ccf71a1510fe4b0861314061852213c50d0dde1882066c427019a10fa4fdc4b5007610c24fbcc91194900f605d80b700be00f41c5429d92ca01b415d829c93e72e640b98b9a93e3340c1668d0493cf0e2c45e89e3806a055a4aacd5b1ad9078e4b286cf12aa078a4f0c485092d069e2148585034d277e5cc85ef173527765e18bca93b715e431a82730bad27660fe83a293a70c1c4e5c0dd01fa135a4e4c0e312bd07860f08636938b135c06e46899a061a2468241e183fe07843d249c18472080c3d242198af218dc13985d0840b180c10286b084270864109837093671d2c50d874c935f11ac3a549ad9732179c5cd49a992d235a42c7889f1ae236044c049a7989e077c62842f39a4e0bcc694435b989e1b3c628435986b60d624d2cbeb0caa2fb24d1c4d70171069e0d385d6933f0c4c183851308d6257a4c3c897116a226468f889b0962261a4cdc63b1335248623a895e86df18f4490429185220dbc4bc40f780de12ac05b40f396322c5c07980f7071526762b38372933719044bc499999f6343a4cbc3b30ced07ce0f987e6931f047c4bb498d8a1a0e8c4c4c6d50ea1261e44f8d51130226166af89839ae236024c0c8b30e5a162c3cc84850b2e125a1acc35912ed25fe31f83a292fb2f2c5ef48cf919e25aa4bdc723142a1c924bac4a3093525ce23a85de92e312a43d542418482185a4b7c63f097a18ca4adc95f10d6256a4b3c00106e5256e4af84c508ea14b228fc95d08ae1c8c4a681c913da147a228c45108410a0e2bc863d0c69095614182550c6914c629889f308e1168e39081c50e5113864b284e109be12a42d1495988ae14f428f495789be0e8c36387a692a725ac1cd866088730e6c21c495192ca1b3449386b0929f130424d468d92ba213c22d895d09561a3428c492b92ca0e8c26f84a90f4d0fd649583f512c921364b284a9109925360e481c50a350f0628983c08e9f1d3c153479592ca249c3ca494b8d02187204cc09901360dc24a4c3b7077a1d1a4a1c32f0ff525061b98913084124fe0c7818d116d24a631a86330af212ec28649218afa18d23e8c1f90fa20a9a0abc1511356055a48ec96503b60adc14f40fb876e0ecc3a340f981f603e44bb491b8b5610aa48cc4bb0a7614e248bc907085124562298420922716a42d38372922316ac1c4490982660dc23a7c07f00fa14b22e6c307012a0b821e1c5cd12d1072e3a3874b0632072a1e0c9690232103c1e0874f0e9607e41e1834c91f725942518927109b2594366884c8b2715f42c948f38746143436b875091e31bbc28688ef8ade184a43dc87910f60dca476c9650952185411c87a491d712ec474c63f11cf18dc50586328d7b1b0435e48d390f2) (q (ReplayFast.packedGroup 6 0x10f644e887117ca10f45fc887d181a220c24085a10d22223c6548899197e227c6698acf13011cde44e8736966322742404877913a21da597c89d0879117e44e845e900b22744024489913a1222596c3ef06792cae0fb858c9347257404289a2930f261c1c54a1987662862594c1eb0fcd2c9e15682ab062602f43a84b259ace25a45608d71096a22c46ad89811aae1a746c04b2390ce072a590c3ed08290f7626683dc963f02f40fa81ef059225a258ec95d006a209258dc9630b4e12ba324c7030c9126164b5839b071901861588061054d172610b83bd0b9122266488cab0e1a21fc669888919ce223c67d88991a1e227c558898513012c5643384ff107a20ba589c77719dd27765fc86f30efa2772588c9f10d12000c35b4b0f88de245232ac65512c12c362bd85e30bad2aae3838aaa96171a642ff83730afe18da584c4750d3e09123b4ccb10ed232ca583cbf717821c7a582c96b074224424adc95b0d4e257a514c70708e61d1a3f4c9690fd228a43f64aff907a1bf4336494b8be6258c34c8a5d1402252a57ecd67068a35a257dc6a70b0a18e257ccd791af623945734af792d6265c4da860c95eb042c19a442581060d52043c4250732021c19e4af3898214b22dfc85f0b7d264e039899295e319f434a866e8d6b32c435a8cb285db0bd417645678b06159a577c07d060e0a9a574c96d151e25841fa83ef141d155e2a885570b6d18c649786410c61227660b81af182905fe44e817f13762e3a0bfc17f174d26ee5cc8b9b13762e1a133ccc9198e099c3c3896495cf35e45328d7a922b13bc48a4ae59222258a571c5450a960e8a570c2e105d20b8c4bb4adf92c61a642d5842a899325741b88099099107c605e81f10e8d2b763818450902b19bc40a8482808b04d40224adb92ba0bbc01c80b489f701fc05e87d3061e0a9a27bc4f709f60dca56cc4a109352b4e4bc864115a3247c30a4acf99ce360467d8d711a1e2ac453b4acd96ea1c4c5d18ba513e62e1c2e24a7f818e29fa565c93500112b2613283a2958f24ec20187e88fdf1b0406387ee958b098c05082ae958711d444d49bf8c7e18f44cf48f19a1634343bb8cef1025226e353842890eb1a6c215487190ea21c45f58bed17c626fc5eb4047867205540a780470d6d1d3e204874e8d9f23c44b044b389661b3a245c4b31135118e231848a88b311645d3489d82fe2ea2367c6cf11392b063678d60892b166c6838d1c8927124c1ad8495193529262498c968d23124c64a459b8b362922258cd21096117a62dc89650d1217b42f486a2835f258434881af12b923b647689609573213c55c4aa7954e2582343c6830d0d1c2e4b1869f0e1501160498044957f243c33b4a31946225823e8c4110fa12af64a589628d2f1a5c4b148b98bfa128c45c46bd8f061af246cc87911b10e461db8390929f1e2c4a74a6586fa299255dc26103ae1bd23d2c7a512c912de2fb849d096e126a469c78311a51c4e4248712957312ac55a4ab788ae1c9a55ac6cd124e1eaa559c96b09b60e641c44ab19a3e12c2557c4750b9d0ea61d48414955315fc2fa8aa8955b1a640e54aab88e6072a554c56b0acd212e42583d48ce724943394aa78ad218f43f9460f92c2183c308441786120b8204bc097082e25724c8c95f01b6264406e48999132226a552c69d12d12a8e12e8a4b0c4a27cc5c34aa1907a25924c9c95f01b6264c2d24a9f9a162a765248d1b0b3503ae075853f12bd17fe30085ff06e52a6e010801f16322c5c07980eb12ba29044af4a998a7614e254bca9308aa20f45484a958b1e16dc4b449cf9962273c6594a938f0e098c4b24a9184c62592323c7030c8d2a3e4b6853713aa0f82546c867151711d43a5498990be2622544c95f10ce14b24fcc963085627e43374a878c66281e503863087eb0fd44b04a1189da127c2fb8a80817702ec4ae460f9422183a542cbd70efa2f7c5fa4a0592ba2bb45024a338e5a26163678984941f28cc4b245d58af6241c2e88a0f0ba92a0e3c4878b06e52a063c584c309351bce5fd86f317ae2f7a53fc841105929f65f5865517d9106e165841a830f060c0c389768cf301e433c4a7b8122024c1b84a6586c20dec4b4838b11c62992176c2ed12ed29e66878d811a3e35c42588a778d9e357a4e1c1f7100123de34288f70ce50a6e4e1829a94eb25a41da835294e71414281837294e325940ed8994934303544d080d694df02f440049c7855a271c155499592ca0a7c4ca829894db01f4156404180820362217c68309561462037c06f085d299e1d08a6694d7000c1c54a5f94be258a534c003058e0e2a533c039029d299600183a28dbf1b7c3f74a6390be177a530c4f3108a20b252eca5d12c5141e341850713921a1a2a1c95d08b6150a52fc6991051272627984ff1392257252ec69910611a1e4ae8687006a02e252dc10b02a51406340868702a100ce52b803301fa0e2a04bc0970a02257a52cc6bf1975168e39485a306520e8a4a7c4f9129d295e4af80e100ea036a52acb99173606040c4838a8d7701f4153453b8a761aea042c14f010a0542529c6fd108a20ba528c5870b0a0d3a238c47508e1293e07280e712ed28b6082838a87b725b41f783da940b033423f8a35160127ee4838521145a151a14ac965052a274414b498787a60e8a25ac4b514091c2e27384828827) (ReplayFast.packedGroup 6 0x2a742c84c318c4a1c7a617c3071586257a616cd031a0a27c44c34c2b992632924c3c7ff130d30a638f8b5c984f329467b8c2599762ebc6714c2397322e6c52a83d1177921b65ba843302fe2eb423f8acd17562f445b68c0d16621a44654886d10e22cbc43e88830b4233bc21e82f313e22efc6528a551922107459d4c2199de2f8c4ee8c0d16621a445ef8bf5110232a46048cbf08c62ea4648888d183f32941794c1d94f226024ecc9d912d1306e6ad8c1999ee2a7a60bcc0908c530563128bcd17bd28b615880611459215667d8897116a2264558889f14ee35c46c0872d10a9304e0f787e698232dd468588f113e22efc4038a550ee2121e243873698171ce45ae409d813a01e406a4c078962301644f8a771307260c4c04c0386f60df41c544798a1a11e25ffc4570e45286e26f898d0746143450d86c70df1287e34c8a1e97f709d44664b2599ca33dc4788b251a152ede03a89908ca7185430981af176d044e0c681128a2b194c28a43d787ae133403883348253257c03e89a1018604a452749e193c20dc24d0c95f01b22fec4d04bfd80fa26825fdc12f149d2b762328adc97ef0fd45028537020e138a5f9c4c11171149634f8525142610d2129c8050912201c1298c8883c318fc0f04bf18ee2201a5f7c6c10dbd2fa618d830d0c050bd617a841497cf1f7c3d24be19342257a5eec96d04d22d2a5edcbeb0c862fb2350c6a100112f6613882e70b992e2619e833907ea2e22269c27109a52f5618985128dc71b343714ad98c022b62505c4f312c51fae50587ea94d32e1c5344bd390ce20ca0d9c1b309f905860b080d4979312ac15ac92705692b662618ad894d329345344bc788e610825d0c4ab17412f164f8838b177f340c1638d0493b3276c38a832113b218b2534c625147a12023f5c17102ee1faa3cccc9d19261c346528ba914b2339c3cc44e59a0634144f88a690d11128625084e4977b179c2f783a28fd725a446a87eb07861b5c2be83a28f3333ec5d78d0f19c61e624bdc1a5038e174a23cc97b08ae11e2515c27314552e7e19389c1074528965cf83a287f70fec5124bbb900a201a313c8670c4d2ee668182c31a09145e22b81a50a2d238646e88e112f12ede085815488cf119c1b94bb589e2114c28c4bb3897e164a4f4c74d13d21d425b7c3f509aa0cfc19e46c58d8a283a5b3c8e307451d8e3b183a296ab1dec42f883287ef25b41f383f70ff52c962dc8cd88ec318fc31e899b0ec20e8a4f0c4cd0de91e6667b8ab11a1629dc54e8d711ab636046b688471afa162c37689e10b2f1e642cb4ad592da0f9c1fd83e095470f9c1f58976940b0fd4493833493531b6c2c6489d8be20ff2025c477009522265b38b548dd72b54502426784ce2dbc444459196de2c92256cb6f158226a2240cb6715aa2a8a218c26716ce2b54240435b84ce2b545b3889d095a0d6c21886eb0b22346221ec26716de10f225acb6f09690bce1338b6f05e5104e56a8b6708252ec65b789a893032dbc4c0480784ce201a221cb6715aa2274221488d84ce22322d0c2670b4104de56a81368923099c56a8b67113a124222fcad516ce117a402cad516ce201239ccad516ce1ce220fcad516ce107a24cc26716ce2b5444e8498949b2b54526448795aa2d9c2434a4b95aa2d9c52540cd95aa0332312cb670c4910765b38ad5083921be5b3886e80172d9c0058bbd17a9162e5b7858a8b2f2dbc2cb4baf84ce33425d6cb6717752eae5b38bb89753099c6694ba7909e117428c4ba1909e25425cfc6d711e627a43a6448d8ab6115c2464af588322bd25cec96d07ce0fe43fd4651867a0cfc3fd45158ca214542b84b9792da1fec4de8536972b0c9c5b44b93864e15ca5c8c5f90fc925fe31e897e971b01cc06b4b8b820e1e5a57ac6150c2e0fd457a4b89821618425c2c683108213cc2b9498f8672263c092c335024a0ce2091c96d07ce1fec091833c89132d9c1338ad508be201c5b8848890ab2dbc423885497072d2455e4b81800e25da5bfc4750d66072a3b2c76508c52df64338afe96f70e9c0a7447192be219c2384b79897e2d7a5bbc6b316452dce3668b4696e3273c64e4b6f96de25a46e2893b1b8d2dbe6e284111b8d21b65b38bbb10d92db65f286f296d712945b4860b89fa279426e45738c161f5428c81b30ae52da630885730c29044e0838112969b25943638b4c96cf2ebc2fc8bb096cb25ac1d088ce96c725b413884090ff9014e029838a96c329dc6b84b5f8e0a1c1c1b94909826a24225aec7670e6d2d6e0ee83ef06792d6648386d70e0e11cc3a64b578dae1d325aacad514aa2a6c5514ad78212054a12ecad512be2c0c51a825c88ff2b5423f8a0495ab2b5404b8ad6960f2f345ef8b0696a711d443587528c3320f4063861896a3219c3a94b4f8d2232a25a6c965109e12ac3714b4b87de0f6c4de87fa969317ec2fe83728f4725943718a270f4511fe23f80cd14822c0a5a3c965107a180a5a2c1350266138a59cc0751671261e16387f9130d2d0e23b80dc968300ec01c8726963b25740718b1c8d77103c35d4b3f92c61a0c3f24b3d817a1d3259dc46317ea302259cc2cd00c92cde1318b32966b2a746ad49d1854e27441544b338a3a28dc156807507152b263c08ac8959f041c19a459b822e040a240c89d0b361bac1ad84310b223472231c89d08c5)))) (q (q (ReplayFast.packedGroup 6 0x25e264fc95d109e114c2174bc992c217ec3418bc89937033423f8b0315da3266341870a992f0fb41474c95819a1712647cca9191b32fc5d54c8b89c61102628cca9197e22344478c5081f32c6407c8b1698af26046858c571b0131466528bab188e33ec6284c8792c22f043be8c28990b32245c94c83975a33ea607c1c1181d1e5605f80b9104a01bc3ca4c8190be2bfa63cc07901b931d64b489390dc21fa226cc08509b1215615682af12760fa605e87e885272eb442a428f92ba0a3c14983e9149e02ea0c0c40319de2dd459288070ee22d7420f8b99173606040c381891a1633dc6718b3719b1303e4698a72975333f46874185973206145cd4b938e821afc6234b69879e29ca5a3cb4908ae2da2297c0e101ca038c2974ad9907a2d1c43bc9ef0f4d05f60be81c28fdf13ac56c4317862e2e62302cb99177a2e6a0a4c9650c0a2e4a0a3c70102921fba09cc139028d124e43b8492965f2cbc249487d90ee21f22c5cb2f10f9123e2c5848e890b162c242488d975222325d6cba919d12eae5d48ce688b311645d6417f82fe2eb2598cc0f16612e965d28baa8823104449d89688ae718142b946ab8d5635e243acc7512d9194e43a89628c4f2114313443f887e194a5c2cb8512b92c9e4e38b26989f31e44b14c09981225925dacc4f12c50cf619e8964813b02744af45258a4a258a5d3cbb512b92d2e5d3895c961f2d2c4b649978b522c3a347c99712d517262e4896a84471c2411141918bf20642339c68f0ce530f661e8962947f1e1451f4ba197422592305c60b12b9252e4a58962964b2c944d34b0d806a038c0b7803f00b9237e33e8570822b045408f833890af1acc2864695907a215a1bbc0e501ce293c4c78aa306ee0cda300c95f149e29122c4c60109861a642c4404192be038c02042138d2a2c320f4c95f061202540c7818d04260dc43f3824703d211964c780d888a3237c206424d88ca1142120c24d048123864708d7a98ff2574427842f08a62d2263ec1e90fcd31ee18980d4856b0ad44b04975898625d261bcc371af1214e46e8d7a8ce7214c3394b8d92be03ac5c64c659802305a499c9390d323192350c9330d4131e634c85f3085531de5fa87648d5735ec2db855711ba1aaa638c00518e110be217895c98eb0fbc1358b9698e70fd419b4c7191c60dfa637c3ef151d31b63ad846d0ea5260e44f898298d325b41f78b9718d20cd2635c6250e3131a6083826a98672ac46194c67927213143538c658b0a18ba310c6210961318e0b3816501852e065dc8b810d450c7e18f8323131705544c58152959b2b345d54baf997a2eba19fc341067e20040018ac90d8e1fe43d54c3d89ce1a6c627435986b230f2297c0e7154614ba121c77d17e908f603f8064846b33bc5ba82f3194a1d042218c9d19122e645cd89ad048608f401c83a7030208d460e82ef19b114666858518988b14345464c3d95460cda4ebcba113ae2ae260dcb1901da2c5a223c625088e2e6a4d5cb19162e31140794343861e312a081c103020e0d0c19c433d8d8e1fe45a34147828e30f212cccef09ca09646878cbb15622ebc53b8ce3183612d219bc33d13560cda59acb35096920e641c8859106900ce4af807d148211dc0194c0989521ffc3d249fd87ea0fbc3584463910616845eb8be30efa2fe46ab8d6712d233bc5e58a85181e2cc43488ca9197e2ea46738cfb112e22646108c091af235ec23188e506fa32442728ca51a1e32ec55889fc80670a9c01980bd07a614343a64415874a0fac17481ad0829263e07280e7131e135a43ac4f710e92ede4af89611af235ec1ba88e506f20dec1be8a4f176e26440d7898b00ea2b9c45e863f14b6185a45cc4bf1171318636387550e4d317e1fa83ef17293176475836f0745316e49d8bfc989b1afc6104ad395a625825fec96d04e21ff20e3c1c7034a17423b3cca51a1e32ec5588c4c888f2dd422347378ece1cda37bcd791af616dc1be837b0ded29065fe895e825b2bac4ae8b7512be2c045208480822704b40894c59860e29b20fcc96d04e223220b8c17902e205dc0fc4c4d896627f62c88baf13fa2a72458c37b067902de02a80b68ed32b046b8476798621d9a3b1c763100e1da2444caeb16ea3134312800511111da66b38cef164a204c258859114ee12546b889f111622b9c6c089808ec732c465987690ec5315e6b88519896229da0d9c1b30a31263e084898e94b329645d74c55994a311a133c69104cd30ee1838c3a98a7340c68282c38586307e165897696f7327435f8c1e945b00e45bd44478c4a12042238b98867f0d0419f835f145931466878ce3156233dc2598a9f095930366068b30989f17cc3418674930f0b344c34a1588060dc42668a1497472e8c5d54c4d95d625745ba8625090226b43874c4b84ee30ea624c075059a0aa218bc317173528fe2518a3e988f32ec5d74c4587a62b8a5a1cac3185e1a642c2895f0c5a245c04a8a4f00fe2d0a5dbc95f13ce135c5db4c43907a29cc22a46eb8b8a1892250c0cd0dd612845814c4198121a442318266987f00ec01c8720987b13b453f4a3f8bee28fa0c3cd031a0a2f1416582c3030d30ee03c82a688f3213c23c4c399812118c6484c37980635ea46bc57d11ae15bc31e859c983b33bc12c84e5197e223c5d4889919ce227c67d8c1c986b18945e64c338966) (q (ReplayFast.packedGroup 6 0x8c4147896b107a0fa44b18aff10ce257c03e831312c22544037804d026a04cc345404d84620fa44b18aff10ce257c147831300fa01340498091142a06342cd404d92d60ecc11883e9107a258c57f886712be25844a88ba1076e249c147806f00fa101418986cd15b2193447d85f507a6135c06c80bb01b611dc2168245122600043ce8027045e088c113804d009617cc35c8a2e8f3b25ac1c4839a8cf30ecc37e83b70a1a19e440a468b899a2854033c18f00cd0d2632684e51a1e2ac453b88a7130236046b88d6906923124535868a8d7306bc52345f592d60ecc11883e9107a1bf44b18aff10ce257c4b08951076e249c147807d080a0c4c3668ad90c9a21342868b410cf209dc2fa838309b206b44af807d07561ae40c6859a8d7313340138a411342066456a45f587121ae42fa46798a1a219c4af83130dfa13b435d833d017a0e8c1f6c46d0e990a3e4b0892712d60ecc37e883d0d9a0edc42f896312e2275c33c896b07660fa41188963076e217c37e86cd107a2584493897113ae32041d883ab012a1e7413485f3172e0fb4174828e8f3b08c41f4896b12c6320404a885f12c21bf43668ad9047a1ee41388bfb01f6232423b8135005519e64af8bf308ea2c2407d84f18db6244a174c4ab0d06099211ec2dd127e1102118c96b076e258411889630cf225844b185f30d32249c41e896b076e0ecc37e88b912d60edc3668961124e258c34c85f307661f2c201823104e21bf41d883ab07d220f404a8307047a0b9451b89ed070a0e0c4fa82b90f3a0af44778a6f05d225842f989270f1e1a0c64b87fa85d31b3c5a0858d0e9a206440b846d117e0e8c27889a2847b08c44b583b70d9a258449389630d3217cc1d987cb060e100c13886fd07620eac1f48ad9109a08f409a89b502660e145728bfb0b9a0dc4174807918760ab405e82cb00be293c23b847518f108f641e896112a201bc493884d0d9a2b645d0823112d60edc4b186990be60ecc3e5830707d2025413886fd14320b5c05d80e310aa08f42864855812a25844938b4101ee32f440a81af1032215250cc389073522e64af84ff08ea219c54686b3155a20dc286865f145d19e64b481c111720edc50c82710d9a20f449389690b0a070418388d9196619e447d48b992be22e423788d306e528664b48585127224cc3e987e88573249c36687ab157201bc64b80bb05420ae452749f5835a2c8211ec5790479215640b8674902b0ecc50c858d08da2fa41d1423d8eb61bbc4c3823d0c6d1f2e37e883d10be27d424bc5790c7a328a118c96b076e20f44b0823112c6125c4b481c10b0a249c36687cb04c6236457f8cb3062619e23e5c961046225a44b181c112d60edc47d88d9196519e625180630f5601fc15e8854892f125c3e5866c868f133433c423192c20fa44b583b7102a08c41a4834711b2258c0e08aff19020c4c65988fb00c601fc4e84a6d8ae2163240ac3b30dfa249c36683b7026a26d4099838515ca258c34c85f315fe320440a831310ce06bc341895f080613345fd837114f601e46258065017a1ff43fd8055051a291c56c884d130e11b402f423192d60ecc64e83b1075625845eb8b7508662f041f48b87171e258c57f8d8910ce2c0c06685c5174a2f2c542839b071208c4131840307c508c635f877d16ea10cc0bf8bcf17c62fe400588731662124c4418aff10ce257c51a8b03190233bc41e86cd19b22e8456c89510b42104c037871f0eca29246548cbf175633ec44b8231191202d40d581ad18022d746498a6d1a062ee460f4a6d99b2345c6d98c5084632e845768cd915fe219c4af8a351606320467786bf1a2e1df45c38c91194a311c67188b519ee2ac460884b3153a36cc25640b5846208bc05a49f593ae25c63ef897093af14344c6846d136511be34c85a908de10a24cec913133921a64a38869159522764fa86368f7711b427047b7826a0e2230fc9130c910fa64ae883d12c613cc4b0842f08ae2ae464f86830956249c1f4896b076e17cc564861506360d2c27889690b0a15843f6887b0c3e018a278cab906520c6c2f984f307661bf42c68817167d125e38184f112d10fa64b186fd12c220f4336895d09e6327c4eb8ba1062625ac1db85bf04c60fa44ae842f08ae1f5424b43e992d207042c288d906e6018c03f82af07d20ab2324c585034e175c2f183a28beb0e74394456b92d2137c3db87bb1971142e2088ac7017a18b403f82ae89e3162443d89690e02162432486990b0a24e4489889c89db102453642b58956249c41e86cd09e213b41b9856b0bea0ad4309850b0dde1c9a1f4c41107d12f4e2748bd282a305744898cbb02a133162f9897f0c2d32de370885f038232da661c719048532f651788ef035e01bc05a4cb3922632cc1b94cbb835e32ba65cc57b0fd113d60c684f4996f28a41b94cb5831e13d2659c4730d3210a263cc95f012231e23e5c969126624e42c287cb0fd11ae61d083890d7204d426688cd06e10a1e2f9897f0c350a061408287055922760d389d88fd717cc564860f083205c452d87611336221444e44978d0612ac49385f3172a098c4654485890a125a0b8c9690fd605c2658c57b0fd932be4b185f30d32120a656c4cd119a23225bcc95f16f22a22653c56f0a2a1ba2651c63713ea0a0a650cc91150a305a571cb1915c62c5a2f1c5e30bca) (ReplayFast.packedGroup 6 0x25842f9883d076e232c0234171880601341cd89610be620f4138897304e20ec41d5804d073625842f98699076e10541138175050618f42bc863700fe1e041d986fd076e219c23a80fb02e20b643e8478192be02541bb830701ba11dc12282571222184c16b8780844f013420a827107661bf420183b107560e6c4b085f30d3220f41db82cd06ee089c1db869907660b3413886fd107a25841c282d705b20b7c3c08403009a0e6c33383b312c217cc1db8047165a2ccc343833e844f025418388cd122227b442b84a9044e206440b842a92e7257446c84ab0d06257c5c48307067d215e1cd866712c2011c19387a5026a04cc59c837110ae01e460480648f0301bc25580ba808f199c19387a51672215c11c87810c2606bc085804690af14341d1800308da0e2c3a682c714dd0b3637e895f09fe219c546847510ad08ee204896112ba1a0c25585f317122bd4427896911b21844132895f02161eb4161833507de27f43d288ed02921b04166840b14ca160411d856089d7258431f863d0d32257434184ab109e183c085833507de27f419381490d820e8c2758913034d25661fa8b9688cb01f407e89e90e9a00cc23b812f08c924565848911043e08840fc48ef8d3217cc24b43e98ad614341f448df8e120e2246cc96112ba12ac42785f30d06139c30889590faa042c62f833491732f140c389e2910b0fd432847ab99123102161c2710f55043e6818d0513e22efc16181ab021e279a42ac4bf0a5920de4358972902b1b8443582c88fd71df43b246b388ea1aca3e5c69f0b4e244c27b8af289e321ac23a87cb17e613c42a347cb8d3e21ac23a81ca8f7711cc48a47b992120e223d6c0bd0dc22bba3d5c30709d917364b789d68ad712a45f343e9936620f43dd4231840a168c30142278a1a20520b8caad12220e6a026c22712d601340b8823104e215ac10f8221119108c64b18aff0626219c4af81b502ce29020b8c961124e089c4b5804d077a1bf41da8969107a1b341db823112c617cc2e683bd07d20edc41e83b50dfa1b344b4892712c605c42f9827107760ebc09880950ad60e0c16b87ab0be6249c41e884d095218fc64b89f5156a10fc3fd81ff02b6056449d83f90c66293c34d80c28f571eac27f88670d3620dc43489450f5a1d6c3aa850d18ba28bc49788de8f5b2d042898cbd08d623ca3d5c09504e210545ce8a4f18c517364af84ff10ce1a6c41b88eb10d225142b582d705be14244778a2f06de06bc33e892f0b9a03da3cec8670d3619ae47585088c4713fc31145cd8ae22d02284c50d0a1223ca0b8c5f3124e1b3425586831462183c2b184790a1a2214393817108ae2b222b5c13107120e6a284c46b0a2508c64b583b7009a0ef41da8961046233bc3be8b75086605fc0058bd710e6249c1138d8912d2236435f8c9d13e604c468b8bc1179e2f8c5fc896315fe36cc433895f160628d4066871317462f2c5428b310926220c2848aed09021c7c3b28a49195232fc446856b070615f46008b5d192632946238bad19f6225c45a8ab10966164454e8b25100e1dc4644803902ba05442808a5b0946183a2becc0f12d115ae09883890735142657f886510b217cc49386fd026220f436687e309561a0c51889450c2a158c307850d13360e6c0858b4111ea23441fe817302a50ad668584b0844f25744b084ab124e089c4b5804d076a25a446c86fd107a0edc1f482b512c61a0c2f9842f0ac609943078457074611e444281708463249c37e8969107a1b3442f86e112e208c21f4c20f16c908c663a87510afa1432113c95d12d601341da8969026220f41db8961124e12ac4b184f315fe1f8c34187d5085e2d2c42c8865128a1ab422b839b0fd5026e01487ac809b20f44b583b707d208c4026896912c2249c11389630ad625ac1f48231044e27342e68269060627b404d8509119117364b5896107d208c4113883d12a209c403789530dea04d4099809906e2063c357456b8dfa303c2e6866b12d22364493883d0d9a32dc42f84a300c6177c3d5846d0ad519ae1f2895f0d3e2a3443384750eb61acc47988370cb615bc515865f0cd61ba22e6c8d90dfa070447d884d12260dcc65b8add08e61e742048271161209144af842d012a0c1c01943e5881209a417283070b9a13b449f83e48cb7257c34f886716ed0f9614683e48beb025420b422792c225ac0268969046220f41db85f50dfa236411389630cda0704621831310ce10244af865b04c613b414687fa8cb725a460781c111b2249c47d884d12260dcc2398add0f3a15bc12285d50cb6199413986168f3b14345ac83a28beb25ac1188953026a04cc26686f511910ae643382c8851f292465442819a1a12c2113cc8112c5013611883e9107a25ac1db83b30dfa2584493828f12c601342f9822705020b9413883070b9a13b449f828d14190a064af84ff0d3e2a3423a8867106e1d543ad86b30396251c4a283a30cbe329a113c83d0dfa258c13885f3124e10141d883ab0d9a0edc5d08ad912a22134037867902da0f4c2b7822704e20254183807d09da03f4165898709ae291c05d81ab05ae2b82113c95f09fe1a7c23a8867161220dc515865f0dd101364b5883d07d208c44b1828f12c210141d883ab15fe0c4c433895f00fa0134131828113a213b40fa828d057a0f940c68a7b057206b41cf8b20809b))) (q (q (ReplayFast.packedGroup 6 0x2c4388b31092636cc6c48cef0d7e2bfc1898867160603342e286250e3e1d94524888103c209d413b8263121233644a985a1193a32a41798ca5192630045ae41e19b66362467783e3054e336412485a1193a32a41798ca5192630045ae4193891633dc44f8c56832302544e241819af6359c4b48cef170e36cc1f182f3082232943f68c930dae18142434171809a0e6c4b083b7005a25a402386990b0a20f42f981e1030212ac57686b519b2345c0a48d8917ae2f0457f88671b66257c5818a3508261c7c0c88bc117ae2bb435a8a3508261c7c4e68c9d180205c20c8c9110b9e30043a28c9d02e106062c289610be61a6441e83270d620e8c36081a71222169c3848a730cda20b4236885910ca251432f85d115ea17b44cd41719aae25843be8b75086605fc5e08bcf17ae2f8c5fc8b87171e11fc2e28ba517962a145988765149232a465f8bab001621c424988810b4233bc67d88971132359c2318b5d1912324c652823504b2007c5734047809a0edc1cd802d12d20524138802d12d201341cd8961082a011c183809502e20b941f789ed066e0cd410f8221023e0424083837100f201ac150825f07c60a9401a80e3024e03040d58ac482e301344b0802d12d2011c2c285f30d321df45eb883d16ea10cc5c38b8f17820edc6ab81e102e201bc2558aed08fe17145d28bcb150a2dd4219817f179e2f8c5fc800b10e22cc42498aed0d6a336451a83071b1225a42c28d670d3233bc41e8b8707360edc37e850d1b6606045ba843302fe2f3c5f18bf9001621c4598849315da025451a8cef170e0edc10789cd05ae322464e8a8d01761a444418b0301c232a42d0841315ce32fc38f8bab0eca33ec6488897194a311c67188b519ee122c6088c06830324445ec8ac3034e32246008b030d120e8c3488c17082600143638be9067a2204648871f0c0616843868b5d0696223c5d58b930fda33ec45a893b09160ab43b1807514aa117a0b8c5850d320e6c19386b107461b040d389130b5624441e288b7020e11b419a8063067105264b085f312ba13ac081c4ab0d062bd2031c5d10bde0c7a023c5850be61a6441e839b076e257c16684ff10d223ac4e6866115ca0c0c37a891b0266175c0d38483104e251404c83a30cfa27b417086c705ce180c11887f70fe20d9c4bc402d809a0e6c4b0877d16ea10cc0bf8bc1179e2f5c5f18bf9170e2e3c00588710766199c64e86bf008e0fd45b78a05110a0cdc6d983d70216041c138826315fa0d841ae813515fe33641898867160603342e28ba517962a145988493110616840318d031a0a13945e287f902da18f42bc802d198a16742f3850080c70e6c4b0877d16ea10cc0bf8bc1179e2f5c5f18bf9001621c45c38b8f160603342e28ba517962a14598849304c633641388d1707ae04d413b858f19de355c4478899113e018c4af826319b209c468b82770b1e0ec41d989610efa2f5c6778bc11aae01446008191182e064c52481bd0f322d7438f8625030a29540dd8a5680c7222438f8d8915660522023c6fd07620eac026839b12c217cc34c883d076e05c457f831310ce257c0238263020614bc028806302da05e431e85790c6e01fc06e8477048a095c662865d0cbe20b2031c04d1aae05c468b83b30d7e32741cd89610efa2dd4219817f17822f3c5eb8be317f2002c4388b87171e2bfc4338b03019a17145d28bcb150a2cc42498883008e098c66c85a119de199c272888f113209d413b890912be0ec41d58a350a5e0144031806f0956104c05d871f0eca29246548cbf175633ec6878ab114ee0e241d986bf193a355c1178d89191232446528c4719c633dc6858a9d1ab636cc25a4063808e098c41e86b10d8205c41d9804d073625846d987a51aae345c35f8c9d0efa2dd4219817f17822f3c5eb8be317f2002c4388b87171e2bfc4338b03019a17145d28bcb150a2cc4249888319b21684677866709ca223c44c895f10ca21641898403076e36240318cfb175632fc6548a491802305a031cd5709ca343c5588a77064e163c2f9869917620d241a2858500fe2e240f080630c621a1430f41498eca3224133410392c217cc4ae84ab0d0613cc307814915e9014613a827712120e6c0498a7b07ae040a023c3b302e22bfc433895f0626100c1d883ab009a0e6c4b085f30d3220f4113895d0a5e011c0b681790c7a15e431b807f054e0d040fa8337165a0ce41f5810b020e184c6628a7b00de06bc05d80dd087602fc523810d005e0bdc028804a808f01341cd83b312c205c457f886712be0c4c37e840307620eac1db852f05f60ecc0b88aff10ce257c51a804d0736199c27286bf193a25843be8b75086605fc5e08bcf17ae2f8c5fc800b10e22e1c5c78b03019a17145d28bcb150a2cc424988831a2e33bc6ab8385008e12ac209871f0eca29246548cbf111a223c44c8181119633620c0caed1b122bfc433895f16060c4c35f89610efa33bc5d58cfb009a355c68b839b0cce13946878ab114ee28d41d98c9d07622f046008b5d1b66194464984b507d632946ad8c4704b22a74644818085f7233417d84a90a1a0cfc4af8c79189611dc59e433f92120e2217dc3b315fe219c4af83130dfa100c02689610be620f41db88cb10ad014602882fa844f25842f984ab0d060cfc5c4404787662bfc433895f06261bf4201804d0736) (ReplayFast.packedGroup 6 0x242406084cd07620eac1cd83b700a214bc06d80d902e210b423b8911048904564b0895d09e6018c50786c118fd04361cd89610be6018c4ae83d302ea10241db83b307560ec437e810d073613d411e87b71959043657f831310ce257c03e852f09da1aec07e834103ea0cdc19c83eb0216041c53d803301b210b40d8847714562a8c16086e9021a1a1c1c5406385d22582023c02d081233bc41e8b7508662e1c5c7817f009a0e6c5e08bcf12c20edc6ab800b008e0fd4492891f140a256426a83371b660424083827104ea09dc13183d715fa139468b890919b23004031802d009a0e6c4b08047180225641318cd904ea09dc48482711a2e281408484e507ea0cdc57e81071b6633bc5ba8433170e2e3c0bf800b17822f3c43883b71aae0ecc2c7804f15fe219c58180cd0b8a2e945e58be50de63034249811510ce0c4c1d8839b12c2256413a827712120fd419b811f081213541eb852f02e20e2208ac8890e32362455982430f55018e4b48d8912a60e245598c9d009e009c0148c890d7e2bfc03e831310ce037406a8b03032a03345f585c5174a2f2c21e8d7b06f6237426b864f12ba157450587d4808f00b441e804d12c2011c0c88263024a0134023802d032209d413b890912a609c457f886706260edc027807d07360e243848263081233bc41e8961037e17ec2fe811500c6302410282a90d8202f45a48a73122611cc21087110e9906fe01683b7009a011c0c8827504ee24244a9804f180228d41388aff10ce2c0c18986bf193a345c1318d891ace33bc41e8b871aae36cc0df8bc116ea10cc5c780cd0b8a2e945e58cd912c20e6c0a583d102ee12a44e088ed14fa184c0d786830216299c32c8aed191230dc43641bf8d32018a092c95d141612ac3418a0f193e10bc3ea83270d822d1a08ac6650cc61152031cdb3073609d413b890907121c244a9896908120edc2868115025e290423b80270e9a0dc41eb86d7020e2e2c1f083a30672161c031411584c6336413a82771212254c64e86bf16ea10cc0bf839b17822f3c5c38b8f160603342e28ba517962f94379800b10e230046068493110616841c482711a2e36246b38d57044e0e6c1db800f020e063419a8339022a04943cb83eb078e020c52783cb079208a41c08223045608bc51681ab12ee0c7415f82c1037d089e2668ab3005e05c464480e301c21a4461b8ca9197e2eac67d88971132227c4c08d811ae229dc5588d0f177e13944c781ad010906fe532837e83230e6c1db8191073606fc33086f5026a23220dfc96908120e6c4b083b7009e1bf411d830705861eb420a809507ca302428684648323064433086f5026a23220c8c40912c2013c57f807d06260ab415380bd161e1bf419e8c090746060628683ec808f00b4026839b12c20edc1d983ab0762013c023827104ea09dc1318aff12120c4c43380c1099a060441e852f12ba282c255842f0faa0c9c22b8554830305c41c44047876e0ecc027883d03020c1c35d80470585060657f831309da011c35d4171804e00a406c40c1831a166a027c95f0d3e0b32023c341165a302433c402d809a0e6c5e089610d3217cc01689690b0a011c1fa8925123e281419b810b0212041c027816d02f20a0c31e88e5198a24ec378859d0cfa09c42f2864f15fd013e4f7804f07ea2a3c4b485850be61a641388b9d0ff6049c208862f0e2a01fc0fe8609009600c2027cd171b6624946c4877d16ea10cc0bf8bcf17ae2f8c5fc8b87171e002c43886bf15fe0c4c433885910ca2c0c06685c5174a2f2c5428b310926013c13a827704c624245598cd912a6322464e8c0108c5013e08f83f512d216142f98699076e2e743fd8127082218bc38a807f0c12266c02588dd078e1fb41e480bd07020abc082837e808f00b46b38969009a0e6c4b0877d16ea10cc5e08bd70be61a645c38b8f076e355c0a4804702da05d44d682830b262a545d1893b00fe2f2c542822712c21df45e08db312760edc13883e319b209c40ba816d152a26b46c4869907362dd435f86fd009e16ac4888953086605fc5e78be317f2002c4388b310926327444185a104e233bc5c3820f05b232241538691180202f46548c17197e32445d58ca519f6311c44b8ce3116a33dc245889f130236046b88a77096223c4403877116ba1c7c31285c5019a0ae4581404f87a62b0c617824512be03f423b8190808f011c1318170808f011c02683b7073600b44b481491b122dd46ab817107de0cdc19a810b12d2161434c83b715fe013c64e89cd0e8a24442e7404f92c21df4219817f17822f3c5eb8be317f2002c4388b87171e2bfc4338b03019a17145d28bcb150a2cc4249895f146a1afc68b89690b0a17cc34c8883009e01bc25484ab15da104c1f1871f08221d943178715149201fc3218ca9197e22340c08a6501c20aec047404f8d7e25843be843302fe2f045e78be317f2002c4388b310926220c57f88671606345c4b485850be6184c308863f0c8218ec34186850c9e2bb420988dd0e3e1d945248ca9197e22340c0404b8be61a641cd89cd122219bc5008cae806325a41db86fd133e143408f8699059a0f1c54683cb07920f340278381037e08c41cd8415012a293c5a1860101ba24440dd8027009600c416b88b703560154060423192ba14d422b8c710745089e68b8b75086605fc5e78be317f2)) (q (ReplayFast.packedGroup 6 0xc4c4d984771272257442784ab0c7a18fc08f87cf013a10b431780eb0dc225742558939109e18bc319896f114a1bbc50d85170e9903ae2c186e717de119c4bf4051809a00cc092802d077a0e6c4b085f312ba12ac3418af50dde18ec31f86410c7a1afc64e8b75086605fc5e08bcf13e62bac23f871317462f2c5f286f3001621c45428b310926220c42783b5119e1c246c48d6712d2355c67780511a2e19b453084f30a6a216443289450faa115c6d989790d560e8c62f868911b61b1c36b83350df2042c307879b19b216844478899113e26046c08d7114ee2ac46878cfb175632fc6548a491802305a028c3b7077a0ed44b4870912ba213c1cd896109561a0c2f98af50c7a18fc377811f12be04c410f89bf116e027c03c899109e614d43ea8b4b08ae03b407580510edd04961cd89610be62574255868315ea213c1e78107066a28141f789fd064e183c360840b0ae5047e4ae856508ae289208ac95f012a0c1c20a83bb075e04c41cd895f06ee264403c88b7020e0cd419c831f02b605640614033805a0ef435f804d07360ed446787091b12359c4b48c9d13e62dd4219817f00162f045e7887112c2355c0b2816712c600cc0b38165076a25a41de83bb075e0e6c4b08c81106e10544af809506ee169403f89330226049a019ccef022a098c1388cd91a2e2bfc019831310ce1c4c5208be112be2e8c5eb807f054601d45e585850d3217cc5f185930c6e340c3798a851b6618fc5988ae70926220c2d0888f1132227c4c08d811ae229dc5588d0f19f62eac65f8ca91492300460b4115805a0e6c467816512c6059c0b1815d026225842f981150226256408f840912c2087c49f88b7013201ec35781a100de049208fcaff0626219c5204115809a0edc01683bd076a36241cd88cf02ba05940b3869912c217cc3be8b75086605fc5e08bcf17ae2f8c5fc89690b0a1afc3848d67193a0eec1d789f30262002c4388d57180230342498115076a25a4066807309422c0c2e0891310ce1b744a441158e262e8c5e58a85182e052435f8c9d073625843be8b75086605fc5e08bcf17ae2f8c5fc800b10e2124c44186990be633bc38481311aae083c16c82df082a32243488ca9197e223408f89611af235ec5db88e50229047e087888f192232946238bad19f6343c245889f19de355c6d9811f05b20e6c4b085f30e120fbc1f183350822041c38a88b70dde2a3404e411f9302336408f41499a2e2bfc189886712be2f8403f807500f2164c31786371b6624ec31f87fb15ce0c7c61083391912041c559412780ee22da092c643087d047e6c08ce31ae233dc28c411590ce19aa086c9630d0613cc65740fd913e338c4c08cfd14f101ce64d896280a3042419c808b02a5011e0c7818d156500ce066847f16062bb44208bd2805b00b44b14031867a30241d1402d806200b41cd8c8105ba2d141c44031809a00b40188959008e00cc5878114806701340168033008e0f4c018839b076e320403989cd0cc22444584805080e725a442f8c81073620dc2ef895f08ee02540398389026a0c1c46480d90fce07ac26b4073843e08840fc4047809a0edc4b0802d00622564019804712d101464af8309073610541dc83ad06ee025409a89cd03d203641fd824715c21f9c0d8890900ee2912023c83d0dfa320442f86e118da2f7427040338062256420280330096018c4ae8031080a012c1d98c81076e1bf41cd8961006200cc0ba84f107620eac42f895900c6011c1c4805108ee03ec05e87e7196a2422028c95f012a10541cd852f12c2036416a82fd01760d6403781ab0362099405c85a50d0e05040398a08809717e43fe4047847a3202019c3b319021bf44b08959076e2f741f44031873600c464082dd168a0e22018c39b12c217cc34c88ef006625a4499893900fe12f438a804707ea27bc5028609066e1fec29b81230212041c025812700623202023c39b12c217cc4778699006625a41db81490be625a449984bd11de1f3c49c839b076e1bf464089d7082a2e741d683b9139a2b945a14033876e0ecc44286fd10be0fa44eb83ef127a25ba016c83d16ea10cc5c38b8f02fe01341cd8bc1179e25846ab800b19de00b4204804702da05d41e989ad134a2a545d18bcb00660fd4502895909aa0cdc6d9810704e209d413b826307ae2bf468b890919b230046c4838912a62acc384802700523274644866d0d7e10f41898867177e2f1406c895f01da135c4e487d4806701341cd8b75008e25840168cef107a00cc138827504ee098c484811500a2359c6c4838912a61c2464e866d10ce257c5818a35180217cc219817f17822f3c5c38b8f135a2e8c5e58be50de6303406685c50c4a1c644b08243182e2924654826319b21afc00588710926220c2d082711a2e05b40ba8a95134a355c0318aed083e2d746498ca51b660bca019c047005a01346ab810d023e0e6c20489610be6018c4ae83d302ea0edc37e891512be01f41838aef012a03f4124803309ae10b406c8477048a244410f822103f1047e68b8d6716ea10cc0bf8bc1179e2e1c5c789ad17462f2c5f286f3001621c44b085f300c62bb423f85c50c4a1c641218b31092625740b68175152a269420486bf15fe0c4c433895f160601f451a82a71802107c1248c17193a292444181e080a309c457f831310ce257c03e827504ee) (ReplayFast.packedGroup 6 0x1e0c489842908ee25b43c38953173a1bd44848ac303f100de0bd811f12d2242c4b1802d12c21df45eb8b75086605fc5e08bcf17c62fe40058873170e2e3c4b487850f06244c5618b03019a17145d28bcb150a2cc42498cb30382355c0ca8c9d074236242c286990bae069c6d9877b19de359c6008231021a050c60b8d1712ba2bb45248a35149632a40a4887f19261c3444680370dfa2dec0c88d7b101a22840b141918d7e32fc64e8b7b194a35ec4508190806f25843be8bd716ea10cc0bf8bc1179e2f8c5fc8b31182e2924005887309263274654887f0e1a22342b3810b006e1bdc5bd41f992be0c3c63c80e701ca293c55182f482f700b408f89691216258c6008b8716ea1e143c1891312c201cc2e286990462345c0fc8c890efa2f5c219817f17822f3c5f18bf9181a1a445c78ba517962a1460b8c910e1a002c439887d195621fc446810d15da25746c4842908ee069c6d9877b144e1e1c6b3823d061e28d412286f5046a25844b481c10d9a21ec323817b047508d66ab89531212273c5618c791606038c20986f7029208d2122c96912161a640d3858513b224ec4e6896d07360e2437a890904920d0a11ec7850f06244c561895e8477221c39041f9991225843be8bd716ea10cc0bf8bc1179e2f8c5fc8c0d0d222e1c5c78ba517962a1460b8c910e1a002c439887d195621fc4468d891b661e143c1877b19de25a465981c11aae07e2118c823104210aa0fccc89187207e20c8c1a70b0a18b431a89db03fa16dc35a8190830f18b40c3863483f31afc65f8c9d194a311c5d68cfb112e22d42458c891ace25a45588b7b0b2235e46bd8a9d11c60dec5928c2303f2089e64e86bf17e1058e2c2862d0c6a0dbc0fe86ef02c5061e0fe8186823f258c08f85f312c108163af8760832b1a644af84ff08ea1b4c5bc865a82871a640d78cbb140219ba08fc11f076625aa08fc02d0ef6258c0168699121e047c4af87830f0a0b344898b08823f08c44b1896d032a0e9c333802d16ea25ac6c48c0107620eac2018bc112c21afc3c38699121e10cc5c38b8f0f061e144898db30ff6232c1fb8073021a0fac66c85c512ba2bb407c8ba517962a1460b8205044e32744b0877d17ae10cc0bf8bc1179e2f8c5fc8c0d149232a465f8bab001621cc24988830b4233bc67d88971aae2264489858f0d32243c5c381430afe149c23a8b031496047c0a48d6915fa324c19c8ca5021609644ce88bb13b508163c18785122629cc063844f0e3a0812118c6bf0d9a0654016896d12c625843be8bd716ea10cc0bf8bc1179e2f8c5fc8c01181a36244b58403193a1e1c34c890f170e2e3c3c1878512261fec039810d040a17144ae8aed018e2e9451a857f03822f2c2938a8508da11d460b8b031492292c0a48c93044e32946238cef195232fc5d68cfb116a2dd4219817f179e2f8c5fc800b10e630342498883111a225c6d98b87156212cc2568a9d164a201c40289ad0d12314466c88ca844f345c0dfc20f17b106560ca83b312d506564878963032a257c0df802d12c616a42d380c6837f2c24027419592d600b44b68787032a17e420187fc832b00b44b18699121e25840df877f032906fe35f8c9d191208c46d9802d0f0e243c113802d12da1e1c20187fb046236cc644896316ea1b3435f8c9d180225845e08433170e2e3c03985c5174a2f2c5428c17192232946238699121e04344ae8aed1b1228d410280c7047633bc4b0877d17ae10cc0bf8bc1179e2f8c5fc8c0d0d2232a465f8bad19f622d400588730b16220c4468897156212cc34c8b870afe070429384ad08ea2a745818b25149606fa113cd570b1e232c66c8226832b06543e487c70bb21bea113c961047625840868c010efa2f5c5ba843302fe2f045e78be317f230343488ca9197e2e1c5c780730b8a2e945e58a85182e32446528c47175a002c439858b110622346778cfb112e22d42458d89044d08ee68b88231042313a102ca2707ea20a44068a29155608145374231805a258c2d485a7018d08ae68282cb170108a623a86d30ca506563df87c90f8a1f1c0ca8750844f2dd42198b87171e2bb423f85c5174a2f2c6778bd702fe2f445f189dd001621c4606849312ba32946108c471ad2338c45a8ac319ee2ac44af8b0314ee28d46088b34840b0a3448e41958dde281c0ca41f98c4a05220f4c7f9169907865e58a84837f05245f841a189be17b4230400990c224dc3548008832b125c2e6402d92d600b44b64191988e0a4a0c3c423064209541d1416391e611b42894161843e0e220a4cbd7190d049e4908a88824b3244613411f993a10cc5c38b8f08fe17145d28bd702fe2f445f189dd001621c45258b071662124c44185a119de305c5248ca905e63074652864b135a302c64940ed978a061c075c0350299027e1078b04813b12ec31b409b92be2c04223407b891e11ea028c07501b900ce026802d006601444b18113073625844ae84ab109e233c38486830136044c1cd8961076a233c3848969076e087c110893f116e2fdc4ae89610d0612ac2f9840900f6236457a895f0c8626fc0da809f02c2068204dcbd30cda282c29a895f06261f5422b807d0136133463489590be62e52028c963005a0ef4026839b006625844ae84ab076a233c38483b70d0617cc57a8b89024a014464087ef116e1bbc4b486e10ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x119e4b2895d09e6210434184ab08ce1f52296c475120e14821d2c95d09ae0e941c5452b893e182a21ac4350e510a1e1fc828682d704240b5898a8a3725a40fb881e8a3306340c787da8a2f05dc0ba8a3515c6257a0a4ca7b0292257222cc459173205fc2198b7513722e6a17bc96510a20bda19ac33512c10a8e15189648287050c4b142439496090a1e5ca4b079506060b6818084bf097c4b6411582f20452280c7cb12bd0f7643c83dc8597085c16542e98ef60ba2081c10312b905260a4896289fb16a43dd44f59932258a178c2f113e913c63bf897489df1a9443444eb996a25b226fc4f512d912d62b589648963241435044af96e6259221dc96d0b321ff2215c42b12c509b6136843a86b301b41ac42f3835a0bca216c89d0c69051e13a86f481ab10b406a4045843601120a2c145028d12b600e801914a91286011801f14a90f5641d83d488a72b644b2415592d6088410f82dd1191038619d845302a901a64ae80e100d202ea24bcaf112c5123e2b8864f0a2511ee0f6811109ad119e0d98b9488cb25ac2e389b50ced118e20886f087fb23fc1fe445f8bf210443fe445b91fe11821a8c96906aa26c41a8445583b60cda229c659144110d64f28724885710d4509842a888f1a0c28d84fd08ae129446a41cf83ea073a222c52d01d214e221fc96b0732233a21dc06b00cd0ca634d890310d10c6e18d83290e9110de4cd85f311cd10966c08d7114ee2ac42dc8d0e8847005c00884cd08120a9a210c3f5172d10761898307105d102e4b184e7167d0fde5d185e115990fce2d5896287db1bf462243e9884a0d321f2c3ab0762293a1eec6c30dbd0f5e4838b52879b02f437082aa8797090c60b42ad8626217c15643c983be1e8a1e3c85f0abd0ede6868a9c810f0774043404392be29ec1b8804301850e9603680ba85bf1f6c16f43819396257a028c95f01c201421bfc963122612ba17ac1af0d062b6a179c2f105e90a6e179876b086d0a664b2829b05310dde5e58be513b90d9e00f801900ea1474156436192ba12ac42084fc86b30aec03a80e1011d090e23f8849171e2e8c5e6841d048625821a5c1f50d7505864b58131073605821a4c45b11f216b21a2c2e50be90d062fe849a867f01bc03587a4845708ac681433d8eb62ada0fdc1fb11cd0cd620f87ea864f23846bc424782b6091a190c95f160628d4526431f92d60ed41c742279912089a18ac9650f0a23ea06ac07f0a560352029c157010a014a181c51d13290bf615683130e8d0bee28e88c515ad0bd61d283f285e7266c3b6843685d31bf434a42e78ef63202170c5a1111d0b7e022837085ab266c31a42cd88020c541b442cb8e1220f4336411992d2046453a42bf8ef625c215cc9691ad2163c4ff42a592ba12ac2a142a389c2137c43b42a18d2619ba149cd890e590a1e1ff897684cf25a42018a3a84bf10241ee425d92be03844c9425990a635e212ac30305c105465e08bcb198625820a4c68309e619c2091cbf5166100b6016896a823f1a44647411582da15bc143410f92ba13bc64f410380720b9c05c402d805a0e6a07cc10312c100b6016823d12c60ed44b68033136e237c133802d12da258c019825f005a26dc46f838901f204544b040f992da00cc3c381231aae00b41de89b711be362411e896312c217cc1da8d6712d20eec1d78d170ef633bc07c810f005a258401c896d00661e143c189630be626dc08f802d12c200e44b680330f0a1e0c4b189b71402054208fc15d0d32244c12c410f821e1a6c4348b1511d6219c4a2850906de164c497893b00fe14a43fd89490e9602f42b882a7000e0c04551410f805a0ef435f8c9d12c21df45eb8b75086605fc5e08bcf17c62fe40058873191221f44b680330ef636cc1da89f3160603343898ba3021e1e4466c8c0108c5043e01683bd0d7e32744b0877d17ae2dd4219817f17822f3c5f18bf9001621cc644887d110627cc58180cd0e262e8c5e58a8516621a446548cbf111a28d44b680330ef636cc1da89631802118c60b8cd919221e4c1f7811f066a0524085848104ba183a07cc8df0d7e36cc4b0877d17ae2dd4219817f17822f3c5f18bf9001621cc2f98c9d13e6257c580869b11d6219c06685090e2605b41b78ba30b6e24ec3788bcb07c61fec0318a8519b20fac5768b31021e03e4249848111061c7c2d08765111e292444c889f04aa1e62146c6fd0be61e72133c96112ba12ac2f9868315ea1bbc42789690f061e1429a8ba704ce115c0638b8912fe160c36b86c711c6158437c83050f1a183a12fc7830f0a25841da8969136e15f40e0891302a2097c1b9426792c2249c36685f317921a0c25583730f1e183c367845311261caa12fc03b089d045611e89630be625b40198787005a0ef41da89690ef62084408882305b2045434d886911d614241b78593125e24ec03f82a70cea1a5c05e86850ae227a212ec68315d90966280866e84ab30040a4424782b21112122cbcb006d08f61db896a846b2574576825c83f3006c00c801d13cd064665f888c82f72d743be896082c7258439c877d16b9047e6778c89023e2e4c6418894823f32245c98227175a2c9467d88b5186500de64e8bd719123132016c02d12c617cc4b0402d92d605ec08f89691216258c016803707720eb44b087850f06244c4b4810d028625741d086990f0a) (q (ReplayFast.packedGroup 6 0x17ac2fc89650956100c13d80050eaa318452a851100a20c4c20e8565128a2b4a13dc9650956150c279868317322e6c2f885eb13be17e413d8a971526251457f885915a508064b583890735032656686790192080457b40c9959a19e40a88b750d562e1c2e2862513be12b40128b03111228d42098b9b09421de416780c90166258c34c89610d0613cc33c80010bf230042418c170b62244c508849f08061fec40081e107ea147435d8ac906260c6c5a642cf92d60e6c1c442b1894212b429a84030a3a308c59988010eaa0c4c11f427b8ff60fd45644201842a25aa082c96b07420e22062c6fd0d06217c169898c804b2b344b1815116ea1aac5c385c50c4a277c25689610d3206145cd87790bf213fc01286c30c19009623a886712d609ec3848a8d0e8e02f418c8c230c0a25fc010875d0976246410086ad080e14e44ae8545059e0ec41c180250002032410f82b10afe16bc5288cbb020a20044a7834512820bc401d80c506c50d164b285f90d32101c1a28a510d6d0d162fc85cf0c6e16a42d381550ce10ac634c85f90b9e18dc2d485a7122606743388a8105562592012c95d10ce11d44b184ff0d32003c2fc867914f60efc1108025056215fc2d786711976170a158c5cf0b4e19c44b28535129e169213dc96b07120e6a030c27b080607d4466830700c20ac452a431d841a084433c42cf8bf2101c1a686a5068903165768825059e0bac062831c8d8725ac10a821b0cf1003e00780170cf11af610f82210cf11abe1388aee8d5b230c57d46ab92d60ed41c7839a8d5313cc5da46a5880a066c1a6467f96ea10cc566867f00e50e364b583a10719170e41289648b67170c2d98b8717361baa350c00f001a1f6c4b546978a1a2ffc50e469584d21652349c965018e2e82026c0c700990fe61fc87728d1b2ecc146467f8b8616cc5c38b9b0ce9111e35684468cf319e463242b181ea03fc1584679918e078233acb8f174519ce4af84f710aa0dca338c0c715fd19ae6008c0c8ccf063c5428c6482a305446008c168143259405089948ccb033423f8b0309d22bb232dc20d0fcd008e0108023003a0fbc054418984e21eb208cc11906a20d3c2c3865a81d70e6c0c480ea8cc704d44c2465d98a606ac45c465b847a2aba30ec9630d3e187232cc96d118e134a329caeb0901033e06780d1142919465f18bf88c9729a46144645993a1afc62a463992da098c465463597322e6c2f585f112f118ce349867a8a4712ac291462f820a28e2296c53b0c3d0f661ec896c8a0325b4201843a83a707bc0e9446b88761ff44b2878715fd0b1623582c48983257c431869f102a049c23a87070e0a1304280852d06e5187e34186008c3721142df41a983521d42309c96b042e1832307c3a312fe12f431c460b991625b21b4c3b906d115461b986470aa1031606880c516062c5c240436988020da2298c53112bd0a664b2851d0531180e3608b488c03129430545fd847a0e3a2f2cc6f12d9177e24f894e8aeb1bf42ba41d183a231f22eac0bd06a1173611e84648b8f0824582454f80fe01f44af869f09fe049a0edc3ef1806076c2a781090715076e0ed88b0853b25941f7829c87f3285c39143e987da1ea411e8907017a0fa2143c3ff07f20a1c1cb82f08b5b1df45ae43a58cd2109401083a48b4b0ecc11e852712261c141e3447d92d20ecc23e437186e213342cec1d51825166e0638c4287b3100c1ec41fd8c6a07f4316459992d6083c1ccc96b073219da2c1c8e519610ff63ba85ed07f915f625e87df0fad15de475836f084e28922b9c28d0d360dba2b5c96b0fb6171a0f0c961178207822b4c5f90881159e2bf869912fe10b22b2c7f110950aae0f682b70555158e20884030c8a18ba2b0c96f0a190e4e1d083928aa32a0c1ee439384120e4a2a0c47513f514d62018263146d129e286858c88ab0b941d244258cd202a201fc03f01850d861fa87fa868b161c31b431f942e1c9a182c39b063d0b4e4b084a50ac50b163ad8512852f2e2c1b842898eb626ba120c0bd0a8d08fe05e8b2a82b715044b4415992d6085c57b415399c633f444b8899113e10944c04139842e0d12054c38b0d6e1152052c0a501520a5a07cc4db087d00de4ae84f3109e00dc38b842f12c100de3aa875b12ba150c1738db312da1bf42798d1715d611fc424817f0016213c120896117821a3421784ab021e1a0c1b08a7d179e2b3422e871b0e2221c41cd8bcb06ee322443e8139128a362428a82c50cda2df457489fd06261cd439887330bf2154430b80f9083215c4355810b1aae129c144833b0a1a095c080813102a60c7c1c788bd1ace056c0ac8c01171a00da09cc9610d06150c37e84f302721f8c3398a7f060a145411f42c592c21e1418285f30c2d08fe11f861684df155c193424192ba09044a2867312c1090635e895d0a8609044b084ab021e2d242a8424192ba090425589608483257427985430ae219fc253850d0dfa213c5d385350c161c4416282d30aca17e4120826f0c2d09062fc839b048215dc2ce856912c10906063866d0e621cbc39985d502620c7c12085608acb2ba45478961018e0fd42fd85690c3515464b086830a2a2b42253c95d094e1544305455f8aaa0e1a2aec41108061fa22aac22d0059150e279894710ca294a09dc96b043604ea297c96b076a0e3a1a2c2690689) (ReplayFast.packedGroup 6 0x7f403f833d0cf223cc0148c7a827f33645d58cfb112e22644c18a771562343c6168bc502d606ca09ec96519b6098c2dc8bab161e0f8c4478cfb0822226468787151562190c53b8983186e2a6c1ac8652820b13f4422890709e6217c5aa86e10c3625943a88c6d15262a0c3aa8b0f0acd034e4b5831d020903160078b03019a2b345ba8151019227cc312823512c61a6400280d312d2070448386fd0b0a17e442284fd0d26031450b833d161e0f8c443813c818b21144b186830d3217e416980c50d2d04f6208818682772f041bb40d39526098c5d040d192d604c41c7839a819725ac098838f073503260078b03019a2b340a88963170e2dd42e28889146a104c4b584f30c4a12b44b0868317362e640c58185094203244b586bd00e503260398709019217c42f580cb0b4e0432065c4ab09fa150c27986830bf219c453f8859128a2b4a064c96504c60a7436582eb050d0206497871480e725ac1cd8ae5195d003e04080c900e62bb423f8acd001e25845e08bcb0cce25744b582df019e1f6c0ce89bd000a25a4187814704ea07bc15980ff01962e1c02483bd04a21bf43ae80d08197218c566815116ea171449c84c50c4a12b425089ad13be308c28e86290db2032c4b240d18dc20f5a065c77b0fad03260398aed08fe2b340f08c01182d02064b5800512d201cc4b185f9027626f40cc8197033625a443384ff0b0a11d448389610d3e032c43384ff08ea1a7c4ae862b127211140408a3f12ca098c3fd80c9017a29bc3a782850516034405d408189fe11d434f88670c5614e449783290b0a241c04080fb0279032e065886709fe161423a89070d3e032407d86d7097e2bec29c897f038e072437e83c0819732ec08a85db0dfa2054164818901962a4c131813f1065032e05e81730262219c27f874f172e034c1808311019605a40e183af154504fe41e8964827b251424181150bb619f437e83c106d60d5c4bc413b92c60ca427f858508ea241c4b0869f0bf21bf42b9828d0d1a2a3449780fb0eae176c2f189450d0a19ea080c4110e2903ee23a89070b4e04f44894081963611d4483813d06fd0056007813b0202005433c4073800a25a42fc8073000a25a42fc818f12c2258c27a813f10ce03ea039c073031a02044b0896309ea254c4b0886701f504fe2d58952827b219c36e8b5f0e8d01ce4b089630bf201cc27a4115920e2b0a039c5f9000a25a403981150b56254a08ac86701f711d427386a701921b7436b8913097e164c54c4073800a25a45ba85f912c2258c27a85ab12d601cc4b085f909ea258c566867f08fe04f4575407382a201cc4b085f909ea258c23f8aeb01f6241c08a40738b66254c4b0896b0bf213d461e8963027e1c2435e8543128a211443386e50cda032403982db093e244a09fc96b0b560e241cd413d822a03ee07d82de822b258c4b085f90816219c06486dd1226127c4a3894500e6145437e8a8a820325ac1de856a81f7000406785df1225033e187807d03de108a064c475120e151a039c96112c617e4341861507ea189c5cb402383d62ca407f8800800b00145ba802315d611fc566815100e6008c4b185f9000a25742d584f512c101ce58188890b8a2e1c098896a8047008c00285f9146a25ac09a813112c616ac34c846501922c0c23a8917019e2b340398960819f300460b867901661a940f040c9819a2b340a88413021a2582030c47f0b89016e2fc8aa6804700145ba802316060334566815112c616ac0af8b870b8a222451a8413021a2582011c0050bf225ac4da838515ca008c27a89608047008c002896b026211d44b1869f070a26d457285270b0e08f45848b87026a02045ba85f915da11fc56685c502a219e4312801500022e644ef813d027e258456186d3045213dc02d886712ba08f4271809500c208c44138809098a03ec0f884450daa1f9c41281df1255016e02d88670d3e1bf40648a9304d619b441e896481931314433823d158611d4293858701f62c8c0f886d50c7e1f9c61184070191016e0678403099a07d45fd834f00b6040452a40c982020d3a011c0050bf2258c4b08023159a16ac03940239802305c0f0800512d60ecc28c89b50ced00164b0800508fe2bb4011868312c5008e00280cd16061a9c002847f15d6008c57680cd16061de42fc80c912d614bc1cd40c988ea219c4b184e712320c1c08a8475098a14e428780c90daa184c2a340c98a7a17e429d897f0191045620182710dfa184c2a3874b017a143435782a700fe0862064c2570fe5008e0118962804b1a0c25589270229008e00280cd1606199423f8aed0ef22dd4219896b004600941d081050a5e080418e402588fe2bb44b58683019a2c0c353866510ce11d448c85f90dfa21145e9802512a60a242a383ed12fe0b6c1cd852f1612095c064891284032e1c33a40c9893e1fca062ca2f0842118c14140258dfa11d40bc875507da2d44330830d073a10d2011c6a710ce11d448c89ad0c0a008c37e83ed004a18144d684750dfa14341318b510daa0ac2012c66112ca0e7423c402392d60e4c0828709151a0c643a340058ef22dd4566815112c6003c3558b870b8a18944d689df12c200945818889146a104c064800d0126080438486a1004e25ac18e88b7000a098c158885f131a03141e8802314a90016422854309e61a0c5cc8b9b0be2))) (q (q (ReplayFast.packedGroup 6 0xaba0a9c96519b6054a28ec8c71005146e511896a86bf0544419827112d90d3e4b684030ff5067e0cf84dc8553296c3f9429f92ca07741f7829e8223136c02a83da81ff25a41af8111080a0d3a07ac0f501fe0aa2205c40b0d3e2bb44188b7506ad144668b8ab08a1f155c54a8559064d13f647f85d689c31dec27044f992be0c1c52044f786260c1c57f44f58eee33bc67b44f192c613fc29244e992d604cc4a9416b873605aa057cb99173606140578a5489c70aac5e18376873b32441ce42af8d06148a024c47700910aa615489d5055d134e33789f90d71131e2cf8a1e897f14b44ae44bb99261d02247c7870ff912061b88c3115360c5a080cb970a6e1fec2fc810080eb0d5c03a8b7487ef2e1c1fb43df991a0f7c23fcb71194901064af8309008111e64b483b30a3625b423c821b0a32200a23cc96907661192206c4610819119e0a883d8807f257c071803e85a725a43f682d316cd0d5e1ab8ba3174a26ec030445992c21df459d444193e62e8a122c96117821df412240498092173a1a1c40303ee0d0a0d0c7dd0bc6068221ac1f50cb108e64b185a90a49080e10182390f4510be189885f00290816102897e8847217c3c5882a82f3217c0bc44218bf2231c210441d883a25aa210c963083f1a64316441d87421ee2209c867163d02de02c80b6880f070434940cd819a2e8c5d289bb19290fde15b8b8f174a01d45ba8c9487d30d8c61a85e116e901ce4378072857b0e0c1c2887105560af209bc2b7026d0f7e6608baa87bb33045d643d7998222321e8ccbf17590076524801c8783292465543bd8d2200721cec69119550e5e22c8bce872711645e8400b88b2002a0bfc17f179d0e160bf8bd0870705fc005437f89021c621b8c4810e3d0d8e2408bcc86af11fc389434d88fe2122066c0cd0e2500a6014896c81f303e44b5434588ce2582105c20b06e10cd65c18962863b17ec2b3424384860cd20f8c1f112c906760ce896a810313a4040431b89a625b218cc6a912c50c36331896a8607187c4ae42eb840e167216dc92311ed0b4e2c18968859f10242b1418182960602164c96d0812063c13b83de80b708f402d42c78dfe13f2158c5f709e1032e0b680ca852f1bf441e80c70c450986600847f109205fc4af8b0304c228d41fb8297165e17cc60682b1090229745ba42c18e021e241ee407390e201ca15ecc0d165d01ce0398b2e856f033442442b197a22f345b642ab97ae1df4328429780162f44438426192be2c0c51a813683a709840e9428b8d3217620bdc41f02f50a1e2b8897911fa1d42142c5ab12a50946128896484f705ac26b4251856e29c2127c907196508a64848296803725941e9801b0746261c263421992c6244c27a420f8e12083c4194201919e19dc488823d034d07c649386e283d7218c33641e192ca098c18141c399de269a0d4c66f1402120a0cec39b02621e7a0c5c5f30cfa18ca0c4c1a90e8d05e637e89d682e717cc34d88ea82d325b413887fa82bf16ac3cf4151952625b209fcc47175e2dc43b8412792be13e425f8126827b213c19e412d8d921be43fc82bd12c904162868513120e11b447940f38b0e161413340d392ba13cc21740d18bf213d44b040cb82f21952064cd030fea3412062c96b04122bda057c18b0581026e4b2803303be1ac2040c6a708ea219c48c4075970e178433a407386ee303202ec39712ee0e3c090898a80b711dc12785468053231c220401794d21c7a008c0170022133a00ec87f11022dc4654401588062cda002c961000a25aa007c99b010225e2002c00516020334566815112c62dd40078b870b8a026c3128aed003a16ac2d989ad002a254a00ec5f909ea257a00ac04f12c5003e0988005160203345668015000a257c58080cd159a258c27f815112b61a7c2388127001e04b45ba801d12be258c27f869f024e12ec433847508e21bf4341850f132e032c11e83b512920fb44b486dd00b619ca00ecaed09022c5c2a5854d00522a8454d84bb00fe11d4131801d120e25a420182ab071626ac1e9875507d100a643386fd12c613fc01481310ef100a600e8a9304e220ca00ec4bb097e01fc43384750dfa258c34f85f9151a0fb42a387550dde1d642bc80bd1356007407d83290052176c342827f091e24bc2bb89bd079a1fec16383f5081900a64b184ff01f632ba00ec969076a100c3178354801f001458080cd159a05444af89630d3e04b45ba801b003a12b401a80f30c4a12042e28aed170e139c098816f0dfa0054238853f019608f40b38a8d0eba0172002c9610192003c58180cd159a05445ba89f30c4a08d44b5813101a236cc002801b003a306c2408aeb09ae07e40578c62800b003c58180cd159a05444b18b75019227cc312823512d61a0c279813100e61af400a86fd000a25a42fc810519de003c58180cd159a05444b18b75019227cc312823512d61a0c279813101a6031403986bd1a2e10cc0bf800b17a221c409d866b0926005464e86bf110632243488ca9197e22341cd8d57108a0014068816702ca1bf46c48d6712d217e409e84ab005230dc37b8075036611b43ad8bd517c100a609f800f16060334566815112c62dd406489f30c4a08d4341869909e625ac09880d300e6211400280d102ce05944b48015120e1bf42c285f904c62c3c1f1802d0822158c0ef80a30506) (ReplayFast.packedGroup 6 0x1cb410c848507e20b1645482610b1e359a14fcd5b04b50a7664e86bf110509ee24c8d0d086109be685849484db2b04453426194ee229a12dca771ae5096667e8d1084ab33ec44a424799f63442005c00b10e509161c18870848336cc45942359b66211a10ccdb30b2d081e037849a80bb01744b541f9938e0bf20f5c00d068d06863ec81a0819717cc06541e182620c120e9c40b12c5070e34a896c836b148c4b641a984c2258a0c9c1a912c505be0b3837e82d7081c0e9416786ae0d8a06ac93901a904de4af83071321034e43582c50be624e406940db826e2e8a052cc89014902c605880da82cb24e4296856082bb17cc29341538f821f0c20f413d908a1a5a08fc83d03d5044e27982e70c3612944b240fd84de154c28740f98d7e32745a781911ad2163c6ab8db31922191400f81530eee03f431c8cd8815b02b454840df872a0ebc1c740d38d3615da01fc95f022609b401f40cd9912327435f811e815b09c43c38b7c8087252c02140a599221912021c04312d604c4182403f92be06d401f40a1928a0b6a026c39f05e1010e021896b026201344b4896d12ca098c58785f30736254c06f404392d603e42f9896b0262034c0b5839b12da01346b3896916ea10cc1c18db3180233bc64480431a2e13fc51f883d1b1202844b5813112a5028664e86bf16fa15d40a88783128a0e3c2fe83af077602845878b9704f22f0466c83eb000a05fc32e88710b16220c2d0888f093a33ec1e68545096e086457640a18dfa0ca4644869b0be61df45ba8433070636cc4b68bd702e600b4146857304b221cc20884630b16250c0318bc11aae2bb40bf83570489010e4b5896d0262010c5b1893f0a35010e5ba843300862c040668385009a25a40b9896b12da10e435f8907193a034c20a8271191217cc3be813102d60e6c6b383831b66300406f828d10ce15cc66c816d18b636243cf88cf152a0e9c1d783bb1782355c32e8bcb0325010e4b5896d087225a44838271009a0c1c34d85f3051a219c2b98593082201fc2948241054d00fe4b2826312be04c41cd816b07de094413d804303ae07840fc816f007e02b4052404d92da01344b282630b72336c0b28d1716ea2c0c066895f086625ac09880d3180233bc0b585e505e60f8c58780050a8a0ffc15e801d01421684644888f19220f7c67d8d0f156212cc6c489530c8a070a085c96d04c60f8a026c04d12d603e64b68131087e0e1c07c8554809b059c64e8c0116ea10cc1c18b03019a0e144388c890b161afc441877d02ca345c4b4896b026227cc4b680d3073617f46c4838f02ba262c0858bc117960ddc6068b4f0322013437e85f312d21a0c12a810d058e185c2d3863f0c7a031c2a5813d0065013611a824703820cc4199804d005a0efc2a38b96848f32746448b4f0d7e25a46d9896d19de355c5e08c6b16763244010864511320f441ee8cfb15620b542c88cd9153a098c5928b0f044e2f5c39b416792d604c44a940a192ca0fbc131829f05de07740d5829d0142096c586416592d6034c4af8307012a25b413881310736105428d819d173a0ebc1dd8a4f1322091c03c898b020e22da080cd890385034e4b5813101a60c144b440d392da252c4b5839b026211fc483895d09e61a0c2f9810d0fca17042da8947128a1bf41c7815d01a625ac098839b12ba0e3c0b381650dfa1a642f9890704c60fbc1f18b0f02021044167863f0c7a01fc14d8573020a1d3418986d701ae12344bf40d392ca210425580d303661174154897f040a2d5a07cc11301f1064e6778b6d10e2303424988830b422d3c6468cfb112a064c21e8c471a2e32940aa8ca088ff25ac098895288ab216c41d882e82eb25742738175097d0f7667783dc86570cac3fd43dd916a007c67d402199de22544478cfb0b7233641ef401f87a211fc1ee40198042007c00c895d012a11522acc6bf17e1142636880c90a11155e5e486928a9b16b4113454b8a1a2d5c1d142d59ace33bc67188b519ee2ac453b859113062a746bc8d7b1a1623941be84e4832733bc67188b503250a2658c8b171836156c61642599af609642db875b051227a442e88ab115e0b52284c5e30bd10f3664e828f0a110bf61e682fc8a8f044c26642a19926329452c42958d7e2eea065c67d0541029e5f680cb17d5029614a80a5014e055a284c6bf191912e601d83f8876b25ac1da819c893b00140b5865d19221d9a1d3c92702e61a6c2fc851b120e1c240ce85770a12104451789430d0200b206fc3e30bfa10442b940d58a5a035406f42fb844e204a092cc8902490b6e42182da838736cc4b281c3153a18e42c8429f92ca098c1778039074e0a7c0fc82fa868312e424e83408a8b0e1409d866a81fb16841ef8891113203f204ec63f013914fe5588db318090c0e541830283d71dec0f544238a06108a25bc35712962dd209ec1df0279120e4b581310b910956279848281330b9404c821704a907ee2f981fa860712dc1b941fb8c7e07ec18144838b9617cc34185c1090514de6358458827f04fc6714441971e1102297c113116e146a296c93906dd12fe0bb84be8a4f266c21644a582a22c3a07cc43f01f208341088277119110e610b843888331294181821d0831134626886c10545149662383dc87bf32441ef41a5986a31aa0cfc1a5033d148e20187fa87bf0f041ef42af909e)) (q (ReplayFast.packedGroup 6 0x12cc069895d05fa17e44b0896301a200dc4b2896d05fa007c01240d39a2e0402066cd57019a17e413880d3137a042a069c96500c60fd45cb40cd9a2e150c2798b91128a3624085896519b2018c15280cd12b22dd400282550c4e3244052889907ba07a201bc92700c5009613889bd0b29007e21c86bf19122bac1a6896112c6010c03a8385048a25b417e80d1027621f42a283bd193a2d3c0c889ad07a62e1c67785f912ba2f5c263869916ea00141418c91014a008400f83dd004a355c24580d512ca33646718cf701be241c01b896112ba0bf44b1896d01a217e434c828302da03544b284ab109e104434184f30faa05a43f2882118bd00de68b86fd156225ac6c4803705e2034c5468a9f12be2c0c5e28c1b1802058a06fc965095617e434c82830d06037c68b844681bf09c4231826481ab10440854025804a259413185f90d320a0c2318a3081a325b4575834d12c2258c0218075070a0914677895d0d0610e435f8c9d05fa322407c80d11a2e150c42284f30dfa03544de854f172230040ba8bc1128a162c1bb8d89110619ac5a7819101be10e437e895d12c613cc4228961058e1a0c17e85f9080e0fc418f82630832102a06fcd570216259466c84ab054a03340d98b75000a095434480a5113226640f440d592ba258c06884f3108a10e42a18d1701f225b4575834d12c2010c03a8385048a33bc34186bf193a0bf464484e310fa19ac6c48883169e064409e8d5701aa25744b08963008603444b5896d01f210e42a1813d0736355c37e84f30d3207ec08283130d7e32746448aeb069a01d41c2824509c621f444182fd0cd62d3c0c88d890b0a345c4838cef0bf2098c2dc810b0c7210446b38187078604dc06f80cd000a0a9466d40d592ca336425582a5019a06cc00282550d12029406a41e985120cca09ec43912c2258c37e895d09e61a640fd810510b214342c28845120e0b1c341840701420fc418f813d04c60e8c47a86d7086e1574096807f055903461da843112d625844ae896509560bf44b689bd04e2258c34185f9127e2e5c1cd83f51222185430880d112be31640f48b84886325b41da8271161d0ed607c89630d3210e44b0895d09e607ec1f6831881f325b4575834d12c2258c0218075070a091421c895d058e1afc64e82fd19120ed44b2843f1a2e0a940028c01178210c42c583771b12220c33580f8888f0b1c35f8c9d09c621f43358d89110610c407c443f92da09c41da896112c625744b482fd0bf20d3c1fa834510420c621dac9690c7105d64b1895d09ce10e4483895d12c2258c34182fd0bf205d438583b513d2289436e853d0a56244a059c1df18e502064d68080811b02cc046803308c904f637e813c887b0fcc086443992c2258c4ae868309e60ff2178ccef191232141ee8ce3156233dc2ac82f0881f33bc2dc8998852b2c0c4af84ad05290e9e35f8c8c872b059c5ef4117881e1f6c08b8a3a85fb25844b182fd12ba2a3c2f283f512ca17cc03142fd92c60e544b0843885470bf44b5410f92ba211434189650956043c3ea877b0366255c1d382a3073608740ef8af4887328044ae8683151e0fd421c8a0107f910e637e843908ce20342f9896907f6041221cc5e512ca043c54783f512ba2ba430183448863155c4b2440b920e1434082854b07462c9c39d812c87fb0a1465743fb92ba052c0bb8b6a87e3111c4ae43ed904e205c08243d19782192a0b7c5370bc22f6c5ba816e8787241c6bd8a95114606020c3c9690786061c28580030576076a1ddc4bd0c7e2a1a1dac95d0eaa143429d8600875f24e42c286990c1d0e9e4b285fb09a22d221cfccef0b72188218fc31f12b90e564b0831912b90c7e22b851f129a0c7a18cc9630d320c621c1c5b917510dfe48284ee86e323d41fe436391a6093a1a4c5dd0ada167c1a4435786e617fc2bf842c868f33dc35f8c2484f709ec2488cd90b7209ba199cab101a50ca60bf8244860b290c15942fd9212254a16ac6890a12112a0cac9f105a9049e4af8195024e03ea13ecc31147a09f2144ccef170e338c67b8289153e0bce2848b9a85430a8467142d5977e2952144cb0312be2bac4ae83b7153e204c113828902f50a5660d817a84fb2bac4ae8c31135a0dc424081770e1d07260e484dc84b7327414a423b96fe257a102c88b047507862c78aa4810302041f64075869a01d20b7c16f167503e664e8b4f0d7e06444b4858f1aae35a407c80de833b1dec15141618dda08d413e40d599c6266444c80d4826308144c440df851e32440108ca51132311c44f83dd05a903565588cf7153e034e6ab825a807f25ac1cd813101aa010c01f86fd023e120c0ce83b502c20e2411e89690442196406940d592da010c01f80d501be0b9a06ac96b00860784370885f12be00fc3bd85f3127215f409886fd05ce02542418907033a146c3a8805b05b2035428641e192d20ed2020c95f012a010201fc03f12d604c44a9403f8dfa078402188151296259437e896b12da00fc0f080430dc2217c2c680430be6078434c816483c325a44b581e085e3355c12a881311320edc12d42ef93e619d216dc21900f509f610c848481b727cc06d425b9ab6096a09bc88f1332226429f40df92d6257c04a81310a5e10540ce80df00ee09f40c7813707760fec52742d584822ac42428a330431096e6ab825b1406) (ReplayFast.packedGroup 6 0x4c44bf41d9846607644d1429983be27f2149c11119ed08461088964848f33bc66c8347048d073e10681ce833b06744b24289951a11d411e85d50f5109f62af838882b725a435b815b08f60d4212cc2d50d1224d414140cd8e8a0332077c075170e2934077404f920e013a057c5350806098c25680af184610bc4008755047d03c658183f7170e0c84077c395147a3052047cb87192a005c28b848080db35e46bd837515f20de403682bb01e2023c077897684a7234c2cd4105920e1bf405085850be61a64208855d0e2a07f414186d70c8218ec1d181050c9e23441b8418b91ae096c1b78647125e11542f1400f86fe17cc51f864708aa18642d4846f031623fc00740f180da0b44078424f92be219c35941b592da100c0da832b0662053a11bc1c106c5069661881a4842320f427041dd924e20f436682be838735a44b48cef12da25ac644813f19ee091c55884b3113e0614242821903221da454f83b71622204c23e822681e303c404740b38f4e02cc3d24081970e01d41fb867515da020458141b999de16e460c41b38d7e30920cfcba909ea09620c4c04310be0344370895d0312067c24f8b5e8087010c4b641a596ba094a0bfcd031a0a1b4406486a30ffe1fe447f8648810f266412389f1177e33dc52a808680972e1c5ba804a82473274147828882231afc612409f99ee096455884b3153e09b43b481c280f733bc5a78c8d02c2226444f818500f608640c88b611562266412389f1177e33dc52a81a51849021e6128487185501c60428bc480c7086414f819080972a7c1db8d031a0a27c440987ff062e044a021c9610096010c4b1404b92c2252c00f896b009608244ae896107422b94086404b81a216144ae896b12c2007c1d089070096018c131896309e61a642f9809f0822100c38a81fd00e20fbc0ee8b5b010e2b3c08685ab0b4e24441c78ab3005a04441e28299049e000c36e82d2813f018c13183e280e31a644ae868301a2241c2c281c10aba1b7436b824f12fe127c23681c70371018e4b0877d15d60d345e0817f00ea0ddc0258bd712fa048c068858512ba25ac5c38b7500c2007c4b28cd9108212ac4b184f30d061a642f98127046e08743ea81b31aae2c0c13e8c7700e2104420181fd1ace16dc0318d17013e0432038c9610efa2f04575807500962f5c4be8b8716ea0184068896512c60874581827d18ee25ac11b8d570be625744208683095613cc0d987d5024e33641a6817f06ee048c00f83a105260c640868945128e16ac2d485a71222027c07e838f018e084468b8c5f00c61fec57e84cd00e20cea149ca8f091e317a053c965071e123c04d404b92ba25ac4b0801f074210240258963021a10ec0c6818f09b62442025c40912ba25844b2884112c6012c13b82750f0e029a11bc9610be62594068895d1792249c05283450f0a093a10eca3f01f60452093c699120e049a053c96b12122574255801f083a0e1c108809b118e1352031c34d02fe01d41bb832909260a745ba8b8719de0f340b08899113e0614242821903222d845588999048e34144f88689185a33dc11b8317014e306c2438264809725744b084ab0d06210427981b30faa102406889590096018c30a821d0ffa2e445cb8c5f101a206c08241fb83f60e4a0f5c1eb072506e60dc85d084f705ec13241a593ee069422c41c990c212c20cac26f032a09ea0e2cbc10469067e0cf8749038a07220dcc1b909b90a2635f813c848b3274615824482cf045c67b413f897604fa09dc13b1626059a132cc9d0541096e2fb8bb284ab163c6b38954838706440e182da84a712ec09f8cf6848b1afc29242438d7e045a120c5b90275073e13a81ce846b090c0bd8c93088507ee1a682ef00e907ae1fb82b7088107a66c182928387360411a41919b020a4a0c3cc93078106166c4824082eb362441f416f832209520b3c3d704a905862d08254827b0644447413b87ae224209bc16716d9045e6238ce48227094c12d4021804205ba087c5f3075d040608b896881f3004c0f540cb8196258a010c02107d1037e249829c81b701cc14e40d192d2034431c40d592120e32069cd691aba35b46c182b902c103464b189610be61a644ae80d109e62af2068c95d12c21a0c4b280d112da007c4b583a10b562b942d485a7070e031c116803281a313cc65740cd8e86173a052c965124e1e0c362404792d6063c0c684db008e04d446384cd039d00de5cc8b9b030a195a012c96b074224241c4402181b601d200fc96b12ba0bf44b1801f004200944b689bd0bf2044c0e1839b127e25941c48063168a2562012c2fd12c6007c4b5896d004200dc4b282e7127e146c1cd8b45157e2564012403785fa00844b689bd04c61652012c01f12ba25844b1868308720bf42fc84f307f605e2010c01f12c2258c477896b003e25744b0802112c613cc087402192d6258c4ae869912c21a0c17e85f90736008411e815f0325008621c896105fa17e44b1801f12da098c1f7893d077623bc0bc401f95d60d344b08963008601d41c2824519de257434184390d7e327417e85f9191225b4068813b0a8a21f41de8b4f0322007c4de8c011782033417e896d08721afc6448aeb069a25844b1804300ea0e1412280d1027621f42a283bd193a2d3c0c8895d0d0617e41a480051922029401083dd006e259466d8ce3073e)))) (q (q (ReplayFast.packedGroup 6 0x2b40128d171606322415c401b808201dc4b1803f068e001c677802b14022af40c981af170e25a45e083970d062bb403a8377017e300406d8c0d0156355c64e86bf19b210243fe8959000a011c1e6828f191205bc123848b03662ac468b80950462006a055c39b000e1afc4b48cd9107a01f42048963124e02ac0a8827704ea02b427b8951095e2424037864d0182146c1998a7b004e05c4017805100a502ae4b4858f073602fc64e8d69081233bc5cb87fd00520cc41f58005069607d40e783cd051e0c1c18880ff191205bc68b80aa817f25a41a1810115ed00ae4b185f3000e1afc4b1803f09e20d1c21584f315da06a423c8c9d110625a42c78a35008201dc1cd80970056345c5c38b03149a07ac1fb8d6919b230040c98831035e2dd409b8c0d017e0d1c0c981af12c620c4003804100ee0e6c215809712d220f403e8409124e03640a8827704ea13dc4a884af1212193403780c1066600bc26c40d9980228d44b1803f09e22c0c5c381eb068e10ac2798aed10622dd409b8c0d032606bc00386bf035211e464e888312d233bc03b80970056345c5268cd9178200841e6828f02de11e464e89690b1e0e6c6b48cef069e0cc41f58029069607d40e7831101fe322405540bf9aae02fc0a8827704ea242406084cd005e2f0403d8c8909b60764019830c817f07ac09b8c0d08f232744b4858f149a35a45e0807b1912073c15b40ab81da09b2014c4eb0052242401781b480571024357881902aa02f421a8465026a00aa00dc00708f2258c01f8347008201dc1cd86fd107a01f420486af058609740aa80bd18122afc0c0805f00360a9203bc263161d01064b284090215001e4b18007050a07bc4b28963000e16ac2cf804107361dec41b8a6305ce11dc04a815f04ba0e240198b9705b224fc19680d90ffa262c07280e708020484551404192c625a411082e6800f258c01f834703de03740e581c9073625943bd883d008228044a284e9000e1c2438187010cee2d2419a8193006619f40ad85810c8e0f1425182df013602ac4ac400792c600fc1a381ef01ba072c4b28007008a1dec41e866d062602fa033ca9501fa115c157404192c600fc1a381ef01ba072c0e489650856140c28280670e02191c5a483cf0b02064c24b868500ee01140f789650ef601020adc9650ef6173423285d702b600ca033c1ef12ca001c4b1803f068e10ac06e883d0ef6072c336804503de25943bd89630f66114c0ef86c116d2019a05fc07d034501de23081a109f9010622981df00cd001e4b1803f068e07bc06e81cb039225943bd883d012a085c184841504ba13a42e68465082e07444ac83ad05c601dc4a28827172e0f9c5518a4f000e06ac0d88041057e026c019806f0956077c05f8453187e2d041b2846080ef258c01f834703de03740e581d1085613c42818505172e0f9c5518a4f0362036403b847705be14844b341cb8dc21bf442f89070ea21d643ab896312ca0b9c531846d039209744ac82110af6084c226827f04e6072c4b1892d08be15c4342819283971fb40e58945081a0a1a0e5c6e10dfa217c48387510eb2258c4b282e714c611b40e48221168a15a44ac8193092e0844342857108c21454496845081bb11e406e415b83be068422940dd92d210141cd81ef12ca1dec1a38963007e1bf442f82e7012a0c2c20a807d09ee05541388abf0ad225640c984b50d02072c0bc82ad08ee0f4c27c805101ba06c407184d702b607b41d5830500650886060851b044224fc305425d85ba0caa0f7c26307de2e5a0e8c1b706d1051e0e0855080cf051c46384cd04be019c4f041a3881225943bd84e9099a23240a381ef03be0acc3f0845280cf019c1fa833e82fb0cec14c833880830b3410b8309012a010420a832b08ca09742fa8b97075a0b8c03b83e715460a8c52781ab03a20e2c0d1817c863f122c18f434989d221d2166c3b905990d1e34c8962868b345c40981bf044d0cce03e868a86572d1428d42f392be11a44bd8530825704ac26b426d87be27dc4cc8c25156233dc13641b392d235a42c782f280c7163c0d9826119ee061454f8063090906ce5ba8bc103650bae4b184f3108204341078b04804b25ac13b8275004a2424175426d953e09b2194c48b19ee0c7e44f82b505e10bb6409889f04de0b460c2876905a10bae06084da809325ac175830f04120e645ce85cd083a0eb41dc804918f203940738a4f15460bb41d442ef82fe30b448281a68263241c2c286990be610b409881c9928e0722136c4b30ed209b417742fd91322ac4179c89f05e32d84177c18505a10b6e4b28a3f129611d44b186990be6249c16d8945128e0e241f981930cee19f411e85d30da62d7c54682ad06d600b425487a107910b6e4b184ff0be62b7c1c4424b8286132a124c54f0496092415342d18322086424242bf92c613fc34085f30c390aee14f82c5030a121410c819103d235e457e89548367325401089f703650ae60f58cef19b204dc60683bd169e0e9c0b08899113e0614242821903222d84558824713320bcc1e542b789be13ac26d84eb0839091e4fb824681f70fcc0c940b192c603ec278407780ce01dc05842ad88ea2c8a11dc95f0d3e08ea152c47708ea274c4af42a198620a845898a9e80b71bf44808759151900ae02d802a85430edc2a68812853b257c27f84c08263) (q (ReplayFast.packedGroup 6 0x266c4bc835712621b6c1dd84a6804f217c37e896311de1a642f985a90b4e004c54183411422130c0bc850d040e243448085bd0b1a02ec0ae841f0f6a03a41ea402590be1bf447785f302f2052c0bb83bb063a24c42b889b30b1a11cc36d83028047257c04a8969000e258c47786990be6280427985030a0a208c40580130286032c0c98685001208f4486890108ca008c16b821f08c2141c010839b0ef2242403486b7001a114c05986c10c0e0d5a011c95f012a25944b184f3000e17cc281801302862c7413482e51402032c34c81930d0a002411e880b12d21bf4477839b07de0e9449e8779157e0eec2cc81350266087c28684b90991003633483ef0019008637e86cd03ba2ad42868b4101ed004e42f86fd0d3217cc48986db0b1a1bbc21685bd0b760f1a004c5050a06280442f86fd11de17cc0bc8009077612f431f8931161615c44d44007800e25aa006c0190151001e4b185f312c600fc003800d0042004c20484e912a604d426688030a320924232401392be258c34f84ff157a0e6c41e88630ef60b2c28d8af708ca2444009891b12d208f4019819305e625144a381df0cfa06742bd815a804300344b2801392a604d41a4400d92c6001c4af800d002617e413c8b6316f9004e4b1800712be003401f847510ce1bf427f869f015a256400d8013009e241c11d8a2b04ae197c374401392c600fc003895f001a006c4a3869f09fe2af40098409021633645c38b0103d60fdc5e083771802036c67780ad0ffa001460683cd02c2256412784710d7e016c64e89691ad2163c010896912c6251c4a28b970d3e13fc55e86fd064a0a2428685150ade1ba40d7865f005207d408c40219aae011c64489f7048e30942458cf703660c7c55880c90da2345c14880fb0441006e4b184ff04722c6c14b40138736257c34f84ff049e1bf414e811f12d2097411084050ffa0fcc49f8391055900364b283ef000e257c4b180ad172d001e4b1800d0b56254c4b1800d0b3e169c2d485ab000e01f4204839b0026031c27b801b0a360e3c0aa803316fa077c05180f5045a114c0f181e5044a088c049802f004e05c40288be101ca039c26b8053036e04240d6898b00ba022404583e70835006e13183ef172d004e204810b12c900461fb81d316050036003800d019e0114274851c801b258c2f98963007e004448386bf193a2e1c006800717820e5c4a38945140201dc66c8041107a01f42048cef068e30040c98abd035e1a0c576807506ee036c606801302a208c4406878506c2123c5cb8b9d1a2e00141e681610036008448386fd089e11cc555851303f21c4448e4021818e27ec0e0858108da355c22682d5113200c44cc8ab104c20614242821903222d8414f8d67153e073c092401b831e06344b1803f118e29ec1df85410049004e1a38963001a280455e839b03261a0c0d78077008220f4003807d081213dc0098963000e010427b8347001a280455e839b032606bc03e818d031e006c13a80ad099a2424017851b071e02140b8803301ea135a00dc963000e010427b803f0022241c37e807700fa10241a38959054e13b460480bd055a017c0c084770056023453d401397fa13541f087fd04ee09d448480a70a360e3c03780b5006603d419681e3029e0794017822504450036003800d019e258c01f8011068e10ac0208409008a231c2478659118e025c41e8aff019a161c2c0822914e60b2407c86c100de27f2006c9630be6258c01f8347000e33bc204804100ee00445c384f1085613cc576832100361afc0d48c9d11061bf46ab8b0303d6336451a8c01032620c424b868516ea04dc606800d07ea247c0b48bc11a2e00841e6828f02de2264009815115fe20e443283270c6a05ec132819f19ee2ac41308185090a08640c8829f02fe2a7a009c959001b008c0068013031e200a011c6bf180228d44b1803f09e22c0c5c381eb068e10ac2798aed10622dd409b8c0d193a0c840038cef008201dc008801b0352220c5e08021051e33641e6816f03261a140d7849707361bf46ab83f7012e20f403e802302a209d413884f71212345c57f88390a360e3c44c88650066026c19380f5045a078c0378c8903ca134c123807b044a2ac46b3822300c600bc03840238d7e300451a8963007e13c45818b8703d60d1c21584f315da20c45ba8137181a3274190800719de102402080770022006c0d48883178200841478cd9079a05bc0c981af120e1bf46ab83f7012e1ff45cb8b9d004a000453985810a42175c23b846d0056208c4078d171132008c6008a351606258c01f8b8703d62dd409b8c0d19b20c8401083cd193a355c67780471912091c5588063033606640cb8bbf0256030a011cd67006201ec44f8c89030a075410684850cb6008c10c80bd032216345b087551562308c13d819e806335e437b832301d500ae03e840912c613dc276838107a600c2012c3eb073601f420488c7121200bc28d838f02ae02140138121070204a4188830103622a8a00dc963068e10ac0088c0f00810046204896312d20e6c00d85f90ad20c6c0088a8f08d62b5413b80ad12120fac18980c10a360e3c26683e502e1006e4b1803f170e25a4015800714022f041cb858f146a0d1c0208077017e32744a389451ad230040c98abd035e1a0c5ba8aed00ea0ddc06d8073181a02ac6ab801b04e2) (ReplayFast.packedGroup 6 0x9440708109020e00641c54011960603c459d86bf001a002400a8d570272345c026810b12c600fc003894b16ea10cc60085f300220af45c383930556303400e8a3506322bb42c280030b7233bc34c877d17ae104420182cf07fe1c540fe8d6700fe190c1ac806d062e058c0c3813d1132227c0c28485043206445b08ab1081e14945e08234803329ec58e401792c617cc1b383590822190c38a401592c600fc00385f300221df45eb8c01002a2cec5e0897c802b258c006803f038202840048139000e161413186990be61bf44838019002a2c0c27f817306fe219c23a818b0a1a1d4c36b84fb0746071c29c401592c600fc0038003001a002409c801919de16e44a58b75086630042f98011057a2e1c1c982ab181a007452f81c104a6336c17086bf063228d400a8d670d3a345c1878aed04c61df45eb8021013e30941f78251002d00865768c8d07a2061a00cc9070382161434c82cf0aba1cfc39e86dd0852244c53981cd0f5d005e131836714aa071200ac0a1061e161413186990be6100c0fb89c3054e01fc473841f0c6218ec46188c1115a24d414d812d12fe1bf42368c6d0ba217b432740099802001c4b1803f170e252c2f9801107260aac6068c9d0efa00340938a3506322bb45eb801501e22cec14780030b72002c06f8cef02462c0c5ba80231aae00246b380170012359c0118d571802001c4b1803f170e252c2f9801107260aac6068c9d0efa00340938a3506322bb45eb801501e22cec14780030b72002c06f8cef02462c0c35f858516ea1a6400c81bf191227dc292840f0216104414181fd15ce0c5c18f802102cd005e68b8899002e103c5588b61115206142428219032207a46bc8d7b12aa238c1bd81b91846058c0108c2b0485005e1228b5d1782005a004c0231aae30040038963007e2e1c4a585f300220e4c1558c0d193a1df40068127146a0c645768bd7002a03c459d828f000616e400580df19de048c58186bf009a2dd4004858f02c600841228c2b022e103c1cf848b04c200941f7840302d1009668b81b9053e06440ba82190909008e0038963001a04140854015920e258c34c80b104b60a32004c4ad0011004e24581690a2206ca006c9690c71002637e84a1015e0c4400a400392c600fc00386990be623bc00480130b0a24cc2c4842d004625ac4b18003001a0a12011c96312ca20f43bd80230b4e244c32386c10cda1ec4229402392ca1dec41e863b12c6072434c85f303261a143038609173e1e9422d81a6801b258c003801300460fbc1cd8c6712be000c02285f312720eec2c28699001a024427482a304d61f6c0eb81f315ee08042e682d3066d00364b18009001a0b9c66d400d92c6001c0098c6712be17cc0a1810d163a1a642c2842d00460fbc1cd8643001a0d64212400d92c600fc003801318ce257c2f9894b0286043458e877d18022bb45ba8b0317ae1a642c2842d1782023c5ae843307ee0af45c381eb0556303451a80f11676007447780230736355c49c83bb0d6a190c49980091a2e000c6b38abb0fa60d6457c81db001a1fb4644823d0072082426580d480471a642f98585085a162449981c911de02840e082c1028e0a6c323891314e6093408786d90f7a1122009c96b002500865768bc10225004e4b480030766119410a821b00261dec4b280f30f921f1c21085008027001c4b1800312d20ecc23285f3002625a431c401392ca0b2c07987cd0f9e107a006c187191a12ec09f824107060bf2004c96b12c600fc003800918ce257c34c85f30b0a10b40018217027200342d58952801b18ec2c289630392252c34c85f303261a140ad400992d20564001c963000e1a642f986fd10be25ac004800302ca1b842c6400392d2217c003896311de1a6400184ff098a11d44ad8445012a00344b184ff12b6025405080210026009c17283148043258c05084ff12b6025442f84750d32131422286fd11de17cc278810d0286064c11889471012040c3ca867d00760fe42b88931084d003600685ab0b52169c009877915060d040bc400d8736258c27f895b0d3217cc278810d0286064c1188945128e202433e80250ef22afc09982d7116e02ec34380b900d201bc0a086b702f9000e4b48d6910be1afc64e800712c600fc477894b16ea10cc34c85f30efa2f5c5c38c0112be2c0c51a809507ee07ac15e82ab110630340118003107a1ddc3bd82b105d2004c4a28947021a050c0c98aed0cfa03bc0128b3b047a2404147846508c20b5c10780211912355c4fb858f0a4a04ec5e0808f16ba089c08b819f063e207466c84030215000e011895f12d2217c37e800712c623bc34c85f312ca0b94134839b07de24f41dd81790a1a08f44f58779157e057c2cc8533026a04cc48d821f021a050c00184c9101212e400640098dfa258c4778699001200a42d485a700262a0c1a084230b7e05e44a28947107624042de815c8053002442f86fd12c623bc34c85f30326313c33e8685128e00944f58901005e009448089eb10be1bf447785f30052093429983bb12621f0453640298f16217c37e85f300522a0c3ab857f005500be2df883b133625e449883bb150e14cc2618add005100ae0a9858c8013217c37e89630d3217cc50085030a0a004c06581930d0a00244868901005220ec3ab88350b1a2a0c3e187c1051500a647786990be6))) (q (q (ReplayFast.packedGroup 6 0xf340b08c950b0a1bf4000839b1aae20f434c85f317ae0034576868309e6043418c82c7095616ac2d38911128a251c1c7827d018e00b464484f70136077c05189f7048e0fd448f833d08a630942458cf7001e100c1a7816906be345c42c8ab10c6a0a8415d400f9ace003c2f98d791af6019c472854911d1003e18f8bbf0a121a2461681e30ba2164c31e803501c6079c23b807f0552035c0de8183025e06ea006c00919b21afc64e8963007e001c4a58b7508663004005890701020af4441800319de2e1c4b2821d160607ac1558c0d079a058451a80010736355c34c85f30efa2f5c047808716ba122c1328cf700260fcc0c981a70d0a096415a800d053e0b140c28485001e0862009c6bf193a2dd45eb838f04fa322411388130502065415d400f832209540f4400d800e1df46008963007e252c5ba8bd7011e2d7464e8a35001233644b2800319de09bc1a2804a80172f040018969080632744b1803f000e252c000839b1aae00244b2883d19b233bc5c3877d17ae002c600839705563034249801d079a05840068aed021a0b1c25585ab0b4e0e3c13e80c71912026c12383f5002500360048cd91802001c4b1803f170e0e5c1558c0d0efa2f5c0058493003a000c67783cd02c200044b4858f080635a464e894b0736355c4b286990be6003c581805b003602b44a289470ff60fac00883f3032619f43518999063e122c67b81b302222ac400689f6802333641e68c9d12ca33bc1c7827d07560ec4644822b13ee091c149831e801f002466c8c01000e258c01f8b87072e0aac606877d17ae002c249801d000633bc1e68161000225a42c78d690d7e327451a8d5712962dd40478087001e2d742458d1704ca06cc0df8cf705f60a02006cd17037e3222000c00912c600fc003877d17ae300418a800d15da01d40008b3b178225f2000c963007e0024000839b12ca0c5433084e9026a133411b896908fa0c941a7400192c600044af84ff007e2c04003894b16ea10cc6008009062a00345768075057a2e1c0fd82ab181a00741cd81e112ca1b3466c800319de1a642f9877d17ae0f34093805b0dfa006c056886708e205844b48d69128e0d3c201832f064a2f04016838f06aa0fcc0f6823f03261d543ab86ef12520a444d5836d001e114c1188d16801f1afc64e8cd912ca2dd44b1803f170e3004047808716ba2ac413284b319ee227c02582d08003258c01f80010006002418a8965046e0042000cbc112c600fc0048965062a001c11b896908061bf44a5839b001a20f434c85f300022c0c27f80ad10ce0b6c1ec834f12860c94198802d06aa0d4c1c780bd082608fc2c383f312121d543ad844d013a050c02a8bbd074602d40a6856f00762f1c1028145133900064b1803f0012259418a8007046e28d40068aed19b2000c4a58b750be61df45eb8c01011e2d740008cef04ca33dc6008b8715da07ec1558c0d079a252c5ba86bf0efa2f5c64e808712d2100c6b4843300ea0af400e8161073607844b180a10d3217cc4a3801507e604d40998143099e13341a78943064a00b41aa83530cee07d42c38909089a015428480b5056a089c25982ec8003297c00780070efa30044b1803f12962dd40048315001a2bb45eb808f16ba000c4b2823712d2100c66c843300ea0af45c381fb0556303400e8cef079a058437e8a3507361b3441e86990be600541f981350266050c26784cd069e250c198802d08ca0004192857f15520d54226888703ea30fc48480b7029a08bc2f785e71439000609a8133099a0fcc20186fd12ca1b3418a883d06e6031c00084f712a2114c0378909029201e46258a4700ca02f44c3814502da221c05a85a2802b33bc1328cf716ea1afc5eb8c9d170e021c6b4839b03c20e3c13e802d1912089c197881302d20a0468b84b30096070c44f8769135a0d6c069401192d20d0c57b82151212254a007c965124e1b3418a883d04062134254878303e207fc585400d92c6043405289128013000c4b1803f000e252c5ba84330d3217cc3be8bd7170e30040268263001a16140048a01128a251c0088963007e0034007895f024e0a1408a40119aae18e408583db1ace104416783ff000a1c5414181fd00fe190c14d86b500da00444a983fd15760a14274843d12120264576806b1782345c03a8061057a151400e80150b7233bc4b18c0106b20bd418b8c8918620e745ae813d09762264292889f081e2ac41784015822a257a008c6b512c600fc003894b000a000c31c8d671aae16e46778b7508661df45eb8b871802327409383ed0dfa241c1ac8d17151a020418b8b03057a151464a8883051e048c44c889f030a121410c819116c22ac4207824516ba2f04618400f801a1a744b18007007e161400182630b7233bc4a58b7508661a642f9877d17ae2e1c600863902160f6c6b38411000a1c5414181fd0c861ad41ac83170cea0af42a2801d020a254c09c8abb09d210f468b82a3001e2bb45e083c5191201841ce8c31027a2d7425d8525081e2ac4259889f030a121410c81910ed206e4612823719b5003e4b180390be605ac2e382df14f60434125400992c60024007895f09e20a12007c009000e258c01f831915da003400182630efa2f5c6008a3502720c3c00a83ef1576005c0088963007e252c1cd83190d3217cc27f8b1b0fca22fc48d8685001e) (ReplayFast.packedGroup 4 0xfc003894b16ea10cc600800b16020fdc15e8b8703d60aac606801d12be00041cd8d57001233644b2800319de1a642f9877d17ae049c02d83cd003602b44b48d6902c225144a3834f0b1e0fac5e0801107e604340c98aed0cfa023c3518b5d13320994194400b9782002466c8c01000e258c01f8b870016252c1cd8661087a2bb40fd82ab181a003c00a8c8907be17cc34c828503261a1433e8965000633bc5ba80131332067c177817f027e0dfc14a4013801233644b1803f000e252c5ba84331802002c000839b0cc210f45768075057a2e1c0fd82ab181a00740018cef001e005464483df02c2004c6b380610be61a6414281930d0a011427484cd173a28d46ab89650efa2f5c24580171562345c10b841508ca08042e685f50772096417182b5006e069200bcb8700c22d841628185090a08640c881e91af235ec4aa88e511c60df41bd84e5184630c45ae813f19ee09bc4098489022a2c0a00ac00712c600fc34c82850be6252c0a1804509d213341cd8661087a03cc00489650072082410580490732173444d802d0a5208cc16780b70ff9004e1a1800c801f002c0018969068600361cd84e90fb61a3a005cbc10012336435f8c9d12c600fc003894b16ea10cc600800b120e020415e8883000633bc5c38965043a2c0c0f582ab181a)) (q (ReplayFast.packedGroup 3 0x2584000895d0086000c4b2877b10be25ac175801e8007257400184f312c5000e4b6800301a2241c021895d12c61a0c0028589195e0c642d3894503121bec098400584c62c3a001c01f12d60e841048ae5021a2572000c96b12960004002839b0012000c5768965107a252c4b1810d058e12ac2d585a7018e2a3c1fa809b071d000e003877d1802000459d8963007e2f5c03a8bc112f900064b1803f000e002c4af8003001200040068285022900364b4847d06ba099c041815903ee100c1cd89630be619842748285018a003409a843d099a133c08d814300ae016402a834f023a0a9c01e83eb05fe0be417b400192c6) (ReplayFast.packedGroup 0 0x12da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x404000800a000008080000000000004000024008000000410200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x404000800a000008080000000000004000024008000000410200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x404000800a000008080000000000004000024008000000410200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 58, 87, 98, 101, 122, 175, 183, 205, 207, 219, 234, 242] 0x404000800a000008080000000000004000024008000000410200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
