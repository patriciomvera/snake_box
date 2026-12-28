import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da39452865)) (.fork (leaf 0x18628c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb255d2b8)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12a824)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x106605262)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f23c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b452825) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x17a2744d895) (leaf 0x146685286))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe05b924c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc588af) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x11161b434)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2444688b) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x159eac556))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12c8a8)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1722644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd9dac248)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b45582d) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12266)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d638c5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xca58d240)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x1005f93f0)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe5dc4250)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822c4578ad) (leaf 0x63e))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x11762726c)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(finish h)⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15623445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x102145) (leaf 0xb6565234)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1c22844f89d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12b826)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xba16c2684b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x109e0c264)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63b4758ab)) (.fork (leaf 0x16224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc6d8623e)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12f8ae)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe2dbe37a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x114621440)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19a2744680d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbf57723a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x87)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x103163) (leaf 0xf75e725a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xdcdb2362)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xce595242)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1035ff260)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x11ae2e26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4561234)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e4748b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xeddd4254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762bc558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1328b4)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239454869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4d82302)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12781e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2744888d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e821) (leaf 0x14a864))) (.fork (.fork (leaf 0xe619431823) (leaf 0xf55e3258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de39c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023c440871)) (.fork (leaf 0x1da2f45682d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x10de14266)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615429843) (leaf 0x121812)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1722a452889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd260)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e27c4d897) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe6dc638a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x102a03) (leaf 0x118e2a26c)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1d239c638a7)) (.fork (leaf 0x19626c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8569236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844f891) (leaf 0x149862))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf15db256)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd7da8248)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x1622b4558a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x10ae0e264)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc8589310)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xff5f725e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1458da))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe45c124e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x115623444)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a473869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xf95eb25a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdf5b724c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x110619430)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x122894)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x620bc1682b)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1318b2)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe9dcc252)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63cc758e3)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x138840)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ca31452865)) (.fork (leaf 0x15224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb355f2bc)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xecdd2254)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x107607262)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc3d802fe)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2402803004003004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xfbdf025c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f63cc71873)) (.fork (leaf 0x17a2744d88d) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe0dba24c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be35c4f897)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x111e1c436)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19a2744688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbc5712e0)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227448821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619431823) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda1ac32863)) (.fork (leaf 0x15a2944682d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x10d613266)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a625449883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1308b0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c4781f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xe65c5388)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1be35c678c7)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x117e2826c)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x15623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x11b806)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1822844f899) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf05d9256)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x124818)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x151872))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10a60d264)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc758730c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfedf625e)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe35bf37c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de39c578a7)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x114e22442)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e2444788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10114b) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5602c)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf85e925a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12681c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3345688d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10fe18268)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xcf597242)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x103e00260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1298a2)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de3ac738e3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x2022043c871) (leaf 0x11be3026e)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb5563234)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x14227c4e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xee5d53a8)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc5588b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3b47586b)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x11f88e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfcdf23e2)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe25bd24e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e29c4782f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x113e2043e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d80a)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdc5b1360)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10e615266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcd593242)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x102dfe260)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3945a875)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe75c738c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1da3ac668cb)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1378be)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb956b236)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x110a1f)) (.fork (leaf 0x1c22844e899) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xf25dd256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722644b889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd8daa248)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x133836)) (leaf 0x1ae31c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1a228448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x120890)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x128820)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bd))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1368bc)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x11e88c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x72064)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12e8ac)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744d88d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc5582f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x110e1a432)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd159b244)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2b45582b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x105e04262)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xeadce252)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xb155b2b4)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11de34270)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12a8a4)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16e2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x106e06262)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d239c54869)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d452825) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xfb5ef3dc)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x146685508))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe05b9370)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x111e1c268)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbbd702de)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c22844e891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd619431843) (leaf 0xf3de0258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12581a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x20238440861)) (.fork (leaf 0x1da2c45682d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ce12422)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63ac658ab)) (.fork (leaf 0x12e25449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xcad8e240)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x130830)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x14227c4b81f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe65c5250)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da394668c5)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x11762744c)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x13623c45883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb6d66234)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10416f) (leaf 0x109e0c416)) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63b47586b)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfe5f525e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe35bf24e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x114e2226a)) (leaf 0x2023846f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d239c72869)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c848))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x4f01e)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea19431825) (leaf 0xf7de825a)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762744d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1348b8)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xced96242)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xda19416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1035ff3fc)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x129822)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11b62f26e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb4d62234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e899) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xee5d5254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x20230440841)) (.fork (leaf 0x1d62bc558a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x108e0a264)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x10d18f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11f80e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xfcdf225c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12789e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x113e2026a)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19a2744888d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbdd742e6)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023e440879)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x10de14426)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a626c49883) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x121892)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a452889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x1025fd3f8)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe75c7250)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1a233c668cb)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x104a07) (leaf 0x13783e)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x1822844e899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf1ddc256)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xba16c2a853)) (.fork (leaf 0x1622b45582d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x10ae0e41a)) (leaf 0x1be35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120810)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xff5f73ec)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe45c1380)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bb))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13683c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11e80c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6d05a)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12e82c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f63dc798e3)) (.fork (leaf 0x10f19b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x110e1a268)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd0d9a244)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x105603262)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xea5cd252)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xb0d5a2b2)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1388c0)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x139842))) (.fork (.fork (leaf 0xca15422843) (leaf 0x11a804)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xed5d3254)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123896)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62b45588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x132834)) (leaf 0x1aa34c62855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc4581300)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x160eba572))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f63cc69873)) (.fork (leaf 0x13a26c4681d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe0dba372)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc5582f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x1358ba)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2b44688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbcd722e2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf4de2258)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdbdb024a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xf61cc35863)) (.fork (leaf 0x1da2b45282d) (leaf 0x153876))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x13625c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2540e815)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x101dfc260)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xe6dc6250)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1f61ec2d83b) (leaf 0x11862926c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 61 [45, 29, 125] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15626c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf0dda256)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de3ac738af)) (.fork (leaf 0x110197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x124898)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10c16f) (leaf 0x10a60d418)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfedf63ea)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe3dc037e)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x11562326a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 28 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xc0d7a2f2)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5702e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf8dea25a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdedb624c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619268)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x122814)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e003fe)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc738e3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x11c63126e)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844f89d) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xeedd63aa)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62ec578ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x10960b414)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x14224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc658523e)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12f82e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe2dbe24e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x11462126a)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c728c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x7)) (.fork (leaf 0x15629c51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12d8aa)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x154878))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10e615428)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xcdd94242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1422741081d)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xe7dc8250)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x1de3ac678cb)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x11a62d26e)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1422744c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12c828)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1422644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd95ab248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2ac5282d) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1a22c448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc9d8c240)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13a2340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xffdf83ee)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1288a0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61cc2d83b) (leaf 0x116e2626c)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 3 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a473869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x73066)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f63dc79873)) (.fork (leaf 0x13a26c4a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1de2c4578a7) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x11161b268)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16a2744a815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x105e04406)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xeb5cf252)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11e635270)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 16 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24d42d5872503de1122251c7c109430984174449f8d7e2374403449d927e112c1eb449b91fa18ba24cc3e307ce125e442857b113e1256378886e879b0b541e6447f926a19ac2c2847e890724ec17284af0f82135223fc935085e22142d6446b91fe18ba234c2990a6e14c2233c18302f6060414289030c5e00042ac828888cb24dc2ab85d088c70a6429b85810a61117e14c85590a6111760dc89870365114e22986a288b70b2c163829088b322944538457829624da22ac9390e9a1d3c308861911b6235c4a584538c8e11463228448889f1d044f38744889b2384471829e88971fc43f9828888931d443a58292888f1bfc44a873c84db155c3f9853084d309b41348284886724ec11283c8883737446f0437986f2304a20cc3791821105e1bc8c0e882b0de4606441386f2302a189c313165510461898b28881f0c4c593440d86262c92205c31316450cae1958b1c88130cac58d440786562c62202c32b162d100e1958b1486a70d4c57f440186a62bf21ffc35315f50ff61a98af887f70d4c57b43f980162bba1aac355153d0fde1aa8a9c87eb0d5454d43f186aa2a62068c0d114fd0cd619a8a6e87df0cd453643498692298218ec34914bd0c665288319063a290a1f4c319147d083e495820e811b24bc0464073925601ca1ebc93f11f60f2e36a881c87930bcc17143b384ea0a121cdc5df0a7616ca1ccc5170a32252a1cbc6bd105e1bb2030c06105090e3e61286d7184d0de6603800118110dc6580854116050dbe31d863d0c7e190414987670ed2252a1b2c147126d03c6497832501e10d763fa87f705110d6653b8a7906af11fc49c435395e60a6457a432b96222c4c192c55d127d0c7e580897516050c6e5968b2f022b045409089350afa24da189cb1f05622c82182cadf15ba25bc55a400b9546002c191835515b20c145478a9f155e002c1aa80d115b20c1456d8ac115862ad45558a9d06ae2a32182cac9150a25ac543400b86b20d741aa8aa106462a4c1a98a83066a29d4195831306360c7c19283050016377c6ee8a048017002c5094305860a2882192c32514550c7e18f8a3886370c6c524431386262962195c32b14cd0d765518ab286b30d5419180d1158a2b1c55a8aa3155e2a7c548835794fe29dc4b38a7886330c645168295145d0c6618c8a3086ab2a5414d8a96864703441a98a8081a30d541ab8323063a0c645298a55149a29045218a3d1462034451743578692298a1aac33514e10d4e1a98349065629921a9c33514e50d2652d800314b90cd6534829714d50cae189832314ad0c4e18d8313148d0c6e18f831b146d0c7e192831f14510c96192832b1bba376c501432b80162842192c305143d0c8e189831d14890c4e18d831314690c6e18f831b144d0c7e18f83231bb6376450043238016283a18fc30514390c76189831914650c4e18d831314490c6e18d831d1bb2375c4ff431d8016283218dc30514350c661898a2306320c6c6ea8dd313f50c6e0058a0886330c1450b431386260c646eb8dd513f90c660058a0a86272864182c92f1429002e4958a06801300244d7800a85fb00244d6800a85ab00244d5800a856f00244d4800a856700244d1800a800f00244c5800a800b00144ad8006856300144ac8006853700144ab8006800700144aa8006800300044a98002853300044a88002852f00044a78002852b00044a68002852724c44968946852324bc4958944851324b44988942850b24ac49789408503002c494800884f7248c00542799212002a12fc90700150976457800a84b722b400542598fa6002a124c6eb000d091e374800684771b9c00342358dca001a119c6e3000d087e3708006843b1b7c003421b8db6001a10cc6d9000d0806356800283ff1aac00141fd8d52000a0fdc6a7000507de352800283eb1a7c00541f38ae2001a0f8c56f000d07be2b6800683db15ac00341eb8ad2001a0f3c567000d07962b2800683c7158c00341d58ac2001a0e9c55f000d069e2978002833f14b4001417f8a56000a0a9c4a7000d0516251800682831284003413f893e001a094c49d000d049e24d8006824b1264003412388d6000a08bc4690005043e23280028203118c00140ff88be001a07ec45d000d03ee22d800681f3116400340f788ae001a07ac455000d0396229800681bb114400340db889e001a06cc4170005035e20a800281a7104400140d1881e000a067c007081a0012066c00708160012065c00708120012064c007080e0012062c007080a0012061c00708060012060c0030802000205dc00307fe000205cc00307fa000205bc00307f6000205ac00307f20002059c00307ee0002058c00907ea002a053c3cb001102861cd800881370e640044099843e001204bc201000102560fd8000812707cc004408b8202001203ec0fd000901e607d800480ef03e4002406781ee0012032c0dd0001018606d800080bf0364000405d81ae000202dc0970009016604a800480af0194000405580c20012027c05f0009011602e80048087016c002404180ae0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x4040f089c302a20c9449c893f0c7a23f43184101926a04043398938820324ec4ce85cf0a4e169c107825f0c6e040428b44bf806600c401b8035005224d425f8673127112fe49d899d0b9e149c25f84771271145e49f88fd0896133641089e7104912fe22486f10e49097e12f893488b3130c2668502861b1d842d242b5927e23ec225882084a7049409f85048423362c15b8d8c801f00cc0078035006e00a41298935110a181c49d899d0b9e08441ca4253806624d425f8031006e00a429385cf133a24ea108c477127108364c281b0801f003c01980350062013c01b80270052009414a8629126a24dc25f87d1000624fc10889370006075c49a893f02a211641928517061a04fc442856b0abe0834149421183ae054422b81af08b2145c19282531272062c49d847108ee112c24e899d0602221449c893f126a0ad410884b905261b5c29d85a7057a16ac41282cd0be617d40f788f511de185c46d808d0a561692314c031006624d425f80370052149c2e7899d127514a60eb85288c4f33141668cc68c4335546ab884110860a4a2d2c5110fad0b9649d82e513360b822d0c57b10e1167664d8cac8b1315ec44f86f10b7d158e68582b31a19003e014800f0ac502be6d580ae8ac724ec172899b05c1132e35f893c871724ec13982e0856b15ac2d2855f055a169c14940178efa14b2007c0330fa2005c00785a11269005e0198935110a005a108c2b507161292079c5631b6902be2b18db2802f24dc3e8800f006624d40278027004a005c0f085890b390066416882b1295005e49b87d1001e005c0578493006624d401a804f006e009c0128211099616242ce80190de21c94224820f03ae03ca007c033126a2214007408d91ea23bc4a5400f801e005c0198035006e000c14a808c894b208c49f408d926a129424980af0119181e49a84a5897e24e429d84bc871708d41238720861b19ac25784d6856b086410d8720811b023449a856b097e24e425e847108ee14dc14986b10511023626184cd042226dc283400f801e0c3449d400f800600940138037009e00d4019801700520ad42e7800f015e24d4442893709261bc4392874b00320a4c04681d703c2132c10780f2841b24d433586208313083430340f38c6e07ac25240f1927e1fac048c8fd0aa62072046c93502a2115c19288a1127e1fac43a8917036619fc2d388fd1049006623b8938801f00cc49a8885031200a449b8035056a173c00b80af092600dc00d800d03ae078404685670122169400c80f3126e00d40278037004e009400e8295001e24fc07888fd029a0e2c31385530c6e07cc40f44cb8982132c28246278006189c23889388c4f24fc47e856b0896209c11a829308ee24e21cac4490de21c920c4c025005224dc15a804f0066009c0188037015e005c2498035003a006c007800d02a2115c1c581890b9e24d433584af09ae04fc44289350cd60c942e780030ad6157c3108292831306bc0c48395011918862c285da8c13244c47a8691124d181e360893c8bb724d42d781e70b59169e3038934855b0ab449f455f927e1b2c11a82ad903e27dc411425f83de07ac2d5421189861334282420f8b4e24d200bc033126a005c2d08017015e124c0198935006200dc0138029056a157c2e785270cfe06cc34e808f8fa2110c2b34073895611b200bc609056a0ab42ed8937015e124c0398033126a00d4018804f006e009c0128003003e006c008800d12760b742ce81d704be02343dd808f0546005c1528211041d182615a8033126a00c401b80290b9e149c33989388c0f07c40f685aa841f263449e86c1041d176e2c482b5005200c401b8033126a173c29386731271173e3e082e385c624ea2afc55f12761f04171456f920615ba1cac0f101220e5407945c18546263415245bf90e227e443745a99b3e0ef46d045a58e621cdc392456b8e4627ac39045698f56252a2b1cdaf05aa36c212fc5270cfa19c42c485a1126e221448c86f103c2075c2b587230e4a1d3410f825f10ea1cd4399856684bf0a54006835d0956097c26d846d0a1623042b444838ab6207203ac6930ae101ce2b1803106ae120c2d28033092624d400d800d0b4224dc0eb808d011e005c03a80728b4f074c0ea85aa8b4b00cc49a8025004e158c02785890b3a168624c893a8b3b115c450857d127d16261f1893a8afb221437885608af3112c465457191fa15be2ad862e8a8f1dec2a3456d9222249a2b1c03106ae00cc49a80370ac6149c33989388ad71d3c44487248ad318cc0f182928acf13fc4e4850084bf18dc317825f0acb23e44a54563927600a43e082b505c5157e33584af09a9145e49d87c1094f26741714483806624d4253804f004e0094241855f0ac5120e4b484a70de200cc49a888500620d5c01b80270052145c24181dd126e15ec44f886f13f221c22b1c935126e0774378888508ae228449f856192321fac43a44a3894624ea2afc4991275157649f87eb07ad14a60bd81ae890714a433584828a8f1de4144415182a224da2a2c14503d60a4a297c5d113b2174a296c2e1127514ae3a6874f129514a60d9867f0a4f13544e484d28a331b5c49f45178f82131e172893a897f19cc49c44bd926a16b44ec85aa868b0d0c4c68344897724ec3e0826b05c512e639f89eb0e79129e49d802904c20c2c1f182e0894b) (ReplayFast.packedGroup 6 0x1256442849485cf0b9c3e848e7852a108a471c297010e01a2458c29700da099c034456d801215b2457c7d1071522b614b80728c130024304487d90fa223c438439b873624d21cbc005072d09b614c826c91532b7c2898adc914f135c4df84dc914306c44be81b4913b1a6c00488ab0f9e249a1a2c345127917562ea89368c2b185449c46138c2624e230cc61912711a8e00386a28baf175c49b45d98bb224da2dac5b512691abe00086ae856f0adc4584809901224f2413c827127d2086410893e91330b54485481d903a24fa412c825127d0fb617e83ec85d70bac49d42e985d224ea446c2e7127512a614d84a8840700041014461800611823ebc2b30fad0cfe19f893c91130a6406f4573856215ca439c29700d100be14a802e829b053449b4347868e24f219ec33d12790d0e1a1893c86830d0449e439d856e0e720a4c149126d04ee09d8934826b04d449a40638006018a098c131126904de09b8934827304e449a4531853214c20fcc00703f1202e405893c901b203449e45ab8b5624d22d9c5b3126916b62d68934901f203c49e483b85fa2482308c009124d11b6308893887ff0a5c23643f380120fca1fac63d0c6d0d261ff834915ce2b7456f851286930fd441d83f515460d2455d8aa507e2147c1ac83ef063a1dac1f48a3b12be28f241dcab515722a8c1a445f3998a17cc6634133826624d2411c8fd0d3d207e49b80ed02aa05422f3cb630bce2d9224fc49f12791ebe3d787b31295201e44b87fd90e627b4435476b8ed6293a2d4c5a91b491fee2d48da287eb0fd456a435986b229ea28fc51f15111fde49c847b0fc5174e2e989368fc724e431f86148fab360444c8d8284af31dc12b8c788fa72ec43218bb28f8724e431e853b0c311ef65f6869917d51ee65df8bb113122eca3dacc770ea631e23d8c493010e18ba170c2e112751eb6453893e8f53098417982a68f4b09bc173473388921ccc149414f829e24da3d0c8db11ae252a3cdc26105cd1e66173899105c11e4e44f867510d511ae248846a8f1f0e24084836c8f131be421387228f0716042c382888efb07040d84777830606041424311861e0c4424884fe8edb24dc2ad85d0883b03d407e872087f316542cb828886a70a5420e42558b22162c144424d9276095412682e086571bc443f872a864724e430c89d10c290c7e49c88df0a721842032c065012e0a12189c5530c7a18c2068c2c9058a2522005c31f0eda0c4c1958335161e0d4c0058aa301a22aac1fc83051579002e1fc830506462b0456b800b15e11db618d8b38863f2d345a5876d16760c7c59e476d866a2c2c204841108030c6c59b433588021db41fa8ad7066a0c8c561476d95da0fd45698ac915d62b7c4b88adc87eb0cd455f8aa306930c64553433586320344556431987ea1db43bb833506921dac18c477786b229f23b6c51f15151dae525844514991d9e5fc800717f51d96619800518691d6e62086f518851d5667e87d119fd1d166bb88871af116a62d48da10cfe367a2d4c5a912790fde6e082fd1b850d566e480091b950c8e0688ab106aa147c1918a8e81a30fdc3a2835901a11d1628f8a8c871f0e3c49f473f9272237c29f86108a4b24dc0ac804908ad147e5428493150d052e56e8adf0a4a147c149414798e232146438c7718f231ac4cb8c6280cf24dc0a3806702951cde14d82908e6b237c46947338d761caa398c63f0c7a112237fc75d12951bb639e8747087219dc149875712951b8612382928cef1d543704617927214fc49c88df0cee185a375c87313de21b230dc4770c351ba630b89388dcf14fc30b46e59082209a371cd550696355a370c75b05251b7e44088708dbb24f4123821f1011108e256842308391b6e32e86d9895612b414446cd8de221fc43846c1926e227c23286c10da21ae2360c6750e791ae623282888d5b24e447086128d5724e40f181d30c25193649b85d50c9a03fc14946a98c92191c295460f8c1e24e2326c9370ba207542ea46498c92193422446a7926e1a4c2aa85d08d4b24dc34985d10ace153c24282928d430204148469f919627c446943b384e20eca34ec86d13ba21d2346c8fb0fd6232a343c7e30fca0a222d7c5af1269079e49b81d303ce174a33fc8ed12711976281865d0cfb143414946758df61bf4144465d8a06049c27f4659876e0c841d84657900e24f2328cd551066355a322c7b10f6a0a4a2e8c5d1126d18ae0ee810508b9168e2d1813712f604c2314c5fd0bf2252a2fdc5fb0c02252a303c93f072a156c47e844b103917d622482930d621ca22f9c7ad0f520a4a2d8c6f70fea21b2019c9770299003e0078033126a24ec49f83e30afb22542be42ad927e1b2c15685a5906a20ec4a545658a8e232a2afc7ef0fda0a2228bc6f70e4512fe5b48b7c8053143c288808c801f00a400782e4856b121431941019372142201bc6d5114a12e201ac1fb03fe1c8a007c033126a00d401b8029052a003c0808885056a221434987d1088624ec183830b133a023c2e7848b0ad60a240fb889f09710e56349848b0ae10ad649a85df0aea14cc2d841e18da60ad2080c00f006624d401a803700521a4c49d830b133a023c2e78485110a0e52018c8f10ac9009e0a2814109a5003e0198935110a003a012c34d1291003e007804f0066009c0128031006e24dc0148295097e))) (q (q (ReplayFast.packedGroup 6 0x295e31f863294ab112414986bd0655294e29d846c94a318fc2448632949f1f2c248844309fd29362158725144a03f44de84da949711c41ff4a4992760bdc4464a478cae07b440741b5835e25ec0da4a45885a1c9407f85ae884310841a94a438a9e290631e8634947f07cc0f28634947b14244e28502947721fc51cc6bf146f1c8c07c872a946b10ac28684da946724f443f87d9143d28c628584870a091e3e1bb878e945f10bc445872294571eec2178a2a945b14342a24a2b88fa19cc26a4a298af6164c3be8934944f156c24889030c5d289607e80f909ad288e23681410dd12886285847709b1287e49e89d914012876227893e830f061c0c683648f5b1eb41c4873c943718d4319854f090a112250cc8fd13ce1cc42248a178aa618d250ac17b0cfd284e4488a1190f621d2507c6670aee19924e5c3b7139504ee49a813512e604ea506c209058e0a9a505c42506a51336266893e94131cf43a0821b0c9915fe2c1857f0511281e2138352940b163c44f886a94070a4c22486cb0e8d280649e880f101a1af429e829293ff203411a865693fb14f430949fb8fba1f7c14449ef8d6e1aba4f5c5850cc9279e242863f02cb18dc4eb863282bf057c0b2845a93b320bc4188292806724dc019845693970ef446649c18b0a220443b49bf935e26ac03785c0820f00e4083802e9377039c09c49af82aa056422d49ad81de2222098c13112f204ca4d5c15502b20a42375c585110a1baa4d4c329134b0edc1d8467f83ae070408281ba877b19fc1de893c8fd308bc11882848fcf1f9c3f4828893471f9c36786ae840308040fe881c933b189c669499b9ab2147a4c8cd2f1a9524c66978d44882b347c67984149247332c66e4921994232ea48fcca11969247663e8c92871f0e3c633491b98a6319a3b3cc5318d91d6e3b3875a92332edc5e54913976e2f42485c40b174124265c68ba0920f2e345d3440388062df218dc31b16b523ce5a08b5a91db0c6c5aa47bd96822d523b5c7651ab6248c6a147658eaa248c6a347558eaa1d944908d208eab1d5469847658e8a105448f8cf48e8b1bfc48e8cde8dff16a448d8ccc8b53104c48c8cb68827104c4898ca2882710144858c94880b0fbc3de8c7e87df0e3c3b28c68871f0e3c1f78405082630721c7c38f18a90fbe24683ef12122f8a246c48d120e2f32246c41b11e62ee220dc40b11da2e8a205c40b0ed62e3a205c4030e8a2dfa201c3eb08162daa1f5c31b08062d5a18dc3fb06362d0a186c7b705660c32034c29700da05e403440738ef611c414b848d00e50e4e1f5839286330c64498435986322b3c1ac86ff15c90fee18c83fb08362b42108c2110b5124a649485a8925b0844496498b925224b24becd531acd25de6a88d6692eb354c6b249719aa235924b7cd271a7925ae6938d3a92d333a420c49679986335a4afccc119ad256e6618cd492b3330466a4957993632ba4aacc731911254e63a8c8892a331d4645494f881e317a1bccbd706f125365ec8378928f2ebc5e14945975a2f0a4a1cbaf178925065c28b988017002c5bb493380162dd2498cacf07f50c664988319155124c65528aba86ab36e41aa44119b6e0d52204cdb91b7910066db8dbc866b0cd45af43e9866a2d72005c33500162d821a4c3e916890cd64988401082210241a48335161924c61f48b48925f0fa45a343559b760d52079cdad01e516a66ce85a8925b366c2d447fb9b321fea495cd970ff508466ba8210925335cc10846ed9ae21bb2493cd6f0dd9147e6b6851e924b35ac28f49239a5a1d564908d1c883333ec20c441799f2105a2b1ccf70ac61d5468245638ac6344a490c91f124233c43aa8d009243158c687491f99b62476664891b9966246664f89139922242e63d87bd98ca1d961c78c50881f308c207440d98421032203cc1f080d1d6e60d8404871f104c3ad876518320e3c61447658eca30da3adc75b18890de65f4837887fb2f9c1fe43f197ca0fc23b3cbe107dd104e48484130ece2f7c3de8bee8ecf1d9c5fe49099792241e5da88f3973e23b65c5876b96f61d165b3840b96a6100e18d8b3e87f72b8c1ac431b8dfe0c6c2058403160a2b841fd431b86362cc237fcacd08372a9455b431d947a0c721fbca3b06390d5620d835507ee371a1aac3551b9d106e20d86ff07ee371237fc3551b9908461088d890e8a35fa108c2111b251bb63768d870e8a35f2376c2111b21147e28f8d850e8a35ea28fc2111b1d106620c87551a1110662b18d16882f105c3aa8d06882f158c68a4415882a1d5468144158ac63442207c40f082a0e3c61844158eca30fa207c75b18991036206840f071e30ba207c765187910363ad8c4a880f101c206838f185910363b28c3a880f1d6c6244405880a101c1c78c2a880f1d9461c44058eb6311a1bcc379080a1ef45fb44058ece30121fec41907fa1ef45fa43fd8ece300a1f8c41707e21ef45f943f18ece30021f7c41507de1ef45f843ef8ece2ffa1f4c3e9081e0d24584840687d30c6c59a435986b2103420283fd160d0d6618d8b32863b0fc428f835907de0c741f4876a8a87150c49c46778fd214e429844538c7618fc320863d0dda1b2c14984390e8219dc37f44238f0619d4144843f0845046e003845281bf0a6408d80ef01bd1b9649f86cb0dc90bf617e890d124123a649d82f30f35) (ReplayFast.packedGroup 6 0x26ea52ec75114b92bf65608a0d0521213e427884b104d2bee47e87eb11a92be635886c70d5d206e40d882495ef24f429e8af58d6e195a231c2890abe15642314af3926a0a243c1853701ed2bc606e80fb0a0129ee53d893a95df24f41498a010d7a091c3954aed91fe2a6a575c35708fa0a92574c50d085628d4573c9bd09ad295e2428a5695cb143c288894a95c70d5c23e85c093fb2b444de89fc95c30a4c21c865c941324dc44f844304aa2822023c50b090a1412007c00f008e00ba56cc3070fa2112454b8a02830f24fc3f588fd112a154c0c38824915b122c4564ad38ce610bc293456d91f215b254ac307113e2a524fec9390c7a27f2568c9390c7a14f43744abb8daa20a225ec935111614fc25e46dd927a10e421f8293051214e436e4a7f8cde19e42954a79926a10bc44287830bb50bf644182fc94e7227c221873c843f1c9410f87228a9324d42bd836a8a6b0a2412a85490a69294e33d86730366041449a41eb88da07ac30a4a41927219cc5294a2992721aac5204a198922159a297c52f126d23de36882889177078c2e943998f9e0e643e3862908c1206e10e881c8f87070408981b28daf24ec115830705c1177e2248a7905251756192814c8a2b325c6558cbd14e5134622482930d7a1caa1cdc8fd142d0dae49a85df0a760e6c4da85b48563075c53f418783e618d2038c93b1576223453287d109a2071c0e08939126a01c40c3830b0562075c0d7811f022a24fc3f58895110a21c2158c9371452227c54a84430e7a28242e885d510362b642f0856d028a185446d88d70a55051609481450a01067647b856c8333177c1494187957622345328939127e23f450b8a1880e313440e0893506d624ec55d8a6505c62234185830915a205dc0bc87e90b1224dc45d81c7038224d42c48199033a06fc0e28ad31272235c46d87d1031a063c0c88187031a24e44708ac1077a283415887c3052201c422685c1012a03445558167005605420c3cae1090a24fc47e856d0a2a29bc3a08747088a1b5c0c38151057a02840684ad382f62a6c47e893e95a32b4447e893e95a32b445694acf9ac617ee69f8d488a2b1d34567852b0bf614540a884450a012b8622487410872280c49f4adb844e088c5554acf8a561aa428a86a289a324ec55d888d159e299445089371452134240dc81b127d2b6609f81250a01134649b889f0fa20c2c54a864d088613445044acf92762aec532888d0fa20b8c1858acf130a05dc0bc81b30fd22b645528121126a221445d85be95b324dc44f8a950886164c3a884d114112b5e2458254959f2aec56b8acf15a12b5e532888d1272286449f4ad5890a159a0b4cb6302d22d92569cabb14ca223449c8a19127d2b4649c8a17127d2b3e47e893e879b0ee41e64acd927218fc23d8358951b0eec1f649cf994a125665c8cce86b324e430989cf0c290ad6224873105690c66245862e860b0c64182835886d72aec532888d127a1f8424a836b038e07045488939126a237c4408617144627fc40681f3052603dc5148115126e06bc0eb893d0fc2237c40681f3143224fa1b5c495127a1f8455d82e3114206c449b836b0b26227c36644d1819a1a9224ac93b1576223449e87e114ca1f44171887f09a22b3c0bd898502ee05e449c87e911be2a6c5668495126e227c5464acd8366071c54889ff144611245668292959f134455d888d14ca24e450c893e959b10e450e4a8d8b2616fa50cc7d1151a286454b4a9183822a4449c44d1927a134446f893889a3134449e4acb85361122563cc5718d517de5b185f716c92b1649a810515792b0e6aa88491aad2b0603782cb0b812afe5b1815d16c90b6666282d9198d2af649a8291135600ec09d4a618ea2298255dc2f7127514d61ae8534957324dc2a8882503e2176255bcd331a91125645d8494956710042084a99926e1db42ad8a9895632d8c2f88b64955f2e245c8442d8ea210b2299c7830a6519166628645198d15b644d856c87eb153c1fa46b58d6a1aba556c22d04520a12555c17702f20a12554c1d1036527963a089e50e852a9e21c8740954b070408281b2951724e431e8a8a8b1322142c44aa196c617b45b24a9f982a062460b48bb912a24fa24ac11f020a048449a8495110a22ec438449f927a1f8443f853d093d14ce2998530953b23fc248846b03c618ca54dc8d113f2233a54cc0dd0bb12a5e3e8844f087129ce4b3899d12d233944b5841714e52a1631d8a84952b1f443a08442942f18f450b4a938d7e0caa268c9390c7a14f437484d10c252a4629f8934951f070449a81c70dce24e2546c89513ce280a545c939038e0704374853b12692a260f686e8873b059c1ce4535851214d42984a8785120a543bb4a858c82252a541ccbd19a5193606480c301ca1932540c1dd14ff047c0d7410780a2041a53ec93b05f20b8c11382230eed026e04d89488d93112414986c90e8d29ee17b82e294f31af43934a778a720a2207bc5ad01ee16ca53ac78310d929ce4b88d2514da34dc538cd4d1ac129be36a88950e8d0b6e16d829094db262c49380f312561004057841094d718fc1494a698c7e12a2533c22d04521dda532c93b111a264c1714a6397222e92530ca5913ca2972216c42d14b5297e442872494bb10ec44f874294b722144f0c72513c21c9a52cc43b113e1d0201bc443006d)) (q (ReplayFast.packedGroup 6 0x541d98217060e0ae24b5cac915460c121ccc4390731106620c896e880f10644b543f187e2101a1f4c3e916e12d1619a8b7292df2d144b74745968a34e220ac5631996338a207c415153e0c741b88744881b103454f840f18c12fa62068c5c968f103462d45638ac62d1a20bcce7082d19ee33d89388d8f03145f446878d0e2fc2359c6c70d65302606087f5162d2d4e05d8b52966b12bc59a4ab9957224fa5fdc7bb17f50f2e1e5893e952f09cc49d49bb937624d235ac6ef0d6927f64fe893894a719a45294a7d860e2a5a340c98714f9140e25786810a1e140a50ac3df1429268e3bc89a28c9f1be432744638182118a5bec35116f925fe4bf893684eb05e413a88e2833b1f240ce48f3925e23ca603c6990d161172602c885043d300e35f887f0e4530063e8888c97ff080c1424bfb88fa2fea5fec42b0e512fee35f88eb0f192fe629b846c97ef19cc39f4bf599ca105a5f4cbe912792fce028802e97e30a2412a855517cd2fbe442842f0e452fb63b788e115d92f863b78be097d7087c1494be993b214f44044be78a7214c2589c7eb1625193e21e864e86a710f41a94be590360a4a5f1c69903692f861ae88e1131d2f7e231828897b30c9c194828497af26944d483270509118e05c80b508c52f4635f8a2e92d325a44b54bcd8ca224fa5e5c3eb080612fc55f8b4e93831f6444a89c09793333c5e2cb4719c2158a4d8c4d91362136a0ccc5e303312f0e310893e8d6727ec35986ae932f31dc4cb8c789247248c20a4bbd92920e140ad8456977319446a48d2b1a652ede221874087c30f8449d47ef8b2a1fbc4354bb58de2221c43a44478daa111a4e9c63313a618c2525c48f14950f2e44a83ca821b04340888284975f09544354bad973a1f4c5d28bba964724d42178b228f732f043dc8b9d17492e9e13283c50cb12e8e4ec88248dc700bc14240259aaa355c371802497432ec43258bb296cf24d40e081348a83112c5b340e981d2150449a4b7d869e24fc148884116f92e7e5a28d36973308541614b8f8cfa141a419c833127d25961048964931f23fc46a42bd857e263c15e4965854e259415049d5927e209c4ea8820971b022415f4b8b8cd211f426a4b7f91c223525bec00305252dee36986ae96ef01244bf496191be23520b9c937029a25840a7417182e205cc0684b75910a21da5b5c87f15dd2bd645283d68fcf24f414487e715e92da634c863496cf23ec46a4543926a04dc074c0e90a8624f25b0c7b519012d7e49d82f704de29925aec8fd11951f0e1f187c296b71f0413082ea96af2d8c5b2816f02ea0a4233ec50b0cf9113646f844d041624f203ec13300fa04d204cc0990521283e3478a0e9163021c4584a07822204ca2bcc8fd0af1160e25b8583087e281a14ec29d13320a7a5aac93b094226543cd4b538fce27ba5a6c7b70f7e252a58bc189162e1aba28ac3f7161e1f546438c99190214521a4c37116a224dc49a8b3d157e0d245ac8b6c94db0fdc536492987ee24a23b2cb0f0faa0c7454f83710ec91d5658787d506e20c7454f87551a8925a65878968882b1f54587841493370fdc4cd492587ee24925a5c3710faa2c3c18e8a9f0eaa352a2b1cb0f0ac524be1b8892e8eb72a7c3ad4407953e101a206ca9f0819253e54f894e87d30dc41f44b4986e20d2218dc31d06e20c6a19ac3710669104e18e8a9f06e2104c65a43ef86e22a7c18e83ee871f0c741b88a9f071d242e1b8831d1215106e1b8831d083516a618e8a9f06e216a2202c31d06e22a7c2028c9291db0c741b888ec891b0dc418e848c88070dc418e840287d70dc418e83ea87f70dc418e83fa860b0dc418e830488170dc418e840b174d2506005894093170fdc4c5421187ee0842496c3f712591bb61fb86ec924f0fdc493496f8faa25ba4b5c7d512d5105e587841688332c3c6758418968f1f546914b458faa349241dc7bf10752d0e25884b306b92cd63348b34809f04cc0278138823b046408e82849683082c1798261053d0d6e1ad88870b7d0d4e256859106a5193e25685911415192e327864b05252cfe183852c967318fc1914b37927e0a4c4ec86cb09492cd6347858f0cc91ad636886b496671dcc3ba828892ff05244bf81509663098422d85c085af110c452873c85a30b4416b8948965f088c1138284965b23fc465479b92760bdc3cd4b2b91fa156c31a4a05922e281256fc2f70b811e663cc893a95bb2b7c2898adc939f327431389ce965324ec1f18432964f047c592c1d7036d2c8e33985ac909335544248d5696430c741b883eb097e100c2f38b50894324ec17b84a0963f0fdc6a78acf12fa24b44938b0d81e624ac0578b0c963b24fc44a881d0da22c6a18cc68b06312c6e58b8b1987f221aa58bc6ef0de60a2253ac88514e92c5631f84850c612c4e1f383df0d3d2c463788870898f24ec11282f9094f129c2634b0b860e098415c4b0390fe21d2499c7d105c9002e1b8893316062d3c5808b0b00152c0e1f4800a96032afc59d47d59a321fe468d437196021f545808b0316220dc449c4b1181d224d23eac93d0a862c0a1fbc7d5127d0c7618e843107ed2c3e67787c119d92c366df835496170d2419a4b0983ba2a92548c5e71679071e0e38a9108d92c1e46488c310392c16091811709fd2126424884705252bfe49c863f0fc6049431949bb82aa) (ReplayFast.packedGroup 6 0x33363dd844915252b8606480cd1999011e0238ae099c703245704ce1853626aa66fc0c501963332239c473115917c633d81b6843b087459045ed8bda17c41494cdd819a032c33e85091372011a66bc6d104a927164e28508999b24fc4ec8827099a1b2c2a982929177240c1e5473393c210ac399460f85360a4a219c2610865079e0f3860f03de22ea59fca2f167d26c647e8a9a826726c426d8431026532b666b8292988b06f40e681b698670e3c48e4bcb907220fc4a54b9b927e33341444b8581d204e25bcc343127d2d162248c4496431d0c4dc8746963f10fc50547598eb20a4a587c1bd1553073c0d94aa3837a2aa254fc63d0cf929b63138922936b03cc0578ab2925724fc69f8d4913691f5649580ae814f029c49d476b96f22a8c5e5456398662de45518562881f30cc5518b79081d1d966568b1e8a2b30cc65685148eab2de45518b208a3f32b453643f796f22a8c6198b450ec90dc66198aa316f22d143aa431d98662de45518b4507ee0dc43ea8b0f153e0c743b5851e969730cc5bc8aa3168a2d2a48ecc331239255e61989568b3b30cc2ce431b95460c6a209cc3315462de45a28412871f2a8c5bc838e92172a8c5bc890a88372a8c5bc841a8b5330cc5bc8aa3168a16a2476caa311d912365518b790919100e5518b7908050fae55183ea860b2a8c18244bf96f212fa205cb791546102a4a0cb791281002e5bc800b170a2e6a079ccad01e502be65680ae992f30cc64b4b8396f22e0a5c0cb79170132666198c9899b70fe443b4cd78d96280c4dc874299ab1a2c33e850582021412666c55f0ab22072665c44913c933263e5843f0e791d5e22986cb13721f1c3a187571509330e49f89030fb21aa636a882688a31aa4228852a89bf12bc33e84de99830ef42364a6b861e14b2444c63d14d5101607188888687240c5f840eb81d62222053c30b0715026e1a1809b067e029c1a143ef96f230cc55183ef123a265c2024b0d995a24b45864cbb8fd624fa65bc26517b9201e4438134886b1fac4034421886a108265ac9091227244c1f848238fd6208a659c8df119932be43f87e110d90c5618a83f2932f265c6314cad927e369c4828da88f732eac3dc4ca392721d2c3a88449194311dc64fc5451511058648b87eb11a5057e0af816101a12a2626c89b309b910760f98a8881fb107407e89ed0e51326e2c9810b126d151623685450c2926b607189ac992b24ec17c82e28f271e4c33a85c30e85324e5cf8d4c8b4322142d049198b1e201a133c9190eb501a6043826700d1324648f8922991f1b2c3a1496d858225b41614c8d83b206d24cac93b05d226544464c8b92760f7c53d4c898cea2792641c7c105d531fe5518ac915ba0faa1fdcaa307f531f622187cb0e9131ee5a38c6e98eb24ec17b888c98e71bdc37c828898db0a1404382b898d324f443f880e87f70fec56e4c6789221e7a625c30718952e8644b87d910e127a625289e91049289e3498a26940f24d401c8a06828f32140a38c7718f21d7c62b8759174231961f88bbb179d318615c89990575317e4e78bc4982b156c41446ff8fc630522b1cb450ac60dc454f831d0dfe338a1f8cb4507e1103e5a2840e8eb72d143ad43fd968a0ff24a6cb4512990de65a2837887df2d141f7438f968a0e3a202cb450809317649f88fd17e11b8e55686e298b718f431f829284c7098c62ac2130405314e3f5889510e92fe649c847d17f101360eb81ae805f01340174c5187ba0ac2626c6930ab612143174baf913e2eba21ec445087a0d9202cc2c300b20ae2625c2f304c20bb2624c93f11fa156440d4c47885e24d2622c44f0872280a621c8e10ede233a620c4af0cd219923f2c7e517cd2abe5df87b90fa62aba5b4c1b3041a2da2325c64b127117fe5b185ff16c91d7e63b875f18f1293e5278692987f1a4c2ad8638936b35746af86511a5624c22dacd551aae210c61845b38b6a26d42d94c3d8cf606c2074c0e9127111d649c847508d930ee0028292987319ec34c81b6986f19ec2364c35824214a25eeca2f11952f6e1de83b711a52dc6044830b05711486291842b09a5146e28d85210c412d165ee867b17b50cd65a2833513062d6219ac33516e1260e5b18b6516a2260c5a74c33991e28bc6464c319aaa2df46ab4c2f912a24fa616c93911be11b2615c4b3141530a649c88e108fa03a4334846c984f0f6c1358a7a867b082419e439f877a0e7c46948098d9e10fc144479d927a20244f1880c896f124c28c879d062e0ae225ac4b5096e0a22612c15b02ae2522611c47307fd308637a82e2983f1f4429649db90ea276c4354c1d87c6047c0dd4c1b927223841ac4bf9927223843398bf898332cf4479893516da2dbc55f8b4f0f79305e0e0820d841a06ca50cc93b0442286260ac1eb0525304e47e8a1714d618d22e8c93704aa1742608c93708861db2607c63f0c7a2b62606c69903ae18ca4f5c9170d1612bc4f547a7922e0fe434584af0cc915a63d385689817225c0cc857b0bb92fc649f855b112e20725b9c6850a1e1422517c2771275239e05b88e694330bcc17549898d6e28ba3b6c9370d261db24a3c4790a16136a0b3c7cb143105860b0816708b5239e3c188e691cb239444c4943928e250c5d88bb3175226245ce496f927a237c32b413f9272237c511401589ae04fc26a40118022)))) (q (q (ReplayFast.packedGroup 6 0x1ba26c3c48b09fd00de3e5803692271f4c4894d85888230aa5b8c5190daa2dc26c1c44919592e361858b8c9b03279c6bfc449140610e42274417999e105a6bec67d151135ee0898c169af320642e94d7797d231ba6bac43b0e8518de2a7863d0c6d35ce22486c90876279212cc25909fd27ee4ec89fb10492e361e28b8c99bf0a244fd85390cad0a364838d5285070a0c14682be966f156c40d4047927e23f4570868b19be011a354c93f11f61aa2200c40108212b8649f8ae1166d271e04382be8c6f18dc4e38a429ae32eb404c45eb884a0a222f4c5e90bd6252a5c5c7bb084a2e2a6b6c3050f793516637827f990a2e0213ec2f305c5043613e827f0219020e0418872964b04145924d378d3206e2683c4430d26059a65fc939170e1f4c6834cab989e308a654c26501a20afa64cccbf19a5308e3b387b5190102be6ae80ae96b712c461148339aaa20cc6ab438b92760c1c1c549eb9276261c6a2466b8cd627aa58fcb5b1275253637984ad163d131e49d83e3098d1ace05b80bb0d6510364a6840c86f30de4206494f929a253a5eac379129d10260798408880303cc20049579932255a5c1cc9919552e0664c8ca887d30fa45c14335866a2e0a1fecbd507f92dbe5b78b80920b241449f4c4b8442312a5c2c359170931d663a893a99f735b449d49ed93da24ea67ccd37127510ce219893a984f225467c4c09984e24ea5a9c3e705c5239e05988e68d8f032c3634b17817630224f4c0bb01822c5a456c0b716a51d7e3af893a82fb0ca40be42fb879e0bea3efc7df19f5098e23888ac81fb27a449f40f581ea03f2102c20504c5160e37985829adf0d3c4d54c7584d631d22b7c7630ec22a12247c48f0d1215ba6b6c26b05ee29925e5cbcb1aad35ae49f8559117534866908d54907320e46ab4d678d1219921a1c343127d35965dd891293db09ac1e447218e5227b43904d5b8ab218c2677c6d519dd2fc606b8288938b121c25446778aae19da32ec67d138a197228fc9710a3d1a6e34d8610897f12fc48349b584d628623f6c3df0fd9249649389251369257649380ae8fdb05ec6464495927e240c36987ed17e10ce624a8416866f24d419b8339026f04e44ae81369ab319ec09d434986922e0260ccc19170124761ef891c8ebf09cc1ef875e9aa71f4c5dd4d51926e2d4455f83ee961324ec13082f305d119e648688830cf220ea581c67d0db2136a504c48b141125ae4b583fb16122ad2559cbc51ac234cc4938d49042235740798ab28f671ecc22849ad8d26023a4b9c4370a111fee3f08b02815f084449280f30ff610240578354868f0d1c49e43b5820a24da1a3c34712e60d0217dc37f076a0bec0e583ec8207040c4d6461f8d761d2c394461d9112187c30e881a9a97157c3fe44519272114453f86149a8f279c50b82928d570f9c1ef88e1119907ce29c881083db24e447086ab104a07b40f986ac9a8b0c1c533838a9a87270c1894d3d84960b925b4cb690cf6185269dcae515111cde6aa8d570c420d441a787369a6324fc365821d104d1b0636886d8821b04340d845d18ba234c4360417d820605f259bc0cf0192033459b4d39869e0d1a69bc30b1119344e3a28d4c923b0c1c110891c98f306f40dd4c77950a1f1c229475f9a2624ea3accc7718f21d7c3ac4d3184aa0b5e36882d6906f20dc5724ce999d21352692c51918c1325e59e8935126e2d4455f8d2496c32d8464b4d2f98d63202063c0c7129134b6612813a8a2b318c3da85149a4f098406882c2843b091c10e4c6d84aa1ff25e9cbd307f90406023867d02012db65b68b8087670ecc6364c819902325a692c7bd097d1cce3dd87329a4721c44ef887499ff1bc467f4d219a0a355a2b9c553106214f431e85729a3f12fc5c94d1d8cf60d5c2934d1b95922b742054d1993760a4268bc4bf12113456130845b07e1344e18587989a23154c42184cc99bb121466e4ab39566343e4928d0d8ff602ba685cc5918d51ae649b82550d71342613082e88df7124c28445d18df624dc33a85570ba1341e484826697cb320464b8ca4979f1afc63445ed96c62d945ab829b0bd9145663585148d4332e45e443f185860afc10a86a081332f3c1f840598586016404c4217956a2b2456e890a8407085c101475b8fb22c0a246c48d0eb529c655c8be48a3f29c428f4d05869e0d441484d038fb21b32399c4490e653406215872499ff1f6467f889513be2c0a67fc8950d99129e253893a99fb329c65c8627199d315662a828499f715645f34cf98fd6245c67c4b858c2a184c33d8b8499f316145ba417d82fa26b2324c64908a1017602e833e99ef238457d491d84e60be4176438f927a1afc43f88eb0cad095e1c783ef123a095c6274cf58a7231ca5bfc7eb122e23ec5bf491b92362472679c6d1164133c647088cc99df19d466446439762190c5d94093835e024c0d8437186e202bc4cd87fa99db24fc47e8b9a83b307640d74ceb99d60a225bac6f116e933ae14a84228a63155429845db926a10bc44285da8bc714fc2364429926a178c21485ae95c3275c5704a098fa224dc12a84430d26023c35384850cea2822674c0f509b1193649b864d14b122ee45d893e8fcb162c2aa87e486871b541a14c23891e308a673c7d10616011a672c7bb0d7e1c8a4dac2110ff626d23e6c87f0de221da308c7cd0c21) (q (ReplayFast.packedGroup 6 0xe424f9c8d313e623324fac1cb13e9041e11681068d6b1dcc35a467991b619e23b8c77116b50b9e3e082e685b30b646624565816e030447d85649c07007c00d81628043008c0108162848724dc1218241042a26ac0a64a11911e2842099c4d90cf604ca700c8950f9927de44a89f6809324dc024815100aa02f26ffc3c7078230926fec45b12d901863f08dee805b025c016806099671f846594131826224d26fdc93d0fb6237c50f4d7b877a0a7a5bac89f16e903de07b8dce99df24e449e8aef0a7204fa665c9171669332638987d6998f0f8c6bd4c098fd230223c7c3210f1d14de49a8783110a14da641c9bd1ba130ae3a8846097e3069c5f84b8f85ea0bbc6124b738fa2265219ec71308921c3c00a42db9a0a0cf414842d9998e0b6416d4a3192760f8c53d4a1991be234a505c93911be27f242dc28918e61b64212821f0cfa135a21ec43d1271205602584568a4b24dc0ee852481a71e5c069421b8432086c39345378a6e2c8a3f1c89f1995152e17b806d053d14ce2a585328df311243788d0114a919764d98726887b11dc3f144218df20fe461543118dfa3322092c89519dd034e49d8d6907c624fc3f58b79126e37ec05a87790ef6216c4f98a2f024a215c2cb885d01ae1e0c06c80d3104e03c449a84210f8610f449d83e3045629ac188830714310c462488b7304560f8c18886970cba320c3db87bf0fa216945c7465d8f86087c33e8b0309ae26f449c443d93ca12e42248c010f8224e45298014862319741888c83043d108649d8d6907c602d434c81dd19de08ac18882e914321f0410f865c824b24fc3f588bb145e27cc3bd8dfb1bfe24ec6b483e3127e02d440a812505ee29946774125927e1de451789f30ef6216c6fd8dfd1bfe20542a98d690fd62de449b80b519de1094192893b07c6047c05a822b07121b642108a0b088a10f41388125046a091c39483071905049633e82931462049464184da9bff24fc3f58895104d37f649d8d6907c60bcc11282e29bf724fc3f58d6b0a8d37e637f82350e5537de680829290b735a437c885b19d937d649d830f05d121be0a7804306c91d863b0886e92f309c40a4c97902912fde3fc8321185e2c42151c2cb05450a96152835717ee24e26f9c8df119d37c65428164914f229c26e84d706ae1f0414f4a6b94d624ea6f7c87f0d3937b635b8b7a98fb229463e4deb87b624ea4cdc931133537a62bb809892df14fc4b74de7950a22626f2c14d064a00cc6f1c68b0c5d257669f8d351a9224ac6b1895c9b9f288c20e829293eb0bfc1bf476193ea21b237fc21b048e20821b7cdcf0ec20dba2b7c9390c2a15bc37f4dcb8cf6070426a4bab926e04146e54aaf97222eac5574de18042006c03f845b057d178e49c86730bc5377e37a82e48f1b11f43dd878c9b471f444464d53910e221409c4bcf979e24f22bbc3fb125e2d645b68b930816354c49c4169924e05a21b5c9350aee0daa67cc42f111616da54ec68b15393036324861497fb1c4c26b451598c62fa428a4bcb8ea22ff2093c12702c92d5e1308cf889bf032421584de9227106c4894b0d9796355209bc137126927be6278da282d3245c58641418da227ba092c141024a30320b1cb6316ca2d5c49a85e7126e05a40b14ddd86d20d9c49d82f704c20b8a6edc6f1112a2a326ecc78310ed23660ac804b006519b6555804c85fb19b446c82fc951b1b543e5873c86ff0dfc5464dd784d62f726eac6f1110e0ddc6294dd391fa121431c4dd19272237c30948998f422262518c7d1061e28c26e7ca850ec60dba2e5c7bb085e134a2d7c42f0b5d11ae192846a84e31a642e5420384e2080a6e6c59d12b1372e612814e9b9317dc2ff82929b8f07a418a4bd1950a18d24e6c7bb17a1234647088d08a03141c4e6850086db047c1f1836c82c7058c1484dc5927a195e44087e10cad226644c894a8d8b1b1435745cb864a172c1b24dc38786252218ac3c30629337e4758cde99b7112c5bd483990723552176c30705d92eee3f0898e94fb1d4453e49f78de221fc3ec8cda851b2e1c5c8828d12711ad63f886b491a323444fb88cc87fb2eec1fe4d4b87f2352a6e0c2ef0049275e31f861a894b209c4eb84a49a8b2d1c6a2451598de145232fc65f0cc621aa6dec42b0a1a135a28accb10a292e2e2598b8a97c3245c5f042f185e20c044ca4dbb82ba11826dcc42b09ad2e1631f89ab170936de47e81609b6b232446387fc803b00746da4d75846235d26dac01b003e2af26d9cc8512ad1fee46387fa9b63085c5364dad8de21fea536c2670fa624e2209c41314d9242e49c890b1b5936be33d862a9b5b1f4c133471f8e3e21d228acc4f0f6a315c64289570a29150e09d8543186d36ae33d847d08d936a635f872c9b4f24fc3f58a989b2718bc6c98634840708a41014ad78d2624fc2ad820115ae18ba6d2caa11562360a6d1cc630f6a246a54cc93f11fa24dc2ad857116562a646c9c1291b25368649d87e9014d367e3dd84250ad5367634c81b4975b2e445d64b1391fa2c4a6cdc6f10e6536662c78917140a19a45a18d669b2f21d42df859106b9364e412881b147e0a4a65fcb9d197d102620483549b23149c2158cac8f5b11143d64d81873636026bac22f1b191a262248d748c6f1a2431b4b8d84e62e326c7c6ef0de6337a6c6c7770ef9362e1448d898a72) (ReplayFast.packedGroup 6 0x1eb40a74813902635e2573cae709b5177657884370bb9392e49686ed0faa0f9620083e508111556447887b10ed11a62aa84689c931bd4174464b819e192a373c9390ce61b9a041caab010505260a483649bdf1bd46f74e478ad212a2722c937169e179c65a4e43955e2f4a717c937020a38ba28bc87f0d6e145a720c6f71989175e0f881e50bad38fe28887c70a0d31e608e804c83a31f04532404383a231e2020c041008604d271ecae91c510c561c683149b0f38bc49b4c75884a2c0a4a9c3251c211ce639c8c5292a325444a9899718dd0a3649c8c7515920c1460c828d192e361c6654c7d8daa31f2608c8a518211ef61fd87bc9c77062419f4c75930e38ec1fd8ab51c7231d2703c63d0e62381a71dce3b1832361c1468c97127606b40c08183127209cc29686f10fd2366271dc30b127538e6185893a817f02fc03f80bc9c271124703cd0109a120be49e86bd105e202a6e3cbcb0ea210ac7094d87978e381c04c44b58da212d265acb5916d912d625a8d870511202e405893c851b24e45c3828d02f632d2592c17b16490f4e1e98dc683ab07540f884cc9c6f08ac71ac91712331fac48c41cd839a076c4a448ab88861f3c45584b8980b10bc6024bbf97522efa2d7c8850b5d34be63187b51a5d38ce49f87d9112e2092181c303058a25b24ddc9171375183e2ff860e9bfb09846fe49bb87f226ea671c0c3018a338a634c67d10c130561158b1e979f225c60a48dd927a23745e74319927a1f644ec82930d7a31a20cbc905064a065c18c4e31920a0f144694e2f81da05544b14e2d8de235fa715c0e9026138a66fd850b10c1011e49f87db008d368621c8da090c319a47104247848e0e7242fc85f10c22dfa2d6c5ad1269039607287469777245c5dd4e278526222424486389c4b24d421785aa995f245c65749d188e231ca23cc7cb14dd078e23c81e2901f0c944b1480b901e27444054d158a7e16da480cb8712251a462ca87de8c23240434888930c2126ee33a8b18873f0c1c68a4381920a0e7a01ec935070224d44dd89af08b600f409d4e2388960a2436886af0e122c824f4c7f10da227a2710c477151115fe49a857f1647222c29f8b229c3f0ef41db89f29c3b0edc13283c5076101e6045807912c5205649b81591029386e10587a88407081c1014b1f860e2c7a601c26114192716225898c8b5b10bc2d641e38a161e8c4e240eb884a300a070c0e101d5074e0e981e29c331a643458aa496d72dac49e4e17927a0edc6828d39068a039c1484e158a32317269cc93d041234e2151c3b715f901be03782a296cf0a444d5803b16cd384e4f1872483c7078c3744b37966e24fa708c937135e258a707c7d1132904a631a81290c5d2d5e5ab893a939b1bc44e64a2b945619cc23e89c90b9512f649a842f097938364f38a17056a32b24b1c937029e258c0a84681927609cc340460f8bee183c0b14e0b8b0a15ec08a804d126d1296252893e9c13225433a88709c0f05ec5d6c939170e2eb21f6c1c507d9370e3f08dc285b317cc00182d89c0b24e4470847d0c2937b617b8b30880b06042024de994a2112265acb9d0fa632d26eec2651199370e46f89f29137224444d8a848273309409c496f911625ba394c9e30e5136863a8844e9b1f0c943174d858f8e37c262ac93b04560e2a1d0c3bd0742234a553c751154d3026604893a986f24f429f888113fd2ffe49f88950d512c663f5889510d5059e0b381ae888f088422340b3816e02cc4e5c7eb112a2c620b3c69902cd25be4b7893c931b23ec46548a3889227642a9882890d32f143138cce90bb14ec2244753873a11dc224472b8fc21cd232ec9351936163c09d89af126d182628d8b0c8a8724dc22188a508c90fc64b682c109261a2c24d43d591460fc2178c3d505e10fce2388a8887e31f3c304439d8cba1caa19bc5190daa25b20b9c35f02e50bc618483f283930724130893a839307242c2858f126e24d464d8377051e24ec19b893b04c20bdc56081c90b0a24d41bb8c9b0b1e24dc1de83b9131a0eec178893b06122652178c2f1184a04dc07480e716620a441ab806d186e315219dc3bf1b850cde17b8afc85530f141f8428f926a039c0aa8136839324ec17b82610b0a24d41bb885710d2326c2c7893702b2007409b8ddd01c60a3c2c2893519360ddc2c7893702b224ec13082f7003a07240e5803b10c2217443489df077a0cdc4e5854306ae043c2e083f903fa2d543e8830706121d1c068875307060e72147cd85051e0c244ca428f81c607240e5893b04c20ddc0688383067601b414787e916aa003c1548bfe9b0b0bdc56f82a700da081c3f48cf1801e0a1219dc2f716820a740c4833b073a1d4c39589b30e4d315649a8377027204d419980e300721fa462a4cdb966633c23b5c5470d190ffe237848107fd1d563aa876b12692b5e6f58658930319ec33481b087d30fa45b1833516922cf459d898116c927766c7893c85b70b6c49e4913922624e22bbc9dd15ad14ce05c85328807100c2bb4a45880637a226fc0c509bd2686522893487bb0f746d04689818a1a2246cc0bb19b504364d0810c8a6f030429b412581660492210c0b308410246048893e8fbb236449b41418fba0502662c7dd1bd90bf63df82fc85e30bc449d458d8b1a36124dac9b512752dfe3458c4096b71dbc5bf4391985e))) (q (q (ReplayFast.packedGroup 6 0x21166aa88451aad2d1e6588cfc965b1de459649099b66265c4844b0987f6391459e4221844224ea14acb4f0529245613f8915132f265c635438992760f8c183822b05c90db6115838906d92c0e34c868f035d0afe1e28273057d2a660bd8a5e93f7347c54887848b5b24d444585ac930727ec49f43fb87f62db45b789830f7929c60ee81ae8293052449b4a6d92721f4c63246df9c161b7a525c3e30af928a647e88ca93e324dc02981dd00cd25f65648add11d925be2a3898c803f0c1c00f82151bf925ae37a82e892cf0bdc4b34221860e088458449678f822b4a4abc7a1011a234a4a8cd1716021e22169c15902aa0e7a167c26115f908ee4d582cf05a63092119c23304761c9a25ec6730979251e5d283fc860b0c145b68b6f130635b214ac29516b22dbc7228b3d1ad925063c28d1f167a179c5d18b3a86f325041bc492f8c7e381a18dc295063524566438b809227321c5c14909990e255a483cc85170524065f48c7091e72d1c4a848e7968e31c2472cba917810fa61f48b9491b30fa45cb400b87d2002a19ac3351729232619a8b968fe70cd400547558eaa241a3c4c75512111e163aa8b9287f70fec479477d87f624ba182c30511e51dbe49b80b5018202e444b86b88333032c0cc40dd81ba24fa3adc10516cd100e20189008cbb161432e46fd9b4e24da041c00d010515d620189128ad71fcc538437586ea15aa234c57508d11bce1158dee8027004c49d43d3871a0f4a202cd11127d0ca619484048d9b25bc49e46ab8fb23802353c30b011d14ce06085328d13030c344464b816e236223dc48908f511ce3ba8472815b1a6424980ad0a11184648a8610824b02d40924421816e108229bc0b90a6d050637781408b1b1bcc2c645b7818a192a0ccc1990a7616da30fcb330d5515de1f3893a8a0f245c65944cb8ef6292a1bcc94306f1108e3788a0486f3390c1bc441f913e1b320f1c6fd03c50a56182892e83c710fc473419f973a1f4c5df41878922240c61f41478c7e078a04cc9170fd62d7202cc0590ee61dd41fc88c716fe24e204ac01911c9016604c893b07be0e2c49f893901320a543c28095020a01644618a2f112a36d40d3889512760f7c294852d162a061a04cc9390dea0a5404c87fb112a24fa04cc423167a2d2419a878512760f7c04a896b18322e5c5c38aaf0016250c5e38bd3081a04142948bad01322fa44a88b91173a2e9437a82951ad2016414c88c31192231c66c876f196227c43ba8773145e34ac0a3829500b2231c0cf86f5163224fa0a3c41f030627ac5978c63189e2ebc3da8c6f18ae051c5a88c9718d6255c65f8c8113de2e0c67e8cbd178a259c4ce8d3312d22fd449f8b9f0ab222546a78b1512fa25740c38a490fa62e1c55f8bc7156a2b7423e841308da36bc564441f9b5606c214ac785012a041402c893b07be230c46489f1052a1bd4118822f044a35d43368777036a06c43dd89390d3219ec23e8a57145211b4293873302fe10ac4268d92852b025402c8785118628bc49d83df020a14a449c852d18aa24fc6178559162a061e3788ad914fa04ce6a18e0c812b01643ba8773126e110c12a889f0d4d016646188c9099624fc04a84cb08461e14517876f0ee61dd44f888c71192230c599813300b1025649b85770d26225c54c4059820a24fc6398187020a0a5449d83df0efa363470c83a7075a0e8c4f5893914ae285c21f889508922ed456c8dad1c1a1d0c170893d0006146404a828f00b2107a0c3c7bb0db210944a3893f12760f7c49c81870db224ec49c847d0f12141a0c3c47d071614b43c487d1180e061c44a8b448a0f24e423e83df0362301c0c1818114522cbc3dd84250c3e2c0a20fc93f068e0dee44a875a82671e142658b331186232446389f10eea1dcc517893f026624ec1ef8c5482670dec21f893f02260a5449d83df112a29b434c89c30f8624e436c847d062604cc1ef822f0eee06d2099c0a70cea34c433e850715e21f045738133083e03a430e86128a0f19f436c850694db044c49d83df14da08946ba894d0f76109436c8947030e215c6cd4a6d92760f7c49f88950cea061c69886d919ce14b23c4c7bb084a372a265cb330f1224ec32784ca8f1324ec1ef87851192231c3ba87730cea2ebc49b81050a51132e0bd83df056224da1bdc37b110e37542658d9e88472fe459987750ee60a542114785926a2fe43ba877316660a5449a84228f031e043c287888837106c5364df798c631ac5b045b38b6624d257ac4491bed29c62ab8af492f334145ff4465926e1a64192897881bb24dc23285570bb203745384c4787be33ea275c4eb1afd0f3e49d83cf05ea22325a5c7c111192b2e25280911596385a2b5c88706ee311c2b54965858e25921fbcb4b07ee357a5abc93b06161e6a4cdc2f716ad22c64cd8d0c894324ec18384a111622ab2608cc11126d395e49d830716a92366060854711b1395665889ce8f4724f446f87db1bf60a4c4f186c681cb039439e447b88f618fc3d184a881eb10ac07a84d2974f1a2c4f34ba3957e24da52fcdeb174d0f266398a5e84d32e8c49f40138026003413483c89b4f24fc44b8da69ca7385415c46df8fb21b7a633c90318cd39463dd8bca9c9f20ac15b4e4d9116177a6bcc35706b110ee224844f114a10ec50147038e061c443a04af18fa20ba23d6c93702a2) (ReplayFast.packedGroup 6 0x1b2c44a885f1c5a12941b6805f046a0dd2035c2410d1624fc44a86f104ca01ac3f58d23110a24d4082893d174e10e422189b9127611141cd88fd1afe2b646c9800d07160c9406d824504960b0c4d7814c80d724f4120868b0de224fc44a8ba70872110c21f893b04ca111448283c3077e285c7068d4715b21cec00681d1000a041c2af8b9b126a364c6918105064a221c1948c4b0bea10c423f89af171e26ac2e082ed00d62ab223fc151033604d2093c63f024e2182120c93f0fd611fc21c893b048224f446f893d127e19a450a887f190d11fe120847f12790ece25f8a6c85ab11c42bf4241848205ec52f424184820f7c49d4241848224fc334868b02f61bc444a84450fd6245c6138a0503ae2c6449a8121127619fc60c89b905aa0c940a889af171a33742a98d7e85ab24fc1ea86f1122e284c33c88950cd20b5423883f31a76142c01488d71afe107441242d58de224fc48b8b950166314c44a8b1b1c461b44583424184820f7c49d4241927e33fc49e868b088a24ec613800d126a036c120838a823b21044218c6880bf305449d400d84ca19a425881d1052e11c416a83070de2080c08e848b09be05944448107126a0034194805f032e26a2083c9b5180900361838297050a0034556810717e611c421884a309a90b56334817b078a1fac16a830704ca26a4556852c85ab24f423f887f11be285441789fa848304141168203060e0f140be8e3705a60ecc120803281b7325c334868b0de20c1c132893f088a2fe43cd89eb071629940e883cf01b623ec1778cbf045a09943f581050de219a450683c503ae0f4c48b86791c6e06f45eb861114222ef413a82d5196532fe6578a51052632fc358864a997f0fe448b8664992f325c49e4cb386ae34ea637c68d0de21dec63747a3818a1e8a60cc93f1832225437889350fd622146914caf9206285a64bc26b127e12bc3ec887f0cd233ec0e880db11be321e4178c9f08ee287a642c9171b8531c60668c6892ff111419285cd12fd31be48b87eb0aca272a60cc6f1127e225436a8a1511f61fac5e58d23067a2c825fcc93f126a14dc442858518e6245c3b04a0d82f628325f4c5530c712f2e49f86d5112a209c0f283ca978324fc3f58d6b0ed5186e444861a977f24fc570888902ca122a5d6c3851a4d2d9e0e98a23052528360eb81ba938b1f4c1fe478f84560f6c3c7490f927e271424e81a70a8d21ae2ca876a853f1f0414f483b8de232ba41ac18904160e7230dc61b05251f5e6408912847b19a448788db107507263db874d0e4904c649e86bf19bd042e112886a8153315c5d640a595ba1e1202dc93b060e24d413082f715820a4401d805a813f161449a8dd50de21fac085867904c219a40e482f71582284c4ab87b70e9a1f5c1668b6715c6028c0528131157a03a46608a0c80c7034456f405b926a26ac1488abd08ae02a404f8063047a0ba200dc01b00b62cc2411cbaf104511fe49a853f08fd0c9e0a5890a84070c9c10147638216042458c42b78ec621ec4478835056d2ebe48b805919ed2eb64808914975324ec1308a310cfe01a40bb87e891a32ccc468427d9276098413e4ba3970e345a501c84d140516b649a853f0b592e5644a87ee971314fc67c40db81b636e229ec53d0f3928663ed8a188e3f082c1db82a68e0b1c1438f4b8184160edc14f4ad7818a032c3d1c0cf0f4521ae37a889510d5268e37789a29597221c1bb869c852b0a5429148a98d3e016446a4523969e24dc5648ab515ba23b4454451b8a362f0c2918b0c8b6703a42d9426f84de24ea4cfc93506ee0a3a1f9c66907e525260ac804b00c5228e17782f5171e25241c284568fe3067c5c48aae885324d4442842885770aec4cf82c08f9b24ec1ed8c548e17099456b43b187be29c2151c93506ee0a3c151432b927e003e36886ef001e2254590400f801e07fc49e893915321d3c3a6874b0ea223f43988d470d2e270c34283130f42112423b835881232e9c0488292801f24ec13586ef03fe24f41908b810da237ac000893502122254590800f06561ad413582f7127a24d41bb8109051e0edc4b28ac10eb50cae195877711860c8444a8b210ea237ac70e8b971c1a24e2195c74b0ea224f41db86ef0fe21b4400086af13d21c1c385834712720cac29384770526210c3bb83b1120a209a195c7771301015e1ab80571302149a007c895046224f419083770da204243f8800f159507fe44a87f1172a050446387cd022a28bc0ff81fb117223f449d86d11bd62eb419587470e7a228c0658ba9112a1fc45ca8141118e1f3436881ff065623f46f5893b03f628bc5d687471146045445c8ba297532ea45cb8c0709de19ec0c18c0919450cae36887f111fa2e546f5893b028207ec0ff8a2f112a2eb4173832b11461f441728231118e1f3408a800117521ddc5cb4bad81ca0b9c5e54ba9828207fc5d48b81023e2eb46f58529112a23f47068938975b121406680cb095e33525d4cb95028207fc45c893b170237ac18587a50f82262449a89fd175221fc7094ba9927210f433d86690c552e8e49c843d030226025cbc6990d1606ba5cacdeb086517c62f8843c9727116c5754b83921627ba5c0c937114a1fc4368848391fa120a5b3cadf127528b63c48adc93f718542368a2d1511268e35b89a288cb18cc4e984650c6122a656488a913f5)) (q (ReplayFast.packedGroup 6 0x19a41ef8221079e2924296888d03a22ba4116800d1a8e1e9c358807f000a08b41ef8935020a0c1c0cd81a503be073c05882ef126a0efc19d8b8f06fa04d421887210dfe0e142ea40b197ae02c4249807b0f6226ac1928de504862eb2058c2bd17ae0a2c439407f93d60c540dd81bd114602c41df8ca91a4e2f5c03d87b1064a090a021c917166a07740938053126a041449d8307122e24fc3f588fd196e11fc021893f0d160e6c48b8127126a24ec18388230fd623f465b84af03ba014c082866917b6128c04c8db7017e01fc61781dd126a041447e849309161e9c10083251c220944160407f9bc60594192860b12c6055403f800512ca35f203fc9ab00b601fc25840bf824e245c49f868b1882128c6db89350fd623f465b893b060e11fc2ca84af03ba014c08286690a4a27c41b2845b064a065c1f8849b0c6a31cc10a84e30c1602fc5444043927a0d244b083df077e0f0c1d387a50086228a258ca890a2602f223fc1dd020a3784617847f092612dc15e8953103911fe6f183251c2211fc4b144a383ba049c0298935020a24ec48b893f0fd623f465b83df062a27ac5358a65008608b445182c9077e0af40428bd688ff2e644d543d3955a33c218bc58f1acd09666f882590a1102fe49a81c1020a014c18b81dd017e26ac55e80e7185e354c43a42fb84de3772093c93f112a23f43f5801b122e049c6db88db0de228443fe865f0caa0e6c17d893f112a245c3f581271b6e1ff432a839b0de2284446d8ba707aa38b427e8d8485f70f5415a82410e861414368848b1395049e48b8a97127e12bc44a801b12760f7c3788b190caa0e6c1e9839b122e1bc46298a97095e19a444a830b16ae2234093833d0f821d0c36586d105260bec4e543d399ba38b41618ad905ce292457442fb88e233a2168cc5918d62d82154c7b5186508ee00f829082b7055c0ad830704e60bec1e982a905a208ea228c935137e04ea201cbb30b6e2ec21bac7b504fd0d2647e8a18861b30ec0b142ed989e32ac3b3891285bb32bc27d8312850327bc48f424b968e2f12104cc9d0c4e32420d0c88f10f2393a0b4c54b165d04763638449143e225442a8cac81e32cf45c140d7927e2254661409f8c1e242a048c79d13fe373a035cce71119006e00d893f00d6006c5d7893e80d723846db40338fd6245c5ca80b319b5006e257806b1b2a24fc3458669088a225437889170cca035c2e4886b1276006c1f189b908720534161866907c6053463182611652313c66c89170cca215c49f8c27167a2d243f983491192250c6588b51126a2afc09087b50c4e327469f8ba9170e2ad4714811d17222abc3de894f097e25544e2859d18f6256413f8cbd19a62fd420c897100662e1c6318c4f15ba24fc6138b3d112a1ed469f8e39159215d462b8c6b190239545e287451a9a35847258d5d1a9234cc0238d2a80670b94446822f04620da41b182ef05ea2aac08180330fd226bc6ff89c680371a2c49f86f1112a10e400d82c30d1601ac33489170cca035c49d8d950b2a24fc61389350b922d441a4886b196222543f58bb519fe24f44dc8cd9003619e43788a1107aa090407882f704c22b0463184391a5635a409087b51a7e11140eb881f05da027c0d083d907a2098449a8e3906020b740b48ac101221d6a04fc75b013e0b1c4b2820905020cdc57583bd04950bb6334868b00d6245c33285c903ae24fc61389350242111440f801b18c6035c49d88950fd62ed467f893d19b20f5421c89b915ba34ac6b48b3d16921fcc1a488c9128609844358cb116a22afc33c86f10f6a365469f8b8717222abc1768b3d169223245578b9115ba1fcc4a18261126a2afc3138c9d1c720c041848ac91ada12fc4e2840d12aa16744ac8969061a0bdc56081c10eb627d4048430d956a15d46bb827f197a334c5fa8b9f023a147a176ca49111a23a455a87c1189e1ef4510894f097e18847168955138a14542ba8ac909f223f42298be881e324fc3f58895122e21841f98e2d16361b44078414d860e0532161c8fd1c19092e228874684831444287895682d32cf45a488c9126a2afc5648d6d1a3e1ee456e87f31286189c64e8ab51a36271420689550b3a25644b4811d12e205a46b08d4d173e2fd46698cbd04fe35dc5c38574812300744b28ded0772028c696401b80d619a434589170cca24fc613893b112a1fac1ea843913721bc450881210b9224d433c84450e760c1c048806b0cd21a2c48b866501ae24fc613893b19fe24f41108c4f060e336421c8add1a5635a459e8b490fe617241a488c9128621ac6588b51126a2afc0908d950c4e327469f844503ae207c00f805b156a1ef468f87b9129e08d425182e514420f440d0862100362b2468d89c511e616744ac896912e205a46b08d4d173e2fd46698cbd080602a2048c09111fa36dc25282491036235c186832515ca2a143d086a302ba054406d81a91a7908d6122824b0fba37f20a6c22b05c9006e00f8935060e19a4272801b09ae0bbc218813b1bfe0b4a08ecd551aae0474310401b84c219a422284e5011202f4544801b15c60a44022865c80d712bc03540db888a0c942e6814c80d724ec1ef8241127e1a2c035843f08722e9c4ec80da820f1f0415340db927e22543ec8691094a2efc47b406b9276090449f868b127a26e421c8ba700d60c841cd8293127e) (ReplayFast.packedGroup 6 0x12bc49f800512760f8c49e8081017e047c0eb838900d22a645d48b551336098409b89350fa20c2451886670b061bd4118822f0fd229f4555829901de037c0708c1d01d206fc0fc8357042a196c129820302b607a210ac00507c604dc08f8a0f11a207a2101c8e10d6a11d414441f98c32316c61780cf019a35fa0f4c2611bda2b7c437838301a1056e1b5843a8103020461389348103026405f893d000a0e2400d83d51276098454c8669112a1bc4040800512760f8c49e80bf07121bc444a801b07aa098433488db11ae056c0e782e5046208bc55581030fd2238c1ab828b1a760cdc3a7874282b724ec1f1804b1c1e056a040c0810f8236f402d81eb06ae09d40f4800512760f8c1c486f10fd214b40b0867911de073a040c93b07c61bc444a84a71c1e08c4117808115560d5c08182750fd107a60bb8102839f1f44185815b8a0614ac50e413786e60eec17f83ec817f24fc613893b000a056c0e7893f127a047c4cf89350382007417b8261026e02fa0e7c93f127a24d4002837706da225447e866904c20f8c25786f10d160264706839b1afe0b9c6de41cb8c0614c20adc15b127d06ee0f482f083531b2c3a58396834b22246e9419b903203920cbcc4f18c61ed46a24165838200720adc9171045050e4e78ab2817f0bdc05f82ce826b04d4491413d98ae34ba09bc93502120074151413584ce0a02093c7c105e61bbc4c440d58e961b0c3a140bf877a36da059c9f7146614341f940b18e9e255a051c327123502762fb85ff0619026625780cb18e101ee658807a810327ec0f58ca30d961d2203fc88f150901ee4ce8063197901de658862712b1019e44b8b3680c7241c4cb891280b71124647829280a3355c41c86210ea22a9c59087c7102e20645e8404b86162232021cc630f6a30ca019cc631aee0dd2003c08105960af2002c917127e1fac0258917127e001444a80b5017203046a540058fd60014003803311c238c2019c033127e24ec02189170cd204146658005095e075c13083d50fd6001c4828e3107820f141e388df11b6235c49e86f11426090469d83f306ae2c7419289631c222e3c2e0404b8dd624d2003c033127e24ec021810519960c1c00284af03ae361c11a826100360b4c1cf896300961f74192805b071a0944249808912da38fc1648063000e228c02840638cf2245c37887eb142612bc1ea8895055a252c0468825163a20f433e83f2806724fc3f589170dd6001448b81d70086332c082893f0fd624ec019806312c603bc00d806703161282033cd87127609841838917073e012c3ee803b00b60e341c2823f04a2124c044894912da144c06a80d10a02072c403873880c70bdc13082d302b205541c0806f0475016e58582d304a2115a019c005008624fc48b81d7199624ec02d8935020a361c0198cff127d00ce49e8dd5185204dc378815902b600ca02dc8950fd6245c37889da8087245c49f87eb0dd624d4082804280a32bc428140438de2010c334893f112a1fac00d891718a61fbc02883d5095e284c441824107e626ec36887430e1e2ff202bc743104e20740f2833c80a3245c49f80b3112a1fbc62980430cd21fac25783d500ae235c45c805108e2388a02bc93f122e0f5425780b3112a1fbc62987eb008619a400d8a131106015c461805b0d961b4458d847113f5016e3a1870f0e260cf426b8ae5107a209a02bc8d51c4600a41f940519426220c69d40438de224fc0218cff1279010e48b893f18a6221c49a828f008624ec17b8261158201441de8c030eb5014613082f71582221c1478669126a07043ad801d058e37b457180a31c5611b2021c005127e00cc49d8a151269003622787430fa23492002c0050b0a245c3458c40800b049c48b893f0fd623f465b893b095e015c59e8b4900862b2418288c9033e1f4c5ce87f3128a24d455f8ccb16a235b468f8ba507fa103449f891715ba049c49d88230c4e1fac47e8cb7193a35a46588bdb001a012c0028051024e003449f88fd122e1fac49d8cb707be0932028cd95069202646958cd90442313c479859d12b225a40288ab5042e35940548c57197a334c5fa8b9f0eca34cc5e289cf19562e1c2464057927a0d244b083df16be074443f8e3c80a324d408281c105ee25945af8afd137e11441ec83d1051e258c04e80a306fa01dc0fc8062800b049c006804b00a224fc345839b095e24d4082893b060e245c3f588fd196e066c0d481a5027a050c03f813b0652080c218828519f6312c29681d115ce015c37a867d10e6001410f807b110e3462006c043126a332c345893f073612bc082812711fa006c0068db711b601fc0588ccb127e24d4006807f024e245c411868b188202646db88d711b61654257810512760c1c3f588fd196e19a4249848b0f4e31cc508805b185e08041928e1104a20b0202dc93500ce20541b2845b064a0b0431a8201042a182c449805b1a7502c627f85091bc619f4192896302ba0adc3e7825880ff245c021893f013233641a48d2b1046189c6588c9d167a2d2456483051192067c3e98b9d0fe6251449a8abf19962d446b68d1f174a0ff420681270442313c479859d12b225a46ca8add1ad206a45af8ab5042e35940548c57197a334c5fa8b9f0eca34cc5e289cf19562e1c246400d927e23f448b87eb095e332c3458935020a049c49d8307196e))))) (q (q (q (ReplayFast.packedGroup 6 0x37c07c893f110a05ec628893b07be1fac70581f8815f324c6b0892712b62f244b48d330546352405740f981f224fc47088fd159a0c4c06f80f9127e24ec4708acd04e623f43f588a907c21a0448e82f90f3222840b287d1151622546bf431386d61bc40e788950266360a155c8970b410a7634286a2835f0fdc07940f981be099407c81af00d224ec64583df005a14a20d7c1cf01f21bc444287f9127e22540d783a9075a2fdc08a893b0f362e5c10341af927a1b340c481ae840f29f416140f984ca24fc06f80f902f63144103893d02f6225449d8c8b07be1bd436f420781f205ec70e83df127503e610381cf01f1081e49e853f11be37140c481af927e225437888df04ca24fc06f893b07be0bdc5248c0f151e0d64450835707460a7207cc6f1110a24fc44a88fd08c6099406f893b07be0bdc52487d1181e29f41618699138603e41898e2d040e314c1ba8c09030606ba103c3b704ca22d4463838306b20d5c2e0829d055627a41038a8713490e0e31f846f06b10e0610a8c64867b0cf41fd40f78cf6070407b437d9ad2249a1bac11f02421d821b9c6850ad10db63428697129504d668b813486d71bc4216411983ca18c207cc119030206ba070c0f901c10cee4b4833a86370b6418d4341868e16cc1a042ff8c4e256c64c840705fd0bf612682fc86ab0b1c204434992b60cfe64c82f0864f0c9c204433d960232d209bc3051602058202ec93d041604dc11c805c85ab25dc16e42599a660a8c12c8acf049a0b5219dca8305fd0ca61218328865b090c200432988020c9e108831d9a7e25da18dcbc9124e34cc56743159a660962186cc630f6a255217fc97117ea093464982fd8812358416342fb95060bc64b48bf512e2324c16ec24d1ac20b5620082c7924e090a15ec5a919a2158a15bcccf08290ab64988d5e85471d144ba42998e8a353a140cb9f12e909665cf8d4e84a732f44af42518fe62512005c00b1289093e3f98942849b36544c542459b2a24b2121cd950fa908fe3e083e7111903ce18e83e916922d643de8b6f17221ee45e98c7b04fe32f46698bf5173e35345d28c6518ae31ac6408ca51972333c5e28d331a92358c3768d0d0016250c4a788f30b3a25644b48977042208fc0798dbe847f0d5420883e7127502ce059893c80a3279c0284085810a24ea006c9e5001906664ef886a819f033c0cc423d8eb624d20ddc3c70375012e025893a814b0c14052414d829a24ea11dc6731711008e2bd8b74803f008c00f4235890624fa10bc0ef081508560778754840715ac49f416587ce3082077c3fb0f09037e077893d127e037c48b8c270de224d43b1816481bf001406f8917127e1a343bd87eb0aca2d6c077893d1c3e085449a86f113961d8c4cf8202842b309c49f420392760bdc167893c83ff16bc49a41f9912a2c42072c0e51a620a4a0f4c90305b9037e06f81cf988e24ea06fc93b000a1bc449f889501be309c50a893481bf1f2c6d0890301bd05a641a833e82c30c6c5b6415b948e2bba09ec24f048a0ba2077c8df01de001441d8bbb0b2a165c2a34137846e05a2093cc4f0279047655386c881671d4432480b308ee0c8a077c93b000a03bc1ed8c8481df03bc002893b05ee245c49f834904d6006c36a8b73112a12e2081c903195e37a2077c00519f63212070c0ff0b5502fe48b8deb143102c65ce87d3128d0216179826b13da368c22340478c12147428d4005927e309c48b800512760f8c023808504c2006c1c4893f07aa1fe4058800506d2011a058c52d112a1f4418585030cf21bc43a0874d0161029e29c85ea810b24d449f80470ff200146f583ab06420eb400d8c55010a19fc64580bf149102163348005127e37ac62a8047065a0c8449e801b095e021405340bf8dea1f445d3893f089e368449e893f11be02ca053c68b064224f44d383690d22225421088af096a12e2042c93b04e60f740538085030621cc37a835715120c8c2738731089d02ce49e89d90a7a1122023c93f184e011c49f408199c6177a023c047017e10cc0024047927624d405f8005008e02cc00280bf0102315436b8a2f0a0d02ce5d480e0808f24ec00280bf008e098436b80b301de1bd453d40ef8d162e9c49d810314fa2d52059c08111be36dc00284af008e02fc5d380811276098436b81ff11be245c05940e181021f6c46f8005095e011c04c87a301c221544178e3d0cfa1c041f989dc81c3011c04c87a301021f6c46f8005095e02fc07080ef04c20b9a081c8fd1c1a21346fd40ef9b8e384c4f1811c81c3368404c8e290f46280a05fc00507c624ea023c0ef01c2020400280bf008e19843298ba90b5903be49f8081000a02fc3ed80e111be011c17d8ba914f624d437a89c081c300141f1893a817f24fc00280bf112a23f402386f112762d5453e80df8d16383205fc0471cae0012023c93b095e24fc05f804704c2001454c808111be0e241f186f10036058417e88ef11ea073c29640bf84c2011c0028a990102237c1c486690dea02fc49a85ad111610bc330823d143223bc47a801b039e26543e0812705aa135205fc225045e08c455586f502061fa4471835703d630b46518801100a0e72023c4af127e02fc0408261000a0f8c29687d10616225402340bf81020014112822b0dea09841f188fd112a0264345839b1c1a35fc1738dc68103) (q (ReplayFast.packedGroup 6 0xa8c16e42b39792344c5e682d4855334d414c428f85460bf213bc937113e28244d6425998c60aa211ec28112ee19446a0423592ee0b0a109c93b04c2012a103c50b1511057e1228d5d02bd081649f86d1127e112c0fac93f114a08d20e3cb0d008e1edc26b41c5927e1fac1a141bf922e1a320cdc9370ab6229422186930a5d04e666c82f081f324fc2ad88a5091e127206fc95b179225a412c40978c4e0d22046c77d161100b647f8c42805722046ec401d803a24f404b80df005a00ac49d8cc70de221fc629893e803b007449d403984aa10d200ec93f003a00e417b83d4803b24fc3f5801d012e027201cc7eb012e027200ec02b127e025c6ea88950fd6037c01681d7038204140dc8c1707b20f4466382f70de2314c4ed801d051e08f46f682cf06ae0ef41dc8e1f17b6284c44180391556084c0468dfd06660c0409c408d8426081416f8dfc807307040828039140e04ec0748c2508da184c15981f50119025e06f802d03ae00ac2bb8aa4805b03e404b893f11fa066c016893a833724f446f872b136215dc5af402d81f224fc3f5819b013a025c47e8bdd11a60ef44b2802b05ee2b040e08105005a2b146ea828e8337025c2bb893b060e1e6a050cd490812358c163409781f200ac06f80a1127e1fac44a86f1012e238404e89b1127615dc5178aa505c21a641034097814224fc37888950fd600ac04b80f911fa1cd449e8dd511a60ef45ee81c1020a24ec51882f713b6007414782ce82cb221443688cb0b020f02050c93b005603e449f80a10fd623f439a893d1baa234c1de809d17ba070408282f702ca037c07c80a1127e1fac44a88fd17ba1bd401589db04721f0c52486990fa236020b2c01d051e2bf208eccb10c4e0cea050c0df005615dc5528699127e279c44a88fd0dea0dd4189405d8f960472015c0a101f200ac470893f00ba1fe449a84631362027449d8a2f166615dc488890d167e325417086f104ee1f4444a83aa8143017407c87f9127e00ac470893508c626c43ba87730f060da44428e08813b238447e88a880571bc401540978aee29ec130893a805b24ec130893b05ee292c532402b805624fc02e87f9126a22544ed836912760984518402b8aee24ec17b802b04c22992015c0f912760bdc06f857700ba24d404e81d700d2129c3cd809706d200b41848c79077e19b4015858902ca0cc41c9818d014105963fc832e814305441b280a10721043e649831a813b03e4488890d127e225406f857712761e6c3e8845300ba0bdc25383691ad20c0418488fd0ff224d45e3888514fa16240fc8e0d16a2045434c81b3037e071430b893d1a56009469f809c81ef318c6278c7b024e0eea04ecc9d16762d245c38335033e2e743e9825117a61034186859d19b224ec49a8b570c4e02745648cb51ada2e4468b8d7104ce00cc62c8df712b6329419f405d926a0e5c02e893d0fc2220446f853f101a27fc6e2893f01f2237c29f80df136223f451781fb0e5624ec2bb8911121a0bdc5248b5f01ee05943e8869903ae22542298d47033618d207bc881036603dc0e3810f0f0503de07b81b280bb017449d42c3848a057e376824307c901760af805d126a1bc407c88e1110a24fc4d884631666109c4f08731183609de442878084e324d433981fe82bf057c17b8261126a2994525893e82bf057c3f5893e813b0bdc1ea8e03004202741678ded0c7e0ef46bc415f993a01743da8c63189e037c5e38b3b16920e5c0af8b87066a093c5ea89550b3a01a437882f704c2189c49a888501f2336449f8a4b112a129c0df8b570f360efc1068ac906020c243f481c5060a35a40fc8025155e161c2c08bd3032e256c60786171a7e34ac4b482d519262fd45418cb11176151c316807084730f8c1f389da82bf327402e87b518c6313c06f8bc716762d245ce87d304a22f544aa859d01f21bc413082f70c4e0e5c49a8cd9127e34fc47e8a4b112a129c0df8b570f362b243e88301061229f4607831305860c146268b150d321a1434b88c9064a06cc0cf81c50c2e2e1c5e980251a562e440cb8d7112b6049c4b48ca519322fd464982d51ad20d8c138814f088a057c22785c10e9e1d341ab87a106b108de2a387970621036e339843c80bb01743f5893e80bb088402e409b9a660a64567892704860c9a02ec397126a017406f82f9079e292c49f405d898e24d4378888507d224d41cb86f1110a0be406f8577094e06fc11b823900ba09dc45e88b30f321f441808309127e22540fc846314fa0c4c60785871c1a2c54599869903660e0c1ac867b038a185c5ef835714461b4456f80e90972057c04d80da80bb037c17c80f90aee129c3788397127e26c41de88df11c2386c4cc807100ba2e5a1f4cc53127d0f561308ac0879f129c56d804c8787358469982451a9210046ae86ed04850c6e4bb82d5049a35546ab840106a20c6c12143c18ef61de46398a74837f06fc55443bf82ee01321ddcc5700ee01ec17843ab88a6306a1d4c189041624f429f88df0cad0ca66998299159e249c194433b92b20cea1cbc6f1126a2214090811f0b7e225449f4355849a0d521c4c24308110e161738da081f3099407c86f5191503e607c83df1275073e14d8c4d162a26ac40740f9839e037c07c893503822c9449f8105180e0dd46d0889505850dd63e8879a862736840998d7e81f3) (ReplayFast.packedGroup 6 0x2d4419e83df15022b2456e8311128235c40938c4f18ae047c37886790f6a318c464824f17aa25540cf8bd318f636cc3e98b9d196201dc03d893f1a7e1fac44a809d193a189c652828508320e941ef893f0de2225408f88df10fe028c49f82731c2635fc3e08e0e874b34ac649897706f635fc66c8c5f1a662b3c1a3891f13de099c5c383e886f72e5c4f343479a7e24fc3e787c719b2248c49586ed042210244588d551aae20e4028883f06d90ce66278bc7126e2ad43be8b51067a2b2456e8311128235c462b812718c623240cf8bd318f601ec64e8ca5050a018c3da824f17aa25546d983f7080e189c65887d3173a2e1c1f4826719b227bc125891f1a66248c649823d1a92358c15686ed0422102441988b08147260421e405980b2028c02c80010de224e4039835d127e35ac00f88950a8e388a051c001024a24fa02cc05900021ed46318bc7189e2ad43be893716a20cf4464824f17aa255449c819f17a631ec6d98c9d032e35a43788b9d196224fc3f5801f11fa2c641328895110a048449a8b3d07620aec55f8ac91ae2315c66c80a280b324e4470805915f624fa18fc53908ee374215dc937156a1df45a8833d170e2e42143cb87097d0a16658862706710996378837a8003000402c893911c22bec49f41a58ab61a4c0d24001800224ea0f9c87f142e351c42d86bd03e5079618f86d883b712bc158412f885629345128728800300041ed814c805f24d40178082825324d43c18082815f12f449a409987f22dfa000c001126a221449f801f8de2314a000c0011275001e5b28ab10b76364a000c12f0132189c1328cb100022f1c6b48c9d189e2ad43be83df03ca24f4695893f1a7e225c3f587fd193615ec59e83fb1192093c5ea8129191a0f14003801f188a2b240b18add01de14a43dc8b4f036a08345e98a4503b6070c5c388f318ae02a420d859d150632ac6528cb9082e33645328dc1015d04a6097800107be079449e83b70132099449f87eb112e0c1c49c8d9d0ab623f459b881d104a18bc28c849316160aec1658c13074a04a41cd800316fa385c1a38acb050e25aa0f2c12f10fe1f84378869c825f04bc49d40a39a56189c4ac89691a7e2a0c5fa8c9312ee327455a8c6b1902329462f8cb912ba02bc4918d55123e1b9420280a2825f000449b810507be14a437889391ad2000404c8cb116a224dc55f8105025e0ec449f8d3f193a2f1c6278ab50efa0cf4464824f17aa0c4468f87b917a623cc2ce8d7118ae02a466c81e5167a1fac61789da83cb189c4ac8d2b1506101c5fa8c9312ee1f4c5ce8bc7193a313c6d88cab18be2574491891f170e0b3a097c93b126e099449c88df10fe04141ef81d1130210f456886f88133026449d412d825a04bc71d8bee813324e41ef8679013224dc49f88fb0fd610d444b85930b1616442a380730d3609546398d970c961b4c57c871b0e121c644ea881d03ca0d2c2e185b908c226040bec29308ee149a04cc00107be09ac49c809902fa04142948939020a0f7c47f8b9714ae0ee20bec9350ce622142d885db0a6e01cc0e8885a813300041ef8c35024223fc49c83df172e295c1dc4083964624d2017c42f15a6145c2388782800324e40178001126e246449f402f800a24dc48c893e800300bc49c8285000224e449d826b013100be49f87eb185e1ff2000c93d0b0a24d40be8c9b0b2e16542a38679127609ac33484af00e60fe4639835d0002195449f801b0a82184450888d715ca34ec51e802f06ae020a04cc5970b2a151c49d8669095e2a7403980990f4e31cc1ae83df03a22ba414986b10d890a162cb85950a8e1f8446f898e805f2ab45448471051200041428df5005e1f042188ae688232484434440b8c4e32621fbc62712b50fce3dd86bf10fe28ec370839c81d731cc07543f1926e1a4c37e429595ba2b2455a8b91026e0a521f6c88503f10d2e33e883d06950fa655a8ac9062225421c3c8e7122906ee1c381ba87ab2f2c6b5867501c90f0e64983c284ff34ac5e1875904fd0d3649f88950fd61f2c36a8d6b046e319a1a5c8370cf9031e682834d0696031a1e7c77b1195037e69580de808b011409d43bf8f7639443c58a34877324fc47e87eb0de222543e586d50d522f2c2488d6b08921d2421f84390a8e0a4c124879e872f14341cb43ab8db22e5c2ac8533025213ac3174397887230aa1c9c6f50a590e463e0804a8707189c4ad830886ab2cec55a8add042a24d4632866b178d0d462178a5a827315dc09c434985e6342219fc935149624ea0ccc5970331071e21581c6867732e40574333866a093a16ccc9d1a5624f417f8d5710860d4416c895b12d234ac64c892117ea2f246498d33066325dc5678354865f24fc21a858b0b22151c346893e854306241ab878b05410c9e18782e483ff15ec33885e103fd0c6e513893e830f061c49f42cf956a2b241674311956a25f213fc27f05f50c266958d3f17ea324c20c8977049a10041218927159e34cc3138bc884a7350412941f5926e110c49f87eb113e11cc3b68cd703e90b7668b8a9105b90b461688ca484a732c403d825305e10c1648283c50d3d0c06149848717c6159a17ecd33127e26443288d5c85f324fc49b839505c202dc10242e1926e30441ca825485bf350417842dd956a28b2167cadd07dd0b1e47c889c858734d414c893f0ca2))) (q (q (ReplayFast.packedGroup 6 0x24d449e86cd0d6e04a2053c093126a14dc21787510791024e0e8838480ff24e400088bf14ae006429b88c704c631cc4628293127e2be41d84019803200041f0807f036a1a640ee8c9b0df901fe49c800107c200640da8699117e077449b8a43122219e446288b513022bfc378893f0dfa019c595885105260dbc21587250f82084a035c87f0859006600c810519360fc200cc6f1127200041f088b5117e10fc1dc89390002231c1f088b5117e10fc00c893f073601fc6958ac919b224ec6b488c5178e32c4139862701261f0405380c912762e5c03540a78f76327431382730eb234fc56e8c4f0fa62ad43be8b9d04a22f545e1829300ce24dc15d81371ae22e944648c5711ca0ff4480838711e636cc1fb8a8312d22fd44b88c931ac224946ae8d491a66317c0e88126812732c43ac8d3f127e2b745648c4f0fa62ad43be8b9d04a22f545748bc3052605f459e83fb01de23246b88ba5033e315c1fe890111e636cc03b896912e2019c49b8b51157e36c41768cab15062fd46498d61124a35746a48d3318be1aec3c687330d960924427408186de2a1412e846080cf019c49f407f927200041f088b5117e10fc04080191a56231c564893b178e23140da8981012609ac5c382951ae20ee449f839b127601fc5a5889515b101fe66c893f07361d6462787d3156a1df45ce825117aa0cd40cf8bd311e6315c4808db300ee25a43138cb11276085c69f8add1ad201fc49f8af90db2156462486ff10960e746fc8219104101fe149842b0a4e11f464e80a915062fd46498977014e2144425888507e22b6459e81df111a1e241778267004a01fa053c29308561d44392407f9956050a00cc019020a326c1f84019927200044638263127e006443187df18e5006649c800107c2020449f837b073624ec13583b710fe231c13189110cf222fc46288b5003224e400083e106f60e6c43f89110cf222fc46288c7116a07945cb898100fe10ac216407f84c60a4c4ec86b303e5006605387c113661edc21980c9088e19ec4de866f036e006434c807f089204043938623100a374203fc93f0c6a01fc41244478a1a229c544883515c603fc1b78769059a0a7400c8898887f295c34c85f0886726cc2ef40a7949a0a4c4ec86bd043e1acc0538810885b28dc392880508070dbc374420788ee081a123c93d14020a4c35e8246870324f443f8d0116d5059e43f8166810324f400088c507c202040da81dd126e0e0464d841e870324e4040800107c224ec0da81dd0d3222fc49b8a43127a09ac02587c110fe22d44c0843d0df1024649c8001127a21fc48888bf118a22d41f0838115d2024433d81b70d32295c5008a3f14a9024649c8ae90002231c131893d10fe231445a8a211416024467a8aee810300044628081127a041464d841f126d020649c800107c2260449c800107c222d433c8911127a21fc201893b0de2079413589b3141610f45cb82e7010107964e484c30992079430a86b706de0e72201c001122222fc46288b507c224e41c08ae90806288461c8a56880724f450586f116d50e0649e887f0cf226045cb86f114ae282c577842b0a2e1c9436c836f1b110dfe4db85d7104905f62178673180a05f21b1c48b0da21ae217ac89510fe1bc437c8ad9047d0aae155893685432fbc1508ad2842f0bd40e1837e806f0ecc2f38643167a0e02000c93b000224e401b8669095e0c5a000c939127e000401b89370036001436a8217001e12bc2658319927e22542108cec815b001449f88fb0159085e49c8037126e001400088ff015b1bc40028669127e006c25786d5003e22543f5805680b32e2c3b88be0806f016401b893512720d8c24b80af153224f201bc93f06c624e41e280ad15ae1c2c0008c630f6a2f1c6278ab50efa0d8c3f68add159201640568aa102c223241278bd512aa24fc06580c50c4224e42018037196234fc1ef8d69092e099418c87eb167a34ac5a78523042e29143dc8cd907fa315c0938c7b121201ec03b840717ea25c46498d61124a35746a48d33013a317a056c6f1127e24e4000805906c610b43f6827307be0f1432c893d0fb6003c089893d08862294355887f0b16095441786d908e219f4544867b03721a640568509001a120422441e583ca2a22216c93f04e622941ef8435003e19e4378864f0fd6164c2c58981084e11dc2858a8909561b6471186d1118622e410088ab181a1e4a213c6f10886229421d805b05ce29743608dbc8603030c18044178f96110c3f18a610603033418044158f82084a202c4890c7e274a1c8c87f0722384a1b1c93900b200041b18693065624fc5958395114a0b1c33c86f10fd609542aa8c7686c7227c327893f0c0e10d41ca8cd680b324dc1ef84050562016219dc93f0fd62f2a18cc6f107be24fc61a8b18858b1d2c224867d1c4106ee2058bf51962189c19d40ed927a19ec49b81d70de221fc44a882f0cfa2a2423b84710ea60c647098d7f0762062400187c103862bac57881bb058a116c1b180ed1755101602c86f1126e0f7c49f8c3516310e962158396873723f46a1839a82cf384c4d985df0872059a17ecd3312460a644c882fd047a358c4924059800224e402c8133127d016649b83df00b2047c49c83a5127e0dec1dc4133818a1bc447e889502650ec649a853719d50e9602c800112722f1c49b8ab50efa) (ReplayFast.packedGroup 6 0xce20b7c001127a24ec3f0827511be2bb44f983e701a605ba08cc0c5019618f408c8a0084eb24ec130830704ea0f8c115852c84eb000449d827507ce0a2a13acd69000224f449b87e10c4e32c40418bc7189e1f4c55a877d173a09445ea8b51067a23240cf8bd311e63364694827514e22b241888add04ba250455f8d7118ae0a1c480890907ee2a0c49f8d3f0ca20bc2041c121020a020a14bc93d0de20182145c93d0e5623f449f42878efa24dc5a8833d1192067c5e98c4f18ae24045ce80a905da327448589cd167909e649e88df10fe193c57b853482c3058468f8bc714da29141398b3a84eb24f446f89fc84e72afc143426d819a069207bcd29127a24fc69f865101ed097e327868684bb24f446f8935025219cc61b8471095635f212dc6f1082d076646f8aed0ef21a1a08acc8d03b20454041424984c22e4a119c93d10fe28846de8b6b052631cc29c89fe843f0c0452884ef08ee142c5288c39151105be0008bed193a2f1c62787d3156a1df45ce825117aa24dc5a8833d1192067c49e88df15da1dec0948abf020a29c41888d1f016223cc2ce8d7101520fdc62b8dc3043e308c652840b02dd087e18887d3178e099c5c38d16814f24f405788df1b3a029c05184430de2227c49e887f048e1124344850d152a14640fe8c610db21bea10dc93b127a21fc49f8897060e098433c88df1742162c70a855b11fa26c44b68e3304020b34415882d0db20954238848b1a76086c3378b4c843724f43f281b116d607ce23b850b14d1079649e80af19361bc43f28d9d122221fc33c88df02b626cc3db8415014e22f452b8247072e16e42f78bd082b71bc449e887f11be1be40ad8c3d144106de49e87e50cf2237c49f88970ab62cac2b888fd1362209413c863f0c760dbc08b882b169a31cc1c041b188562ba428b86d882b724f436c898102b505d6082893d0db226040adc6b7146e10f40ad416f9a5224f449f8d3f0ca204e20a9c911127a21fc33c88df08fa1eec1c786bf11ba11cc29c8c7314720e741f9825b06de142c24284a90f5e19bc2b74143800224f446f838f0a7203ae3dd88cd08e600660758b32802b087c00a40018032245c00041118186033465040879b7a351a00cc087000222d449c81430002021c45f88c50032041464d8937127e225c088401980020f844628019010e22fc49f804d126e225c2a8882503e2110c58185d2828724d4339842f0a76221412f86e8822315441bf8ab881bb01cc3698534810f03740438a5f0031037600080871272037449e8867010503760438019153224f406e808700020f84089893910ce26040a18677127d0376000808700320f841588936810f000446280dd126a2214043811503f224fa086c935110a19cc4d0817c810f24e400088c5010e037429b893500e631cc49f82ab000200641f0804c81bb021c000801907c232340ba89390002231c04383e1127601cc0a98105126e193c0888911127e06c444b83b712f6043464d8679117e23140da81d10d3206dc144855704da037441285d901d20a6c23b850b090e097437885bf06b605bc2d184310a4e19bc3018e4682eb1bc420b8937020a01320b7c17502de0b6a0dbc105126e24fc44b8c9b0dee2dec2df870918f9054e00c800107c224ec49c88c5117e06dc327808700e6244433c88c7116a26040268b0304d624fc0e8889702a6125412a415382a624fc44b86f716f616fc3848c7c82a71ae4144855701ba20942ec84770a16288412e84d30c2a13c4323827902a61bc44a58cc90b7d06de02689368363390412a81b0828b1e0c1f64111927a04440828c9b126e21fc3788ba1127d044649e8001118a044449b8087127201cc0a2841e836319dc1444145927a231c4318255198a24fa088c01900020f8402640878002006446283e1028a000449d827300320f1448888bf118a231c45a83e1127206c404386f1036e041464d8111126e253444f8b1117ae24fc14b8e23036a1a642a141b78de209cc33c804d126e227c221893f1a622604581876f084e030c23b8c9f0c2a1b643248cf283630004462893d0362041464d841f126d06c649c893d00020f8446281b1003200041f0804c836324dc20f858b1302050a0a2c935127e382c1f6408792760c1c13983c5135229941c58aad04ea021c14582be8287006400083e11276323422186f110fe09cc46388b51272050c23b850b15121b6458186b7115a18541ce872f0289050e378887f12761be422487c1152a2232053c4430c9e1bc443f8d9d04c61a1c35b88ad073a1cbc56a844880ff095420f4019927201fc31e8019000222fc46288b507c2029c08981b10cf6074c20e84cc814f24d4339853b0dd1005600a8a4d05250246392872306de1adc6c5407f800224e44638263003201fc000893b04e6006442c886510a624e445f88b507c2044c21f80911366017c2248b2104360a4c1738aa6812324e400083e1116a22fc00c8113087e24ec42c886510ce214c462809107e21e3c6988af480ff1f3419583b0803324e449f839b00020f8400c893512722314463893f1276244445f807f0d261a1449b80a706f604841f640a7927e24d4131853718e609cc053814280ff00041f080191272231c131893f0a6e31cc49d8273014e01fa0a1c263110a10bc33c829302fa08cc57c87b70f06169443e8de68253)) (q (ReplayFast.packedGroup 6 0x24dc19e8cd9000235a408a8a7102420fb449f411988e2137208ac7b5189e2ad43be88c9049e2f540cf8bd311e6318c63d8db319622b2456e8a2b128232746b886270152049c03b8a83194a32e418440f799b2020c04f8937020a29c46278bc7156a1df45a8833d15ba0c4456489411ae2315c464819f17a6318c63d812700f62fd469587b5049e2f544798db300ee25a437880010cf22e5c5c380af1a660a64567893f07360dec44a8b450f9e014414082450802090c3768d5d1a7e352204fc93700c2000404f80f7029a35a207bcbc7126e041453880011a5633645c380ea813f03dc04f814d1ad103de49a8673127609843788a7103a204842ed810c813f2cec49a8bc7189e2ad43be893716a20cf4464824f17aa067c5e988f3173a32c46958cd915922b7451580ef193a35c4313859d0152315c4ac8a83127e34fc18482f1197235546ab8ca5069e32ac420809e81e324d4442842f0ce624ec6ef8a6503a20434392896717de05f42c3847115e603840fd860d136103ae55a877d126e2d4419e88c9033e2f4c55f83111a3e35c4627824f17aa23cc62b8901121201dc4b48add15921f4c5ce83e904ce308c03d8bf5065202be56e87d3173a32c46278ab518be092c5158b3d1aa1028e3e586f1134623ec09288951b420a2402e89d90a9a2aea041c001010615dc39a88fd127d020e05180eb1276020c05787c10426110c37889b306a6227c13088df03a206d444682e70d32075c3538a9508b21d2c07b81131302079c49f80f105ae120435c40f7815e06d40eb86f114e61a64221889f11be107c64d858b1302079c36d86d1127d028e0758083015e3674049c6f1127609843db87bf0f82223417386a7152a15b4242874f0e62286c22488f1006217a453f8ae50235020e0758937010624ec378887f04c226cc46f80a313fa24fc04985de81db162c33b40eb81d603dc057811311be21fc4c080ec81ef02bc46f841f10fe326c4c080ed887a27f437c40eb926e237c43f86f11b8e020c4c08ad101461342053c93f0ab623f459b81a504d101ae43f806b17d501fe49f88fd00ce351a030c061127a24ec1f183e704ca24fa030c93d014e045403080eb00fe24f405780730fc209e412d407f829a03ac49e806100e61f844d1807e81d724f4053893701060132030c93d12760184075893f01da1f8456b887f105e098407880c3034903b644a8ad70de224ec49e87e104c221fc05388df126e2c9c0ed867b040e0b1456c839d16420cdc35b82c901d903c644f86f110fe112437c82e7176d03ae03087b518c6000449e87e10c4e21fc65880a7022a2b745648cd91a522f1c6278ab50efa35a449f8d3f15ae19440fc825d193603ac2c4858b167a0fec077815b11921ee43dd824f129e2f4c64e8955032e16741fb82fa81d71ed46318add15922f1c6278ab50efa24dc5a88137157e0c444648b87128209cc0b08379155e271462b80f712aa31ec4844061927609841838061045614b2030c001014e03ac378893f15ae24f43f080611222086a075c93d014e24dc041804c814f24f43f08001014e23fc49e88df119e1dec3bc80eb04bd029e075893b014e0f9c1f18296814f24ec07580f1127a029c20a80af1b3a21fc378892f165624fa053c6f1127a02bc6ce87e104c21f9443f88df0c9e046409a811302b6029c4828a57056a091c1738a588203122c0804135927a02bc6ce864f0232227c3f0841f03ca36b2078c93b060e0984078822b0a5903c607580f1000224f407580af1b3a1f843278119122206da08cc93d0fc221fc46f8af70a6a122c1fa40f1927a1bc403040eb927a1f8400080eb127a24dc041893b11be27cc1f38a710f96124400088ff127a237c467877b10fe1bc40948119043e059a075c93d0fc224f449d80eb07ce0f8c132893e81d733646948cb102de1ed45e38c4f0fa62ad43be8b9d04a22f5449b8b51067a23240cf8bd311e6318c63d8db30002189c4ac8969127a020c5388ac906222b744a08d7118ae049c03d8bf502a604d46b48cd9189e2f1c49b8ab50efa2d4419e893b127a020c5388add15920c444a08d7118ae23240cf8bd302de318c63d812700f62fd43138261196234a412e8abf01d6244443380f11a66050c6a0837b05e903ae0008937127a020c538816f1a521cac47e8d4101d60ce20a9ccb11a5224f456b8ac3093e35044b88c5f0785050e000825d157e2b7469487b5178e313c3e98ab50efa2e741288bd5067a23240cf8bd311e6318c63d8db312b225a4378893d10fe19e446f8c93047a35246b182450802090c3768d5d055a35546ab88451246211c0a1825d0de224f443f88df0f760e3c549853914fe05d41624143993a247c4f7890b167a19cc217853f04760724314861a81e332c45ce8c5f0496273407840eb927a237c1c7853901d504d60b787b5189e2f1c55a877d126e2d4419e88c9033e2f4c6318c7b127a020c5388add15920c444a08d71024e241c62b87d3173a09445ea88f31b6633646948001026a2b5c5618252826b33646278bc7126e2ad43be8b51067a24f40418a7115ba2b2418889411ae2315c464819f17a605bc6318c7b024e01ec5fa8d2919621ed43e98b9d04a22f544798db30002189c4ac896904ba2afc0a18153193a317c1618b870269050e49b893d010629c40b78d2900021cac0a188fd1a82) (ReplayFast.packedGroup 6 0xd0c0168061126a15ec02f86f1127619cc2a484290a6e013444f8443021a1f04130893f00b6081c36c8e0f05ad008e49a8023122210bc3788885039207fc2bd82710bca1e8433c8031150a233c4e98117126a19cc2a4889f0de2110c1d88693056a07f43a14061809a32c4016805f00021ed463180831a5633640308bc7189e2ad43be8add00c6323449f8d3f05622d3c046852311921ee4127894f17a6255463d8db30c4e25644b480cd0c9e238423e84430226227c581898103d6027a066c19b193a189c6468ac91962227c3788d2b19b22f1c6278b3d019a315c093807b17ea324c4bb8c5f1a662b3c6a482450802090c3768d5d055a35546ab8923069e087448f85ed13de2e1c20d40dd8de20274429873280c7017c01680dd127d013602f87b518c62f1c6278ab50efa00b40008589167a0fec464824f17aa255449a8d691962020c66c8add127e03746468ac901de1ee45e98c7b1b66018c082804c80c72d3c0668c57024e01ec0318383197232940fa8c9c81bb367404040cd967a227c3788a451562369406681a4813f1ad4378876f0d722ccc36c83ff077e016a040c443113e1bc433c81330ae22cac4f3843b00b61cc43e784e1085611842f78c7680bf020449a8673013e00b429b857b0a9203740398c7300be043206ec081005a162449a4081829a027c000802d01fe323449f889711f6193c33c80731b3a12445bc849500ce0cbc0c3855b01ba0954713891101fa19f421584370bba1f1404040ff805a0c6c04fc02d013e24ec130893508d219cc183857b0a92046c115805f05d603fc4b3411b8b1224d207fc9d10219027e49d8261005a027c1838e15036a03660c981950571027e04f802d00023674064c93f072a23f42ad8c5d0dfa225c03f858b04aa2094215843718e608040fb8813119603fc4288726813f04140268bc7189e2ad43be893b020a29c456e8ac9026e23241278bd500c20c1c016808300022e740cf87d31b3a38545e988f3127e01fc03a855b06f6032421b849318162cf41f580ef1ae2315c4808909013e2b245e38cab04ce2e1c16e409f813e05346b4409f98ae240469f893f1a56336449d83bb0b6a098416582c0805b24ec000809f023615dc1f186f102a624ec08d83e3026a1bc40008577013e2d4449b80831a563364082802d03ae06e433d893f11f6263400f86d5112a2c641e587790ef6243c5f880d900ad00b655f8bc7189e2ad43be833d1192093c5ea87b518c625543788d6900022e740cf87d311fe00b45e98165193a2cf42ce81970f7a0fdc68f89691ae2049c652840b17ea050c4f7809a82a724d447f81648137104404d4143956a1ef455f8bc71746099a09ac93b02360f8c0008577013e050c08d8001013e24dc082815303ae06e449d867b07c615dc09a41538236000404f8083005a2f1c6278ab50efa24dc5a8833d1192093c5ea819f17a623cc64e859d000223fc3e98b9d157e041449d83e31ad215dc6958cd900c22e1c5c88d7118ae02a449f8d3f14962cf43de8d1704ce308c65282ff1aaa355c1a782d9059e07740e783b8828724d429b83c111fe232a09ac93f131a1de447d80730de20f2c19d87cb0daa225458c8bf10e92243c25682c48237046c49a809f127600045158106824314dc49a81e30a8e01cc1d886cf0de21abc3e58885085e19cc47d88951b4229bc383817d041e169c414411b926e046c0eb81b4823f24d4442842f041e29e42d380b703c1000e66c82071276025c5e180030a1a2ba454487c106ae2cc208dc09f126e24ec000802d0236047c083c537126a1bc447f807309221f2c0f183b10a8e1b3c57682610f3e2c5c1de82cd020e0a8208fc1050f9624fc378839b06f622546bf411b8236000449d8261060e24fc1cd80f08237027c49b8105127e0dec1dc409f9276027c1f1811f178e313c55a877d126e2d4419e88c9049e2f5408d87b518c6255449d809f07c635a400085771962020c6958cd9157e2e1c5c88aaf17a631ec6d9893f14962cf43de83b318ae049c03b807b12d22fd469f8c93066234cc04e8c5e823f24d42be893e823724dc08d81d71276027c1f18d6907b20f440008577178e313c55a877d16a20cf4464824f17aa020c6958cd900c224fc5258935167a041455f87bd03722e1c68f84bf037a2abc1d989c518ae23cc48089091a7e047c04f893f0aee027208fcc9d04c202a408e802506060bbc09e411b9276027c1f18121013e020c6958001156a24dc55f8bc7189e1df45a8833d1192093c5ea819f17a623cc3e98b9d12760f8c6b48577196233645c38b911ae2315c480890900ee25a408f8c9d0c4e02a4541893f17ea292c59e87bd1a2e099c08d4121926a15f449f411f962624fa08ccadd178e313c55a877d126e2d4419e88c9049e2f540cf8bd311e62e7449d83e31ad215dc6588cd915920c444a08d7118ae2404484807712d2046464e862701522a0c5fa893f14962cf46d8811b9846317c69982991a7e0cc208cc93b162624fa04fc937013e0ac404f8119126a24fc70583ec823324dc0eb81b481ef081c6588cd91276189c130827f000610ac2868ae908b613743e08ae2813f24dc041809f0de203dc49a8673085e221408d811f03c624fc1cd88fd112a0dec2248b21195a1b442868af30756046208dcb51156a03dc59d87bd126a020c04f8bc70efa)))) (q (q (q (ReplayFast.packedGroup 6 0x25046b880a907ee04d46b48c570fa62e745c380ff04ce32ac652840b127e24ec10b810504c20c1c587888d05de34fc47f810505e235546ab8025069e077c0e783b880d735546ab806b1785028664e8c4f156a005c69581351ad224e405080c501962f0c49b8bc70efa2d4419e88c9049e2f543f88bd311e61674658862712b234fc5c38b911ae202a40a18cd905e1028649d89370142014c0ee8c9d178e313c55a877d16a20cf4464824f17aa1fc45e988f30b3a32c43138959002e34ac0828091026a35a449c821704c22c3c5298b87172235c462b80a91202050c69f8cd914ca0bc4177893f1aaa009447e8079071a03dc1b284ed09ea363a050cbc7002e34ac49c81351ad22e1c66c80ea80d70d3c0e74017800224ec00b817702f22ab418382e4802f24e405c893b1b86237c5768a2f002e264c11f89390172005c50586f511be2bb43bd87791b86244449b80910cf201ac0b28c9d178e313c55a877d126e2d4419e88c9049e2f543f88bd311e6167449c813501722e1c5c88d7101520fdc62b8a0b0fa62e7466c88df157e35a407f8267195632942058bf5083202844908d3f022101ae43f843d00d610ac212829305121af429c8403073902865c389390fa6313c16780a101b62cf200bc939017224ec46f8aed060e005a088c2b30be61bc46e340b9927624e446f8bcd178e24dc09a800104c2044437a822d04522aac5058cd901720774529843d0721044618382610a5902e649b8ab50efa2d4419e88c90fe22f4c6278c9d12722e1c5c88d710152050c1278bd511e6167403b8bf50832315c50587d3173a237c3f086791ad22b2407f8add04ce32ac05782c3013e03f46a08d5111fa2cf439586730dce244421e86410c760dbc0508b4d017221f2050c87f0df1024649c893d0fc2024449a81290ce611c439f4091812224ec49e87e10002044411682290de62aac50580a0822324ec18382e4814324e449e87e112221a4c0db4091927624e449e88df0fc221fc33c80a11b8624440ad86f513262bb451787790ef604445a5893d11be12b436c853901221314260872506de184a048c93d1416237c048842b19dd044649c80a1127a237c0ad8aed145e282c37a89370fc221fc0a68a6503ba1f04529812f0222091a0a6ccd9193a2f1c6278ab50efa24dc5a8833d1192093c5ea893b02b608b4000822915561fc45e988f30b3a24e45c38b911ae202a41fb8c57026a028449e88df15da28bc5058b9d157e35a40e8814c82b724ec18382e4829b124449c893d11be2bb403987e110fe2ba41198673137a2cf46d88cab194a102c0ad850b0c7e1e4425440a1978e313c55a877d126e2d4419e88c9049e2f5455f8cd9127634a449e81351ad2327400080a102ee05e45c38aad17222abc49f8d3f064e2f4c328831111e60ecc2ce80770299028649d830704c2189c6588bc7189e2ad43be893716a20cf4464824f17aa2afc66c8939127a237c09a887f1a5235a464e8b9d0fe22f4c479859d12b225a40b38b4b1bbe2e1c5058b911ae2315c054814317ea02840ee8a53087a384a050cb8712721f4c6588b51127a237c43f8d290cf2313c07f84ad0956099c6558c5f0586028407e8911059e2cf421786730121059e66c8d290c4e32c464e8bc7189e2ad43be893716a20cf4464824f17aa1fc45e988f30b3a25644b48939173a24ec1308abf026a24f443f8d6902de1bd45c38b911ae2315c054814317ea059c0ad81d1149905be49d830705c9059e5c389390fa632c466c88df178e313c55a84770222178c59e87bd1a2e099c6558c5f058603f4167816583ba294a0adcd29127a21246fd82de82a7221449c8673085e149c238885a80631a4c018807e826b04d449d414d85e202a40a1ccb10c4e2a0a09ac3e30299046e0c8818f1ca504361f1814c81ff2d4449b8add07d10306060803881fb32c410440d9927e225425240d58cd2245c06a88ff122e0f3c59683f9185e1ff206acb430fea132c1fc868b0cc902665e6809e80af0c14141402d927e1b5447d86690de21fac44a8421121e015c43b4001800200b449c8099199624da04cc4af000a132c48b8cbb165a0262066c93b07c60b92050cd3305320a3c11e8651049a3504050402d805a24e2060ca29022e15c205cc59b0341027e5fa84191a260b542bb828e806f2ad401b4047808e2b9c2158ae708622f0c39b847702b2356426c40838a422c32040cab518fe0452026c6f1113e27e433c864f058e1a4c1ae803104c6122c2a788c10c660ad45908bb70f8e2a1443d839d0432222421585ef072d00de01b8adc8063193c1ae826309162304317402d805a1fac49f402d927e24ec000803107c600b42bb804d00cf110c3788a13113e19e447e86930ab60b1c4698c770482235c6e98c3f091600e416b86d101aa1f1c52e8b21179e0a4c4ab8a7f03e20a72031c6930101017e0778ba4809b24ec01883e3000215dc016805f0099018621a858b0b2225ba02fc8ff11961de43bd889f18d9013649d8031005a0184026893b00620f8c0008577005a098449f84351936017a030c4991269017e2c583071c2a23f42ad869318ba019c06c88cb03fa06e412a86d90cf611c42458a89153e18e202dc64f07c615dc30f80b90182227c636404d805a24ec01883e30c9e00042bb893f112e0e5447e855b18da08042bc4031805a) (ReplayFast.packedGroup 6 0xaa001c007000624e449a8a2a800f000c008893900b2001a008c939000e001449b8cca800f000400889390006001c49d830702f205dc556893f0fd60b9402d4011800227ac001893911c224fc47e87eb119e001c3c387750ee6095449f855b127211f43dd864f0d2600c45998b2b039603d2003c0070002000c49c893f02f205dc0bd893b155a23844d88b13167d001e49d8001000e299c4c3838a800f24ec00389390cf2000c4708bed178e313c55a877d126e2d4419e88c9049e2f543f88bd311e61f4c5ce8d69157e11f43dd8cd900220f9c488893f1a7e26c40048d2b002e07743788a53170e38143fb8b910c760dbc6b8835118ae2cf448089090f7a345c1338cab0776020c5e140179272000c0038011127e23844d880091a560f9c66c8bed178e35a45c380ea801327e4470847d0d7e21fc00485390fbe2044431883107e618fc6e84011800624e449f87eb013900263dd87750031001e086893a8007000400181ad000600044c38577026a001c0048015127d001e0008009000e24fc49d87eb04c20c1c08d4007978e313c55a877d00220234464824f17aa2d3c0018001130e15dc09a89390cf200246b48c9d0fe22f4c479859d127e225c21a87eb0ab623f42bd8b5d19b21cac4698b3d1a561ef469f80070402347c01c80c11ae2048c08b86950d0602a4318811d0c3a18140e34011800600044c38577001204d4008893f002b1fac030401180020044004893f0fd624ec1308307023500460018001130e15dc0048135127e225c2ad84350fd623f42e388cb04020302004c003000206b449d8009061e000400a817702f22ab40018987035624fc5258935127200442bb868d145e0ba46e1893d07b20f443f581a30f2e005a017c0550089005e187893700a6022405e818d030a064406c804912c638440ab8b8f018e0f32008c015000600040d18009035624fc52589351c5e05dc0bc8aad061e0f4449b826101120ba41778011031637fc4b1401180220f4c1cf40159276000c09a8017000600044c380150aee24fc3f5849112722d743c881f30771005e49a857d127d005609a80030002261c2bb8cd9126e2afc64e8ab50efa2d4419e88c9049e313c5e38bd50fe22f4c479859d12721f4c5ce8d691962189c4ac8d3f127e23f4525872b167a34ac3de89691a3e35c462b80a902862fd464983311a66317c6118267170e345a004c93b000604d400a8cd9178e2ad43be893716a20cf44648add15920c444a087b917a6313c64e800100122e1c55f83b30152315c001824f17aa23cc2ce89870aee06ac0d181351ad224e40c6819112c605740ac82d31b8624f4695893f1a7e292c59e841b1956329417f83a50e6d005649a857d127d00260018135001224d42be893e801324ec5c38bc7156a1df449b8b51067a232456e8ac9062225043dc8bd3189e327449c8d710152315c3e98b9d07d2099c6558ca50816000c55f824f17aa23cc2ce83f70002261c2bb81351ad233645fa84190012370c695893f14962cf41f7809a80133364627893915ba2ad456489370efa2d4419e831112822f1c6b88c570fa62e741f4826719562afc00089870aee02bc08c8d2b0e56026447e8d408007002409a8003122e24e42c786691ace2d0c2114009801227ac0004009800604d449c893701aa0012001c00313d60002001c93b0002000c0bc8177155a0c1c17240038012000c49f87eb0685002649d893900061a4c00a80030d26002420a893903ba294c49f88970fd601d447e8b3709da021a00ac93f0fd60322004c26103a23364001869315ba2b2418382610c4e32c45e38c4f173a2ad43be89390fa609445ea8091026a35a464e8589167a0fec63f80ef11921fc46b880b118ae02a447981430b3a2fd4004893900061f8434987e5036201fa004c93f0fd601d41cd89e71c2a124c16082cb1862037c65c8ca51846099c5c382dc800724ec00b8001001205e40bb8003127224d43398aad127e23ec039811f163e24e429b8c73126a2214339842f15a600541e44017927632745e38c4f156a1df449b8b51067a23241278bd5000200245c38aaf17a623cc2ce817902ee000c09a8d69155a2c7c1938cb1156a2cec49a89390a6e313c5648add005e2b4c10a847708e229b46398c57015230140a18dc9083632ac6528cb919b20e0a004c003001224e449d8106802b05f40a980e1006a183454d4009927624dc09a8c9d178e313c55a877d16a20cf4464824f17aa1fc45e988f30b3a32c43138959127235a466c8b87172235c40548143001203140658a0b178634ac69f82f08013000c1308307127203c449f40038002000c49d817702f22ab413083070a59000e49c80a10172000c0f4893e800702e420a8937002e028405c8cd900a6077464e8bc7189e2ad43be8b51067a23241278bd50fe22f4c479859d12721f4c5ce8abf020a024449d83270dea2c3c0d98a53170e2e446b88c570152000c49c842f110a04ac00a815109ea11aa001cb3d0f7a345c1338cab194a34fc49c893703ba24ec5298217020a000c1778212800734ac248893700a623fc09a89390cf235a404b8d551aae009449f8079108200241c6806b000619f42328457085613cc1b78dba81730284048893919b2005c6958c9d178e313c55a877d126e2d4419e88c9049e2f543f88bd311e6167456e83111592)) (q (ReplayFast.packedGroup 6 0x24e4529826106160e4c46f8023941610f41c8400d8c4e32c464e80030f6a318c5e38c4f156a1df400b8b3d07f623241278bd512aa16744ac8add159231fc4a087b917a6065c541804d1a56101c0118939170e00dc0938ca5050a336462f8d3305322b3c18e82450802090c1be8003178e24e400b8c9d0f6a318c6278ab50efa2cf41fd88c9049e2f544aa859d15ba2b2463f89410f722f4c0cb8023009a014c0008b87006e049c6588cd918be189c5418ca5050a34ac6998299159e2564203817902ee1bc444f844304c21fa449f800d1a7e3522006c0111aaa355c421818f03220114224800c80a7018c49f404d8046189c6588003193a2f1c55a877d002e2cf41fd88c915ba2b2463f89410f722f4c0cb8a830f6a318c627824f17aa25542ce8959127233640268d69179a2e1c01b812718be34fc04f404d809a008c13089390002014c0bb81790fd2173a029c693012501363788dc700461f8444f80a7127101163498485011e14b201ac935126e2afc5a88add15922cf45e38ab5170e106a011c6271962000c64e8bc7156a1df400b8b3d07f6232456e8ac918fe25043dc8bd3032e2a0c3da8c63189e093c5ea89550b3a256449a8937157e2d445228127194a0a1420c8cb9170e106c4f7891f056e008c6958d3305322b3c18e82450802090c4938d69196232740018ab515ba005c59e8ac9126a24dc55f8bc716a229140938ca51972189c5c3841b13de247c15b877d07f6232463f89410f722f4c0cb8a83050a008c6958d3305322b3c3da8c63189e093c5ea89550b3a256420c8d3f12ee352412283e504861bb41568cd901f9008e6588c9d00062ad456e8017167a2b2449a8937157e2f1c5a88a45024e329465c8627170e106c4f7891f056e1df41fd88c918fe25043dc8bd3032e2a0c3da8c63189e093c5ea89550b3a25641428419006a000c6588c9d156a2b7400b8b3d159224d449b8abf178e2d445228127194a32e43138b87083627bc48f82b70efa0fec4648c7f12821ee45e9819715061ed46318c4f049e2f544aa859d12b20a1420c8cd901fa34d414c8bcd004500d66b482c319b203f200cccb11972189c64e891f056e2a0c4ac8285083200646958d3305322b3c66c80fd1a7e24ac11a40199ad233641c140178002005c0bb817900320c2c01a85890fd2033201ac019000609841858393082a189c6588c9d0f6a318c5e38c4f156a1df400b8b8706662f544aa859d12b20cd449c893716a20cf45578bd3032e2a0c01a8673085e14fc44588df0e7e26246e3813f0dce11c472681ef0f06345201acd2b085e1054130830b072622143928751000205e40bb893915a611dc5e18cd90a5a1fa46b48d3f05e10066000801702f205dc13080190b121fa449c8673085e22142bd80cf0b9e1bc4442842f12721c943a8817c803300643138cb1000632745e38ab50efa000400b8b87066a2b2456e8937026e2abc5e9819715061ed46318c4f06662f544aa859d12b22d440228b3b042a29b40938ca5050a32e40bc817719b2317c026803504c21fa42e7404d9a5634cc14c8acf00061bc4442862719622a0c64e87b518c62f1c6278ab50efa0ccc5ea89550b3a256420c8add159210bc49c8ad3180a1c9423b8dc90ea2106c5e189ef01be03f46b48991002101163138cb1000632745e38ab50efa000400b8b87066a2b2456e8937026e2abc5e9819715061ed46318c4f06662f544aa859d12b22d444768b91157e0ecc0938ca5197205e40bb82610032011466c80350fd2173a022c00315922ad456e8b5111da2e1c49b813717222f1c55f83b3024e006469586f1110a189c6588c9d0efa0cd45578bd3032e2a0c3da8c63189e0ccc5ea89550b3a25646528285083232e4217893915a61c9423b87511786336462f80df1a6635a414c8022806b35a41844023959e17ec00840198006001c49c4017802e00640018939009a008a00cc019082a24fc0184019802e2cec55a8b510c4e32c40018c9d178e1df41fd88c90fe22f4c0cb8a830f6a318c6278b9d12721f4c1288bd512aa16744ac8ac915ba029466c8d7117ea049c20c8c5f003224f469580811a6635a414c8acf127e1fac47e8895170e03fc13389ef01fa26440088d551aae0d3c3728d3f0c1e06ba018c003085e221437887250ea224e4099817c805712140f940198006001c49c4017800624e400b8063127d005e3138cb1193a000c3da8c63178e313c5ce8ab50efa24e43e9825117aa25542ce8673085e24dc5a88105067a23243f88bd3032e2a0c00b8d69110a1bc466c8bf5003210540ee872503662e1c3a887310c2e2e4449f8d710fd6007c0fc81271222167c6528455197211dc5e180de8033000c55a877d067a24e418880070229005e49b8105127219cc21788850de2005c185841503ba033439281b306d21cc430b812d077a1ba421e885c802f189c6588003193a2f1c55a877d126e2d4419e88c90fe22f4c0cb8a8319b22fd43da8c63189e2e7449c87d304a22f544aa859d12b2106421786f1110a072433c8abf0622347c6b8812718be2e1c07f826713de03f469a8299159e001c695893f132204cc47e8895002235546ab8839107e0db470682b507322a9a008c2a302bd001e21786f1110a072433c86730a7e1f8446f873f15a2288c37384710ea63934320889b0d6e0e5c553862904f6) (ReplayFast.packedGroup 6 0x19445708a0b02960dc2004c00d001215dc001893b07c61bc449f86d50d1a22543f58b190ef21dec1eb8bf10f2a12e2006c00d001224e449f85770fd60272006c0090aee0034008893f00061fac03389388023189c6588c9d00061ed46318bc7189e2ad43be8b8706662f544aa859d12b20cd40068d69001215dc49b8b51067a2abc5c88bd3032e2a0c49f857d04ca24d459e8d2b157e1ef420383b3024e32941428cd918be34cc69f8d130661003600483e31275002649c800d11c211f43dd86f1001224d433985cb180a0dac2a24009800600240088939001a24fc3f586b50c9e110c44f86f10cf2238423e869308e6156c47e809d0d720954488810510e22da443d8c768023044c49c800d0012238423e893f0fd6156c47e809d16d2214c31f863d1b350026006800917da24e2004c939001a238423e87bb001224d4217867314820d6401384490de20d42004c939000600343dd893f0cf200444708001001211f44c28937127600645298615006e34ac49e81eb020a08340e1808906162a8c6b487eb157e1ed46318bc7189e2ad43be8b51067a23241278bd512aa2e1c5578bd318f636cc5c88cb11456149c59e842b0f7a19141d9895918ae049c03d821305060bbc02b8d3f078e009409c403784ca2a4c4888648803300446b4800d127224fc66c8937157e000c3da8c63178e313c55a877d16a20cf4464824f17aa25545c38aaf17a631ec6d98b9119620c4451583b3006a315c093807713de01ec6538cb9061224e435a87bb0d7e2a4c43f8d9f002d0046000893b001205e40bb87e900220c2c17240119272003449f87eb19b224dc55f810500061ed46318bc7189e2ad43be8b51067a23241278bd512aa2e1c5578bd318f636cc5c888e108fa0c4451583b3006a315c093807713de01ec1258bf5083200440068939127e1ad43dd86bf152621fc6cf8016802324f469583771a6634fc14c8acf1a9200446aa8d57069e210c06e829b1709005e23e873108e629dc3564009927200344708017127e1ad43f589b10eea006449c893f001a238400188950de224dc23e87bb0012077452981eb0c2a1fdc3988d90801324e4006801711c224fc4d887eb013a00246958cd91ad22f1c5c380ea8033051449a4017927e000c49c800d11c21fac4d8809d10a6219c47e8133129a366c59985591629003649d800d127e000c00b89390fd6048200bc017038a003200bcbc70002006449b8985002e04140068037000224e4001893714a624fc3f588fb07960134192833b19b235a464e8ab50efa2e1c19a8b51067a2abc5e9819717222afc3da8c63189e0ccc5ea89550b3a063c3128045018611dc30c8049194a049c1d987bd167a167c1f640499a5624f469f893f012e0c2c0248736809b225447d87eb0cf2268c46f8dc31a06013454d8911034e1dec0598bf11911013644a88fb0fd6237c0268a9b145e014c41881d31575014e43f86f108921be41738a6e809b11dc37886791b8621fc09f832312222014324839c808b2254378805c806f05e40bb87e90616033200cc00d038a24e4001800d19b20064695893d193a1ed46318bc7189e2e7455a877d0fa609445ea89550b3a23fc00b893716a22afc19e8b8711921fc45c88bd31ae2065c09383f7194a102c2038bf5009a24e400b893703ba294c0828019001a23fc49f87eb17fe0f2c1928037008a0ee2026cd69127e1fac69f8bcb021e24844f7841504ce345c3de8b3d0061011649e8377126e0a6c23b843d0c7e25e430c83bd01d20b6c1a2815502e500de49b815916ed0066006893911be2bb43bd80030de223fc00c81d9080a110450587e28033003449c88df15da28bc3788017126e07745298022802f003449c8107001a341c0018c9d178e2ad43be8001001a005c6b48019006e2e1c19a82950f722f4c0cb87b518c6313c1998bd512aa16744c28d2b127a336437887cb15ba2b2449b8b51157e04141888161024e329449f8ddb0fd623ec36a8895088a34fc5ff8bcb0796039404b8325053635546b78150806f000c37889390cf21f2c47f8491127e2254537831302061d3c39884770a1612a434286970ad1006600680031272370c488893f0fc2268c378867900e61f2c0928a6f01460a24324831e802f003401b80030002005c0068019127100de49c81068033261400c893d0de201cc3e5818d11fe341c2488937197624fc1dc83cb1ad6376c36a8895024a29bc14d81f30f5618b43b58237088a25fc676819d10ce2bb40a4815902ba27a453f83bd06be25e41a040198de219e403987cb1b86268c46f87e11222219c42c894d154e0a2429c8be700321d2c3248c8316cd00663e58a6f127d005e00680030de223fc3e58939127e0cec1a683b91bb622546d08e0d14de1eac277869714fe0b12006c00d04c2000400b8019127e1fac0c88b7118b90066001893900a6005e3138cb1193a000c3da8c63178e313c55a877d002e2cf41fd88c9049e2f544aa859d126a24dc5a88abf0f7a347c5c387b9097e2f4c5368197024e2a0c6528cb9006e01140068019000205e40bb830b0fd20332022cd6919b20e0a00cc037000632745e38ab50efa005c59e83fb11922d443de8935126e2afc68f87b917a6065c3da8c63189e093c5ea89550b3a2e1c25f8a6d024e329449c8b9d0fa6345c13389ef003100de49b800d03ba))) (q (q (ReplayFast.packedGroup 6 0x1e203ac2a9054601d203fc5ef0eba068203dcc6305a101e602280550711018618a831d008a1004030824280ef0a0418a8075808a0154196406b8a1a25ca030c0571a7e2ada029c443112e014c0da81d70ba1014e34c868f036901263da87d6805b1ed4016404380a6015c021840100922f346ae405d80860124200405b818609b202cc0b70176081202bcd6306f901566b0837c80a734d46a4404d9a662642025cc59120101266b48d0e808b35a412640439ad224a201bcdb312b100c607787b8805b3204653402791c235ea012c25704b1008e1a4893a803315dc1d04011881a0c32007c42b1b51003611182270cd9001e5c38ab5173a1f4c0214003826e0232000c00d000224fc47d833a8003004449f800d000e00042c682030a8e06fa000c003001e05ec0004003927e006419f86f1000e24e449b8003001a003c49f802311f6006405f891703ae006c49e8377126e042444a87eb0aba2ffc1b0836713ca387c1928d39089233840a74023922e31ba00cc93f112a24dc001800d000e006449c801b0dea24fc36a8669097227943e4844908ee115448b855d084205fc3b54019800e24e449b801b0006003449f86d5112a24cc25c4011801e05ec000400f9272001c00780110de23662008c937000624e40078007122e02b2007c93b0de2003c44f800312720004003800d0022006400788ff080a18dc6b98933046208bc3bb401987b624ea007c9370022003449c8007000624fc36a84af001e132c00d83188023001c00680110b1a03e2008c00d000e00442598663178100460038917001a001c0018939126e006c265802c801b001c49c8005126e245c3348317095d00262a98903106222543ec8aba800f002400388ff067500260088009000e24e400689350ce610f400188b7127e0482006c003000e0034378893f112a0172008c0070771003600680110032000c0008009127205ec00384890c7e23fc52886310cf2122437887cb00e607cc34286970f5615a4295887b112227943a385bf034e202200cc001001224e400386f102260ddc190817b091218fc14d81810306261c1d788ff1276294420286310fd21a6449b8325183e32ec49f8bff0daa385c0ac87ac8023004400080091272001c00c800c802300340048939076e21fc3788935085e19cc29f893b0022389413584490df2393407d8835073a229c40184c30bc500660bd88ff0046006420283b4804721fc3788449073a1ffc06b401991fe0044528867b0d321172006c93d000e24e4378887f001a23ac6728d9b087a133c23d401188ee2ce2006c001001224e41d183af001a24d40018939000200241d183af001a2cf464e828d024e32940008939000600244c3817b000e24f41d7801919b2237c47f86f10c4e009401183910cf61014008402580062f1c49c8001001205ec55a877d170e0cd40cf8bd3032e001c49e840b17ea1ed46318c4f06662f544aa8c7b1b660fdc69489690fa62e744c38ac91a0e2b7449b8b511aa22afc2d4841105f900663f088df0de235a4069898f10b2219c4d188ff00e601744a684770c7e2c54144817f1ba1003649e87e111be21fc37886730d9a1cfc373818906ae0a7c4974007800200240bd80031272001c45a88c7127e00940008009001a001c1d7898700961f0445f88b5127e231400c4025926a19cc21e88950de20e6c131844919e60ec200cc003112a1bc4000800902f6261c49c839b05f234c40ee8a53087a38b414984f715d100463158936801b001c0068cd9122235a449f8009118e22d465880030f6a318c5e38c4f156a1df40008b8706662f544aa893902f60cd40cf8bd318f636cc3e98b9d130e2b2414a8add00c635c449b8b5101fe315c0938077157e099c03d80af13de2fd420c8019002228ac6958b3d1a66104c14c8acf063a24ac4924019800200240068cd91ad2261c07e8d3505322b3c495831d1249003649f8019000200240c0818312761fa400640198012000c49f800f000e000449c88c7118a22fc1d683a302f61bc442988670736098c4a6828908be15643ef80e9162a24f4224837702d1004623e87bb0cf2282c6668a930f662fea003c00100120ebc1d38cb100061ed46318bc7189e2ad43be8b8706662f544aa893902f60cd40cf8bd318f636cc3e98b9d127e001c6b4801f04ca1fac442893d1a56027449a8b3d051a327462b812700ee189c0cb807b194a101c65c8285002224ec66c830b18be37846998299063a257407e89ef04ce34fc0dd8d211c06345c3de806316a1004649c8001001205ec3f5809d193a34ac3e98b9d170e2f1c00187b518c6313c55a8ac915ba018c49b8b51157e0af42078d3305320c744ae4007927e24e400387eb0139001e0008009000e24fc0c0818312761fa4006c001001205ec49a8987097600c2003ccd91962000c49c8001001205ec5e38b87030606041ee82951ae2049c62f893f07362b7455a877d066a067c5e98c9d032e050c3da8c63189e0ccc5ea895518f636cc313895917ea10644c388951592003c3e98b9d0cf21bc43f5806305c22d4407f8abf04ce27bc48f80fd1a6a0a645678d3f125625dc376821108020044000800902f6000c49c806316a2001c59e800c802334ac0798347167a35fc33984630db2081a006cd3f12720004004817b0fa62e745c38bc700061ed46318c4f156a) (ReplayFast.packedGroup 6 0x321449e8bdb1bae082c153810b055e0ba2003c93b000a000c49f800107be001c49b82f304d627b453287990dea1f4444a86d500361cf2003c003000a00043af84af149d00160018005126e332a001c0010442000c0048007127624fc09287eb17da00046b5834d0a8e0b344d883bd1c3500260018007127e1fac481800112760bcc49e87351be60f9c137877904422434488893d11be01cc49f87eb024a2254600800905121f7c29c855910a2218c4068479151a114c41586dd1ba60dcc015400780020884003893b00060004179826b127e1b541ef8c01001a225448187eb00e60f52006c001028e00ac166871e800f00041108007127a24ec1ef826b00060004179893f112a300400486f11c5a11e423b871115a5001e0008221127e24f443f87d9105e24d4000893b04d60bcc1ef8083000612440928ddb112a001c3788d0308f2326c38687170e22202c41889d90cfa11dc26d8527095613bc2338980800f24fc00084390109000e49d893f0002000c3af87eb05e6084c1f3809d11fa1cac49e80191c3608843788b19112a08e449a8c9b04c2234c22683570ac21c14033871d126e149c33d803c8007336449d80010442001c006893f112a1bc444285bf18a624440078d2b145632743138cb1156a1df45648add000623241278013127600041108007127e225437888850b7e1fac13082f311fa0ea4339859b0b3e0e9469888890dd2009c30c4013967600c45e38bd3002237344b4858916a20ea452586790ce60bcc3e98b8706aa00cc0a18bf500c22f2465c807b08362d8c5b28e03004218042cc824918ee1862007c93f11fa00041d48679145619cc13082f30a7e237c15289d7059a06a40078ad10352225471682930f8e17f42fc8629150a0252007c93f0ae60e94149400d800224ec110800703c628ac378893f112a0984179800d17020d5c569871116421b445ef8263118e0112006c00703c624fc23188850de2225449e853f127a1fec46f82630fcd001e000893b04421bc449f8895126a004c3f588fd002e082c00383e7162600642b087050ffa019c3d48b410e3a326c49b8d1d0079001e49f801311fa1fac55a877d15922b7400188c9049e2cf40188001127608845e38bd3002224d437887b5112a318c1308627196233640068001127609841798083002e24fc00988fd0fd62ad43be8ac915ba000c464824f167a00c41108bc717a6004449a86f10f6a2254631862719623364328887f1a0637cc0038001127e1fac110889500fe021c2de83a5014d001e49b8b51006a2afc522804b1a1600dc024808902860e6c5fa8419001e327403d800701fa104403a400d9a560094000893b127e1fac110806700c624440438053020a00340114025926e2d4401a8abf148a012c6858037009225a40a18bf500c22f2465c807b193a23844d8877f005611f449d893f000207b456c8798801f24fc3dd877f005606a4224800f0525005e49f80130fd62ad43be8ac915ba000c464824f167a00c40008221178e2f4c00889350de21ed444a8c630c4e32c466c893d1a522b5c43f8d030ac220bc00b800104421bc449f88950c9e110c349805b00fe0a4c02983a50d1201ac2de8362802f24dc5a88035157e005c522804b1a16327401b804900f625a40a18cb9050a01da00bc93f15ae1ad4239808c8027189c6588001127608843da8ab50efa2b2456e80031192093c59e8031178e2f4c0088c630fa624d413082f307be020c0268013173a017c6328d77006e34fc378893f112a33643f5867911fa018c17c8b51006a2afc0828d0b0092050c5fa8419170e00940168cb91792344c4bb80470de224fc44a87fb04c6050469f8bc7156a1df456e8003119200c45e98c630fa62e7402f8c651aee342c02481430c4e32c43da824f002200dc5fa8419127e19444b888951a0621fc0318b510fd61bc447e8d310736001c0168cb91792344c02180fd08fa1eec00b80b518e9005e35f87bb002e0a2439681a708562c544c140479a56020455b80fd00ae1eec35a809d00ba24446ae883900a2011c63b84e91ab61b62026c935127e000449d8221112a24f468186511a520f7c55a877d15922b7400188c9049e2cf40188bc717a6004437887b518c6189c6588cd915ae1fec131814104be24dc5a88035157e29140258d0b006e01244b4814317ea0a040468c9d00f632e45e4831500aa01746ae804d01fa24d455f8b3d15ba2b245e3800707be30d2046c93f127a1f6443f882f08fa0e3c3dd81310a7231d2013c357004d01fe34988fd0ab618d41ca87eb112a1cd40768911121a19d43ab8c7700fe351a044c001127624d40438013127e23f43f5826105e61cd40448adb16a502260eb81b4810f24fc47e87eb112a24dc60884430ab6014c34985910ba6016459b81d502021ae2009c93b04c2000411082f3127e05ec1ef808700261bd40da888d03ae1f4413b82d7126d011649f88950fd6276a014cd3f0089008e33c80011276088422186f1127e225413082f300462bc454a87030e961c5438b874f10e22b9c2e2834b00522092043c17b17b23872029c93b00020884179893f094e23a456d87d1095612b402940459a2625dc0228409048601545dc805680ef2f2403b40839276089c171408185520c740404077927a34a432880768103013402b805d1a7e0ab203ccc930502)) (q (ReplayFast.packedGroup 4 0x8a4003829101ce00246a9816b02da03442e082c100da124c0328d370ae1000e5e982f700de24f46018627126a07046588d2b193a1fac63180110f6a2ed46e68969001e00ec09d8b8702e2298c70d8c65189e065c563814317ca2fd40018028801f24d4695893d193a3484148807d007e065c0a18bf51a7e01e2006c93b04c224ec00283e30aee0f7c00e8937127e00540078307001a15f421a85931c6a1fac44b83d105ee25ac2b0830705ee25ac034893503820ba409e822d04522ab44b683031556001c07182c908b606e46a9816d0399003e49f80050aee24ec1f1801d126e1fac44b86f1003e003c4418a1100b200e408b88fd058e31dc61f400f927600141ef893f0aee1fac47e88ca801b24ec00283e30aee007449b893f112e36b449e4009927a039c1a2808b1aa5001e49a803b05ee070456587fd0b2600bc02780410156038c03686e2800b24ec00283070f35001600e8937000e163c49d82f704260012003cb57000d001600e89370de2227c1ba8bb70e960012003c01d126e001c49d84430d261bc4130837514e601c40fe8b0504a9001e00e8c11127d001649b84430d26227c32686a4800732c431386a08003000c00083e31275000600080031276089413e40039272000c0038917127e00140cc87eb11f624ec0008b5b05e6) (ReplayFast.packedGroup 2 0x49c8001003a24dc5a7893b000a15dc1ef83e307a20f6449f88970fd600345ce87d3013a23f40058bdd0e6a006417b893d19b215f400a8e35086a24d459e8bc70b2607045a48c0300de058c65a88d9033e000c1838e151c920ba42b08acb045a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a00000840000a00000000000004000a000000810000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a00000840000a00000000000004000a000000810000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a00000840000a00000000000004000a000000810000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 52, 59, 85, 87, 102, 157, 159, 178, 183, 205, 207, 218, 235, 243] 0x808000400a00000840000a00000000000004000a000000810000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
