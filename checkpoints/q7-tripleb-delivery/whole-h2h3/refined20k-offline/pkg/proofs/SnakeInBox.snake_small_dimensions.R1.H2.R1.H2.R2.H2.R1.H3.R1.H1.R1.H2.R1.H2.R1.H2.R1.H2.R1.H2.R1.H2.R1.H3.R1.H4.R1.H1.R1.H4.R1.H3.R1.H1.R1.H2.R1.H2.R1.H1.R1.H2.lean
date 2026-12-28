import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2f45d89b)) (.fork (leaf 0xba16c2a84d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c23646b899)) (.fork (leaf 0xf21dc39837) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac32863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a23344684d)) (.fork (leaf 0x1d21a432829) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17a2744a81d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3b86f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d452895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2d81f) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3a4738a7)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ae35469853)) (.fork (leaf 0x1021c434851) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5602c)) (.fork (leaf 0x16629c51883) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1d633c6588b)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43a869) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xca18c22825) (leaf 0x120890))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d439835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xc214427849) (leaf 0xba16c0e81b)) (.fork (leaf 0x17e2c45788f) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de33c6588f)) (.fork (leaf 0xda1ac3284d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfa1742a84d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3a472865)) (.fork (leaf 0x15e27c4780f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c234466851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844e899) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1b62744d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235464859)) (.fork (leaf 0x104177) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1aa334628c3)) (.fork (leaf 0xe619c31843) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xde13c1780f)) (.fork (leaf 0x1722a453889) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x14622c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842c851) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x640a813024043084)) (.fork (leaf 0x10e1a5) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433865) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2744d81d) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023e440879)) (.fork (leaf 0x16a2cc4a835) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a232463889)) (.fork (leaf 0x1ca1d432825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1422644b889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc214426811) (leaf 0xea1941a825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844f89d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x19e3346588b)) (.fork (leaf 0xee1a433847) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x20230440841)) (.fork (leaf 0x1622bc48831) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1a632c61883)) (.fork (leaf 0xe619431823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2744a893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe618c29833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c63867)) (.fork (leaf 0x14224446889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e6354698c3)) (.fork (leaf 0xf61d439863) (leaf 0x12c828))) (.fork (.fork (leaf 0xda17426845) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba344668cb)) (.fork (leaf 0xe21a433865) (leaf 0x12581a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744d81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xea1a432825) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0x130830))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1422741081d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21b43282d) (leaf 0x128820))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce394718a3)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x10a16f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba14426845) (leaf 0x85)) (.fork (leaf 0x14227448821) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021e43b875) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xda1a432863) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2644b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea1541a815)) (.fork (leaf 0x1722c454889) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3446788f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4b88f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10d1df)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c32863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39863) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d232462889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1722644a889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615429843) (leaf 0x620bc1682b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2a81d) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da39471865)) (.fork (leaf 0x19e27c4888f) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e2344678c9)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e899) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2644a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ea35462895)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61b435863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2781f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc3a873) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d636c658c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de33c5786f)) (.fork (leaf 0x1422744d88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e434839) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd219c32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca19431825) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x10e1f5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1922a444809) (leaf 0x13683c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xc217c2d84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1d239452865)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234466851)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d63346588b)) (.fork (leaf 0xde19c31827) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3746d85b)) (.fork (leaf 0x106a0b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0xe61ac31843) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x10218428821) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a23346288d)) (.fork (leaf 0xe21a432829) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17a2844e895) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xce595242))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1b22644b889) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1d432855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x102151) (leaf 0xde19c17827)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3582f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2444688b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742d81d) (leaf 0xb4561234))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1da3a472865)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1a233464851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e821) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x123896))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1762744d893) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c634c61883)) (.fork (leaf 0xd619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa25449815) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1161a7) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842e851) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219c32849) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13a26c4681d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1d239434865)) (.fork (leaf 0x1722d459835) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc5782f) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1be17c2d84f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d18f) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x87)) (.fork (leaf 0x1c22844e821) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ce1bc33847) (leaf 0x124898))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xba16c2a853)) (.fork (leaf 0x1762dc598a3) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ca354668c5)) (.fork (leaf 0xda19431845) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0x16e27c4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1a233c4784f)) (.fork (leaf 0xe21b43582d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10c147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x2023846f8d9)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722dc5a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045e8b9)) (.fork (leaf 0xce19431843) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61dc39833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21e434865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x17a2844e81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f42e83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1d234464889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x122894))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1b22844c889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d432835) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615429813) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1ee3cc738e3)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742d855) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1c2344678c9)) (.fork (leaf 0xde1ac2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19e334658c3)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13e2744d893) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x18e31461883)) (.fork (leaf 0xd619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1d239c728a9)) (.fork (leaf 0x13a2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1ea3646a895)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346284d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b85f) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2781f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee39c71867)) (.fork (leaf 0x14224447889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5702e)) (.fork (leaf 0x1c62cc51883) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d633c6584b)) (.fork (leaf 0x1ce1dc33827) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e434859) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ca19431845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16e27c4b893) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d439865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c6584f)) (.fork (leaf 0xda1ac3282d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c728e3)) (.fork (leaf 0x19226444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b8a9) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d239462865)) (.fork (leaf 0x19e27c4780f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1e234466891)) (.fork (leaf 0x1de1bc2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b23544c859)) (.fork (leaf 0x105177) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xba15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0xe619c31823) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842c821) (leaf 0x11d88a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c69853)) (.fork (leaf 0xf61dc39863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2d459835) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b232463889)) (.fork (leaf 0x1ca19422825) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1722644b889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf21d42a835) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4781f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x13a2444688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1ba1742d84d) (leaf 0x11a804))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4788b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f89d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19e3346584b)) (.fork (leaf 0xee1a433827) (leaf 0x123816))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23646b859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c632c61883)) (.fork (leaf 0xe61ac33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xda1341680d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x103145) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438861) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842f821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e635469893)) (.fork (leaf 0xf61d439833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a23346588d)) (.fork (leaf 0xf21a433865) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec59893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xea1cc32835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13623c45883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2781f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1d239c718c7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0x12b826))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7)) (.fork (leaf 0x1822844e821) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1d633c658c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x124818))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021e43b869) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62d459893) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0xd219431845) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10e1e9)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be3646b897)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3446784f)) (.fork (leaf 0xe21b435865) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x105147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8a1)) (.fork (leaf 0xe619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16625c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba3446684d)) (.fork (leaf 0xf21a432829) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x134838))) (.fork (.fork (leaf 0x109159) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2e45a835) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b234464889)) (.fork (leaf 0x390360680ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2744680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1de3ac738e3)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfa1742d84d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea39471865)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3384f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e4748d9)) (.fork (leaf 0x14227c4e891) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d633c668cb)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x17627c4e89b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1b235c64859)) (.fork (leaf 0xee1cc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457891) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c631c61883)) (.fork (leaf 0xe619431843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3344684d)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043f871) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722dc598a7) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10aa13) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x6704e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e42c839) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc59893) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1a432845) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xfa1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc214427811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be33c6384f)) (.fork (leaf 0xda1ac2682d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1be27c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45b839) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea39462865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233448851)) (.fork (leaf 0x10616f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x5)) (.fork (leaf 0x1c22844e891) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d63346584b)) (.fork (leaf 0xce18c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17627c4d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x10c177) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xc758723e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4d897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16625449883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0xee1cc31853) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21c434865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e638c698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2e45a895) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b232462889)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422644a889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1d432835) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10c151) (leaf 0xee19c1b827)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc2782f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d639c718c3)) (.fork (leaf 0x19a2744688b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ba1742d81d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c234466891)) (.fork (leaf 0x1de1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844e899) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d6334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646a899)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x12622c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842e821) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61d439853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2402803004003004)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346584d)) (.fork (leaf 0xd219c32829) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc52835) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ca1b432845) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13225c4a889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc2a835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xda19416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d6394718a3)) (.fork (leaf 0x19626c45883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc4c839) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1d239c71867)) (.fork (leaf 0x11518f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c436869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1b633c6588b)) (.fork (leaf 0xee19c23827) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1de39c678af)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b839) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59893) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa33462845)) (.fork (leaf 0x1ca1d432863) (leaf 0x120810))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be35c698c7)) (.fork (leaf 0xf21d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1b435865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x2023846f8d1)) (.fork (leaf 0x19224444809) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1da394668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x202304588a1)) (.fork (leaf 0xce19431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a62cc49883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0x12681c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744a88d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722d452835) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d236464889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39867) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb0d5a2b2)) (leaf 0x17e2f45d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70a1a6ca9b0697221c5364349912229b21a2c2110b5102ae0558b2485f326a434986ca85e70be417981c0867b11dc23f8089095a071219dcb2302ea13f40ea4169964a05a412d433996461d043b8433792e22f9c4b7433595e624744b4433192f62ba44b541d983b22c8a196c7f3064d0cae4778be511e50ca64fe89ff03850c9e47f88f9038d0c964518a9111d50c8e2c385508643162c592431d92f20c7218fc385070e07020c7c18f129a0c764be81c686372c942c383198152094218bcb230ef62f4c3ba430b824604940e242f195c22b442ac42ef9236247c0e142ed964a096c5bb8256831f2ca44a4818f12990bae1be837903810ba617e827c85cf0e0c1c081c085cb0d5c1ae81c485c73f7c7f74245848a3872170c2451c350b7e1228e1885bb091470b42db848a3852116c22d1a690b661168d3285af08b469842d5845a34ba168c22d1a5908c61188d26859f08c469242cb8462348a164c2311a410afe1188d1e846b08d468542b9846a342215bc2351a0d0ace11a8d04855f08d468142ad801633ea155c25919490aa612c8ca2854f096465042a584b2327a151c23f1905091e1238c728543091c638424b84963192138c24b18c508e662a82710472311a14ec27118850a6658e861a852b2bcc148c86d145d09f620083ee84f72c8c3bd8bbd0ef109de03d81c084df046458f424d9c5e21bc71842459c22000470941d583aa2c8a01acb1f022a00d408d4243811a020a11eca011406070a11bcc7b18fa026e32b809b165108d667f81cd1a0108c668d8d1d02ef1d1c5918177164908b669481ed1a5503fe6758ce916d232fa076ccd301fe3352005c00b19ca334c66a81050016093c12c8ce501da32546528cb70016096411f8ce501da339c6658ccd197e32cc6518277192504166548b67195503b666a8cd319162d74646400b84f603b412c8ca7049e32641268c89048e31e40828231046a08dc11e822d00163fb47f58c088017002c60b422d845a309211ec243185d08de11e8c3c846b08dc626423184623172082c24518d503b612c824f047e091c1258cbb197a32a46558ca5192a325c6458c8d190a31cc6328105047208d46228c47188230d40768c32820b31546278c51020a09ba13dc259049e08fc6678cd1197e09cc65b8ca5192e09de6418c7b16ae31f2139ccbf19522d8c655427184e230c40e48c3284e308d461a426f8dca2c7a12ccc9b039e3272127c23f049a321a11fc24f04b208fc11c823518ae31646288c45188e310461a80eb186509661258c66849f091c63a424d849a092c1228c68849b091c63b424b98be000c630424798da072c6374245846208fc62d4231846e08c46254237847a08dc61d423d848608f46164243848609147f58fe9180d09160058c14848708b4611423f846208e46244231846e08c461c4237847a08dc615423d847a08fc7f48fe7180908fe0058c12847b08b46104239846208d461b4231846e08c46144237846e08e47f38fe5180508e60058c10846f08b460f42358462309c11a82371fc63f845ff42378016303211ac22d183508c611882351fca3f8c60042358016303a118cc1d045b2c6c60c400b962e302a004c009176a002a109c0091766002a108c0091762002a107c009175e002a106c0091746002a003c0091712002a002c005168a001a0f6c0051686001a0e7c0051682001a001c005167e001a000c001167a000a0e6c0011676000a0e5c0011672000a0e4c001166e000a0e3cb1d16322cc20e2cb1b162e2cba0e1cb19163a2cb20e0cb1716362caa0d7cb0f001506b6583800a83572aa400541a990fe001a0c9c87d000d064643d8006831f21dc003418d90ea001a0c5c871000d06264258002830f21240014185908a000a0c1c83f0015060641d800a82ff1d6c003417d8eae001a0bdc753000d05e63a7800682db1c8c00141538e42000a0a7c67d000d052e33d8006829319dc00341478cea001a0a2c671000d050e31f8002828318ec001413f8c72000a09ec637000504ce3198006822318c4003410f8c5e001a086c62d000d042e31480068213189c00341078c46001a080c621000d03de2f5800281db17a400140eb8bce000a074c0070bca0012073c0070bc60012070c0070bc2001206fc0070bbe001206ec0070bba001206dc0070bb60012063c0030bb20002062c0030bae0002061c0030baa0002060c0030ba6000205fc0030ba2000205ec0030b9e000205dc5a5001102e62d18008816f166c00440b58b320022059c51f001102c61788004815f0bbc00240ad85d60012050c2e90009027e1578000813b064c002409383220012044c18d000902060c5800480ff061c002407d830a001203dc14b000101e60a4800080ef031c002407581860012038c0c1000901be05f800480db02f4002406b81720012034c0b70009019e05a800480cb01ec000406380ea0002030c0710009017e037800480bb01b4002405b80d20012029c0670009010e03280048083018c002403580c20012016c05f000900ae0168000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xfd2004c009162506e63468466832b1b345e086d282d707b4257816b03c605740ca41b7964206dc5b681b88bc715645d085548233046408e40c9839e03222f0c7751645177e3bc8b22873b0e7459445dd8002213a108c211161116fe00288808427084c2df45db839e1a022ecc94f1651175e4a58b288bab05dc58e874a8563000415845d3929a2ca22e8c1cd02990e6e1cd8b28873f0e7c59443a187422ca21d2c3a5165110de10684368b9f07b43af45cd8396020a2e5c1c9005d076e0ed8b228b9307b40ca41d783ae2c8a0dec1bd1641171e0db8b2080e7000c03941b383662c822e2c1b9164106ee0dd8b208b870734392425584aa2c9212bc2571649094e1298b248b83084c58645bd80122c4a08bc117163d045608a8b1e8b771bf458f459f8396190215bc701163d0a9e37b8b1e84971bec58f41058012171201fc03f1641034615b80d119e603fc6748ceb19ea1c3466a8cd91986092c6548695195503462cf82a719aa334c08282a719a6167c068824b198a32b41528539046e0a84138856d053a30fc5a48c40820b32fc66181050495034665480d1195516e676a84631dad06d60da8b20860b0c1418681c08b57036406b81c08b53205c32a86ce866b21b419a45a7888a070208dc11b163d169654985a394e22fac534456d8ada314a153c2a719b915062a08fb28b4315047d8459f854e337a11bc23718fd14e629c8c8e8b3b2ca442e89b71291166e5348a6d08a222f42f845999f1e2a547c8459782be0274111435f9d060d7c742452983960df429445959daa25fc76b45938f1207dc0e38591800a07122c7cdf7046a37d22c4cdcb1b5e369a2c1ce8312023a122bfc3ed16c20fda2bac82d100915ce34e8804855b0c7c2ae405980b2184c58f41dd83ba2c8a154c3f317260fb2151ca9b097a29a214fc2c50af611da139c97b12ee2cd212cc2c50ad211da127c3fb082a0fda11fc5030336136211ac235053e20c45914235906a2c7a118c3b112fe2ca2116c44109c211da07ec1c90be103b649389230385002e2b98575045a08c41238d19046a0aa4151800b047e093c12c8cfb19d233f4654827301da32ac67586a318f903b66418c9701da32ac6548ceb19d2322c64680fd0dae2c7a076cca51926328c65c8ccb01da3382151c2a319660ab407f8cc685530ab407f82a91996338c0058cfc8aeb34dc6a045739a8a354a15ccd371a7d091e15c8573054e338c12382a9199915ce67c82a719ba334c66a8cf719d62dac67442a7848e33246638273049708e4657424784720a8c65a4239854e15cc2ba8247049615b411c4575846e32022b9c539192115b62b68b1f189e184c628456d989e016462840079c06001c70245659c7a001471f454d9c96222c726454b8a962c7c78784211e21152e78789d51e21150e7c28a811f0d15067d7856d1f5914fe7e782131fa10aae7eb80091fb10aa61518cb9055614e41278c9485470aa429f8237054514fe29c8c9284a30944592453d88720cf229dcb2303ce01240ec4539991602ac646453599d233ac298c7190e26071a295ce7d1d223a4c7418e851cee2e6c7364529811e020a293c1cf0389148e5388bed14d512de7b184b71ec9148619c81c282672c8c3ba85190266071a28fcb290a362fc44a7451d8a2e1fd41b0451b928e2ca228ccb2308de05e43ba45178fee1fec193425b84b62c9228ac06700d6087a289c82d0ded14464f689ef0385143e58f86fb092e143638381c68a1307ec0fe81c08a0f0a24590450590da25ca27bcb590445137612f815b0449133e0fe8082897b226c45081c28947033c58f40598c2a016459144a189c6110c23b449f895a12bc0e2449b88ae11540e0449993aa2c7a24bcb1f0df6051437b449592922ca2249c569088215721abc97306ae25a203ec25104ae01f4248c2610389123e7b18a451ec9122e59481c70c8a0c744a7448993f629a2243c21f16a6088a238c15d06b911be3b88b2288db12bc0ae847c88cf1924365434f927a0d3a018c031164111963bc8bb90eed118e4c68987038d1186416880888bf15ec1ce445d96e6076a22dca4714962cd2228c9f913ee070a226cd6f1b0910d66dd82651b7910ce4b98bc712d9047608e8b1e88632544594442f88820d4a216c86d153e0d521ddc43b077510ae25e8b32885328cc5f28a36884f1d0451744259f32083c7cd4357828e0d5a20ecf631eca294452981c6874721b457983a288332c7c08fc297023d104608f8b1e881f071c42b895082332c7c5ad811887c70fc45ce83ec815702ac3358b1e87c33a9c75e43d39e3a083478f43d1953629d21dfcfb9077d0f362b58554878b2e7c2ac43c38882154a1e0c92f12720fb21b7c36f1f850efe1b78fc087030e0459443bd88760e2a1ddc5690ab50ee62ad8b830aa10ed637e8bb90dfd0ece5188bfd14690dce579837287470d8c4b443918ade07fc2ab438d8ade155a1c5c58706a50e061d08b8f07450dde7b184b11ec90dd647a8bbd11e50dce436896886df3ef41088fbe86db2e841fa43698f561ea40e14363926e0d8a1b2c9f505290d6e4d4835a86c724d40e141df83be2c8a1b0c8fb11fa2cd21aec47b171e11f21a9c1ff06a50d6e4da89bd16520dec1f7435992e22fd44b543578352071a1aac8ed17d223aa0c7c18f16510d4e2b5855886a30ca414a434f9276)) (q (ReplayFast.packedGroup 6 0x12a625584a88e9325cc0a389688e8f183c58f47458b86070a3a1cecd1dc5021604285cc8e7f106c58f405580aa1a8a0c8c86112e6064447a473d864e071c43088f48e7310141f747359e8e1cce7ad8f6e8e63106c2bf472f90da2a4447a472b84620712394c6250c460dbc31382b9077e0b62254c4a916651c961f98b9507dd1c8e6cc8dae8e3f1c7c5f187218c0e2a6c478471f8c0e2a6c477471d8c96167a38dc60f085917d62fa80fc856f0adc5e3824a881f2ca40c7831d0ca6103a380c5f90e0e1b4237fc31d038e215c2ec45bb963e1c1432f85ba8dfb15bc2a946fb89c608fa37ccb2910ba2b7c24a46f78cca167a279c4f309b11bd659481c7063a194c2ec46f381a603540e0425584aa2dcc12b46e38416082431045c79642171c5b781bc8daf081c10186208d8717dc07e45078a0e202a35fc19d0381062e47588ef031604ca35dcb290af605841ce821d057a142235cc1c10a121ad235bc15502e2174235ac155032e1742359ca9b14d11abe32887050d9d1ab60e3832710c623d2355ca411486071a354c19b16411a9e11a880a8b4f2c840f3803b036d1176591845d03b1110e22185a68d4b058427782c5053e2e9423a46a3806603540cc85ca8d371544348c20b04120702341c2bd05611a0611a88048cff0aec0e081570892082433ec16f0ba119ee59084ef02c219e60d98b79036919de0f181e7038919d604b839c8ce71124338c5690ab919be590803b03ce1712336cb21050a05540da462d8d2e167a310c30f0622070230fc9f1040b219c2ee4189840a055410e4185830a0624517461d9d563ad230dcb29134a125230ccf3f1ea50b767988f0505b9185e76d8eee8c2b3ac476246139d123a7a308ce5d1ce5153672e8e7885b70b6c2a645f19b8237522f7cdc11bb517b62c98daa8bd736546d545e99b2a36c2179c2f31b090abe1578d608bcf35246b0458f9a92356a2b2c54b1ed218847a8454b859218847aa42c98a960b2430e8f328a97152c7a042c985920b7430d8f0685930b2430c8ef085930b2430b8edc85930b2430a8ec685930b243098eb285930a843088ea0854309342c78e8a849b001c2b28e74800f093415082c9000e389a126c24d1cbd0a862f382a10be237b22f3c5e70bde375a2f3c5e70bda370a2f3c5930bd636b22c9c5930bd2365a2c9c2f30bce361a2c5c00110d223d4459884e85e70b442c58d7085a30abc1688d5c8487072c00982e704850abe15f82af1a9500be007800d03920144179802e8a871e0c0f785928a8320b434c88048a7f276c30f4239847218b2138c23919b209c42a18cf0857f08e415f853f19b5109621285408c53109431446258c4a18a2335cf611ee919a67af8f748ccf3d847b946639ebe3dca330cf391e99197679c8f4a8cb33bec17046579da63ba2326ced11dd1191e7698ee68c8b3b4477346439d4e3afa320cea91d7918fe73f8e948c7b3a0474a463b9d023a5a31cc2d71cd109166f082448c6f378c12246359b6e3732319cdb91b9d18c66c68da08017002c6be462f801635ea316ccd9057d08e63168239196118b66568cc485573f1c15542d99f8a0aaa167cfc71f950ae67e28fca81a303446b2429d81a2358a005c0d10016359a123c29d1a99034631682b905b20b3c06882471a2d18b614e8d508c570a746a742ab9f920aaa1b7cfbb06dd15067d585408c533ea42a045a19f4e1682313cfa50b4110967c184248c4b3e04212456d9efe15b2311cf7d0ad914e67bd85388c433cf42a5c61d1e5d0b8678682e085bf3c2c16f43d39e120f4c2a58f1687a70f4c792461d8c361874781854b1e2518761e98f208c373bb430cced90c2f3b0c30aceaf0c273a74308ce870b1f39c42b2c24d1cb50b5e71682d685ab38ac16a42cb9c520b2a2a6ce2505910936003854d0aca388c1268e328acb1594720454d8a9a393a122cdf304890ace6f882b2854b37bc15242db9bd60a82003c5f105b6001c6f4858f1bf1001e0038e068be3374c2f7cdbf0bdb36a42f5cd930bd3360c2f3cd6d0b173564168c2af1a8d0afe6778270855f150c2c582d1057e344467682ae8b1734dc69c454399ae14fe6568cc0846f310411b42e3987e08da155c2e3055614fc7ea42ab85563f72171c2e30a8614fc7e9454385563f6a212c4251f2e150c7c64425884a3e822b6c56d1f2a150c7c5456d884a3e7a29cc5391f26150c7c44539884a3e72170c2e10a963c6a170c3d31e510b7e16f854b1e310b7e1e98f2685bb0b742a58f1485bb0f4c79142d785ae0b741268e3a85bb159472442d78a9a395a16ac2d505ae093471c42d78aca391a16ac54d1ca90b2e16582d5049a38da16ac5651c890b2e2a68e5285930b24165824d1c690b2e2b28e42859315347284245848a0b242c78e008593001c70742b385c20acc2c78dfe8567001c70642a585be0a942c78dfc854b001c70542a185ba0a842c78dfa8543001c704429d853a0b5c0688d1505950a7669b8d3c84e309c416a82c90566344a138cd371a7508de1528539046e0a84138829d0ad914162c5850480fb01f459244cf839602a4267414d839a06840b7814c8bcb000444c8869109d15ce0e586450c81020e0e5808b0105126641685728843179421084988bcb26541f944f78396032c054808289bb097c0ad84f709b911c6257847088cf27144e889cf0946) (q (ReplayFast.packedGroup 6 0x18cc6d98da682931b340a486ca8cb32c7c669868b01fd0b8632c866085970b8433042a5854a0b2a3f2c0d11af119863f2866085af1f947a442d585aa12ac16b8e6a91070b54733485b85aa399216fcef905bd0a261448b208f4b030c42d4379818e28043f642d386060de41694675965215ec33a40cd819a1e923adc8830eb51f660d087d88ebf223c3af461f926a187a316c7950c9618b235bc1970d6d090e00682428fc322543f0487d809e21f2414c4c110511f6e3ed8b288fab1f545914009939a00222f3c62b0bcd229e58f80a70235229645388a50385230642e8a7d119522c624d8552915f17e446848ad82c22c82455cef705bd22a6307846e914727ec4fa8552912f2c8c5498518866f247c33283369127182c22847e18c121f822e0cadd0b8122362238449038117ce2f980fc9103106c1fc487f963e046c5a6811c8cbb196432e487d819a0664385487b85a20bcc22681eb1aa90ede1db8595165121e64d38b2880d72c7c08d8b4f0821019e033806b04411f9e76f83d38fce3bcc1e94255814e2c92098c1310e1a2c7a03bc255164901d60388077044101b6036807504410ede76a83b71dad21de6758ce902621f3c58f487580da21d230bce8317363a1216ec61705b921d603a821e90e71a8434f845090e32c7c4e582a690df27e45344861910e2a04539432590da0c9242fc805179a2032148ca910521216e177871c80df0874037822290b336bc6e247358fca1cd2427cf6f0c4506fe01c81e7037d124612f84908abb0dec2b7855c909b161c0ff85e2909724b449881c28a7b15ec161853c876b0ed458f442b9ec63d9425b842a8fbb36ec3ee8dbc90030ca4400484983e207d45994829897e07145288828908f3b8c7b78ef71eb60b7c422c7e51e8d03e607c80f50439210e32881c690831a8434f81c2907f2ca4161839e8c37025c04d861a907b04545af8116907702ac4b44839938a25a21cfcb29074a2d541cf483794722f4c519404b8096046241ac155164120c640b86550d9520ae3cb8ad1157d20a600181c68bbb21ac2ee41dd938a10b20edcb2303b62d340ee482782aa2096142821c903f056423b428d851a087240eca9f0529203e4f2880195e62afa034c26f00d20452174c5b705d11ffe2c18e8c89e7136c27941ef9ad235ac0f781f703891436382850c8103087404082208ffb183c12547fb824e04a459947f9816207121e1c569078512b625682c108e9086610c821708ed1fde2b580a485d70bac39c47f38ade0e723f8c9b113762cd23f7cb2915a21e8a3f6c2c70f8a17723d0cb290f42175a3f5c693100d1e3e2cc878e848f1de46ab8b23164235140f582471abe35ca394c5990e51152e3df82e3046e12ac3bc854a8cb31efc32c42dd85c61efc16e42c98ef20b8c3df823709560b247ac43d38f7e0f4a315c7790c550b6e25582da800f1de42558237000e39e2165c4ab05950b5625582d48c7312ac31c47e98ef2091a157c2370ef20aba068c77901a109363bc84ab046e09322f6c779046e17b2150c2370ef212ac1508e9e85e71de411b82f285a31de411b82d0857f1de411b82be81ff1de411b80fe8b271de411b85931b6118c600586308c4b166431244258b321092314c5990c5115b62cc856c8c471664311466185c6198232ec2e30cb90b7e3df82de85c31efc77e82e08fcf0b8c79a47e585c63cda2c6c68d0d1e070a163c85f058e2ca227cc58d09f2107c14d85b5020905ce0b985d08fc7150441681c30d2e201202dc1b500b606ea3f0c6850d851f7e21a8dc88fbb1ff43fc81c68eb721a43ad47db8bae2f742e947d989fa05c40ea47d7963e033c08d47d583ae2df40ef47d3964200f4142867a8fa3183c54f88ea85f70bec17f81c08f9f33ac3868ce88d1732a43458caa8f9b27144d14099812e026424a47cb8122098411242398af608e23e4c35f1cee396473047c78b323d74138866b0c52188c3dec36f0c4e0efc3de47c5910622240e147bb910e29ba317ca7d14e50a764e889c507c5002e3bc862f053a35543a787bb00150a7614e800a8e9f07ac6a142e39e5627ec7964237846e17ec17144ab89561d3c59447bf9e0226f477f47bd9f9a0aaa3ddc24701a11bfe37f8b288f7313ec26c47b7964200cc27187b582c206d23d3c8ff0e411e96028870b8066172a384c7090e162cd23d1cb2910be195424a47a1978210c21c0c09b0caa0e02287cb1f038e1814287479f96462a6c307818a808f00c402385ca8f3b13f426c477194fa1dc23cdc86d14750b4e15e82d28f332a6c30788ea85a70b4c1584791806e172a3bec09303890646579877c814b161c2ae4085814a0212004caf10011051e4b4819112e6051c0e3478f9eba19ac39482719ede3dc41bb8f4f1ead08e604b876c81ff08e407f82708f1b073c193478b9cc239da0f5cd6903d635aa2e3cb21038a19dc01c85c68f0323fc38f477d863a10cc19b88650cbe071a3bdc66503851de668781631a191dde591873b146e05fc2ef477592fa197c4b747739e863d5a3b8ca810eba2c823b7cd690f1235aa3b6c16104391da62b5855c8ebf28043ad475d82c211f2004ca970011052e218814b09291d6e42885dc8eb30c2418181c08eaf23bc5f188f08eab181447747539d5a3ad23a8cd690f0635aa3a7ce1f058e38823a5c2bd038112ae70f885f1c41) (ReplayFast.packedGroup 6 0x42c367487b882e0ff41f848558d0e1a4c513413d827a070a3f2c9bd134e0fc2102c85504091be632a86f88f8f29f44438a748f7f2474487478993a616f2287c9190a1d1e0e3ea81cf0ced06360c68720895f1e0c3c481c6854f2c7c1538153095d113e0aa844e8f3f2c7c41682a083172c8c307882d139e11bc0c58153097917ce30085f303850a9e58f89cf1646183c15381410ef312f43bc478f82aa1742087c107021e178237ec37b0df916660b085988ef32c8c30789cf092e1e7a368c6d10bf606d2022c03100891ca65248a4f16691c864788bbb11e91b0e30586c28223044439046278c4e0efa320c55f0b0215622ccc57d159a11da261c289100d1206240891d09850dfe1bf89f30c8115964f9878e8a9727a44c7887a8a7327cc3e344ab93e61ca2171c9e9131e0dfc3f2854a846f0dfc4f4898f0fca16643bc82e30f7e12ac11b85650a710b261bf89e9131e1f94164461386fe184a003c9e9131e1f94003464386fe190a1f0c37f07c10abe4c782ae8bdb263c4f485ec85e7263c4f482f285a3263c16840ff931e03fa226c9e90899164e4f4898f0b2518c64f48630801727a40058d8d1b450dbe4f9836e877f27cc1df4a3d86fe3a8a51bc9e91b1527ae4f48d8889930dfc75244c3946e120426484c30f561ea44aa89eb052528de2408161098613244fa856b08ee2b345798abe93d72a444f58a7d14e9079613f81e503750f4653e89eb110e0f4251ac9b50bf61b2a37cc9b50df1143e44e850e9467273c302873c945b0c9c3ab4a2b939e182c4754481964a1202509c1cd063d14764368a38865b14741968360808b01142e5455b8ab62e142a944cb95fe234a240c4c90986132c548838b085e05842b5829315fe12044f1886d142528a6343850d0da9289e58f841b07d9288e1f78b6507ed288639d8a431291287e05381169437055c2e8402f806e03640174a13948a28e2453c03712450a4e0b0856b08ed04b6149812d114d283e4e7879882cf059c2e84a0d8b560fb2287c9a70d261f32150cb1f0d0e273c2dd850e849b27a41bf898f049a184c30b82a08f7b27cc31487bc94172b3404b8b28941327d42d24a079646183c54d85e08bfb17f42fa45ef8bde0a92502ca7d13d629aa48bc161122d185e736861693e73ed457f8fb686ff3a641bf8e9912423a6a1bfcb2906fe3a6a2c4cdb50b1127c63678bb70da51cfe34a86870e7e0f8a136c26d164919f60ab867c93df2ca442b851a93d335fc1008d808fbf2c946d38db30fbd27862b4837b0aa508061008b24878716dc1bd83c293bf02fc30689aa929f253c2a849dd80ba071249bcf6b1d923d5c76f893693b710244d749d9908a3d6a4ebc2c504591afe0cf86be93ab17c416d49c3858a15a423f49bf8c1a23c2135cdbb04d636f24ddcd91086a366442c49b98ad6088a3e5c1610f9526de220856b0eb91f2e14287ca906f0fd45cc83f28353219441b81a9086526c620d80cf07e126be20d80cf07e926b64b68bf312d526ae25e8756933b0e241f6499b82b205324cbc9a9137a0fda4cac98f163e334c3e782d09323124412d42bf857e263e65486951955261e6cd8daf1229260630789cf11ed25d604d86ce92cf216c73d451b965226d432a851a92cb15a422083c3170a156a4b1c865106e169407380df0d5629442b584410eba2c824afc7fb02311d76271875c92bb101406783f292af050c0a0896c92ab223c44a81c292a30584472494f974e155a4a6c7930f2a070a15fc2bf01fe1f3c66a443196520fc41f689b7127210c24a5cb29134a10c22ebc09b012e175a4a4ca3517ce28da4a3c1a103460c7a4a2c41507fe0fc24a0c19f033a0c7a464c3fd119124fe40b8806927b1e5c403493b854a37146ec493787a63d0a496c15708ed01c61ce807107490a963f282a485b71f9416d42b38fca0aca31bc7e50c6d09163f28244849b1f9412642a18fca0a82495c57b02c211d45d28476924f1a244d489a2924b27d45488a728f1f3d3c16b8f5b0f1e19ac7a187291e76123c7b7492381b2013c2e5432186420a4239aca9b14d1129e0ba84a68c83398473e852b0c763a943208eb90c8a3b3432e8ee30cc622ac39a8728895f2c8c307846e816f057c257847c816b02dc05a847c922f15ec10e477f950228144fd84768bbf2c8c39d877f0bbd1466591860f105a146248ac4351b89244e2b38212913f227c30688ea922328bc5fb8a3091df3d8c7b28a5311dd243e566880e921b037c07386fe831f063c594490b811211fa421c665054d063e421818e9213098c12e8b32920f005c008831e80d7029c0354905802e004418f45738cb615ca481c8131042203238aca79151229d2387c70f0e2a10723f2cde705123792068c7e501a223cc6af40d181a235da479cd691ad6355c5bf8d5491df3d8c4148f6491db1a3c36148e98b6e1ce61bd873891cf0b0c23a444f83f6113c0b948e5812e0a1410e88e39702086a0dec041005a06f2470caa109f628da46fc3ff1665237617386fc91b7067c06648d98d2e1a640e148d783d2079459948d58c92167a469c96917de25aa03ac9d1138a0fda036c1c509220254033c06d00ea019c06448d19a8a179c5908d731aea07ac6aa858e919f106c3ac83e28d170bd434548cd812e0872464c40716651a2e20083f68cc3194438286d0844b088c5ac82248c67)))) (q (q (ReplayFast.packedGroup 6 0x13de10584f696bf181c4784b47864e1cf430387568acf159c5a34b5d833a1e3a55ac651156914762fb8149038d113e0ce844e85b32bcc28e42b985720b62361c5ab005e1b0a5adc0590e151fae3cb88170fd528c639d8a3096b308d41504b57821e071a5aac9b50bee20c25a9c9fb13c127b64f6820496a303fc2c74b4f9cf62d3674889ea96970dec2008a2296930c7c191438d86f60e32393c0cf0e4e0fba5a3c5610ff52d1672c8b408ebf219c3af4b439d9e3b8a0f9cd6903e635aa5a0c54d1596160a426c43b0ad6213259fc69f166d0c6e105831a967b2c7c34a8a58929726944a589a7978617624b8c97d12e101f601080a700f90c6e59282970635150e2a18d68895f35a42578d6a8d87106c342c31f0551176e0e3831d0bb517ce34780bd0be50db64d3836c8cfb27e43c9867c8c6f222434286c285ab18dc16a4245848a0b5231cc6370c71190e1228638859f0dbc16742b986de0ae2264c4c90c8528de2648eba93d7132475c40d181a228da159cddf0565277e6ba89ea88630f8c21848558d2a21520a5c14b1651081648d82048e7f1a4c39f41e583ca2c82486c0bd13bd1fb6074890c8643161c19047a5817a1e921bcc0c506f114f6010801d0a791be606280c70fd9145e21c819b09c61e72278c4490a2d13b62d684ec880f13c4203443d8df22ca2169c43d05a51f663ec8b228ebf24a43af4987930e2c9259dc0c3017e11422f6c039024a079c024807285b717b416d4b0388a22c0a55cca910ad62c840b0888715712ce61bd895c966f26943e64b3192aa29b23ebcb1f0ff61f5a025cb1f024a012a2efcb231042177a526ca4d042123962b788e48beb17fc2fa4b2f811613da596c37b080a1c92298c6c9121a14c2394c7291ec92cae4da88310bee2532294c529119d2c9e39b894902fa170a58ec1ff0fca2c22166c56b0aa50ac616682b096371d5c397805913a2045258cc7e5114f0bfc4534b17811e133a336c9d10e5d028e59081970cd9021e05180868acb3e8c2b24b158332065c0e0425b84ae096c0bb832093b70bd420489db16272e844d848a78332229a588c4bb09720712562cac51ec52a8632e8ee31541287e58f8131143d28fe44e8a688fcb0e1c588440b95f228fa1b6c40b06da1f92588c31f111a145a587cdc50bdd04b60968b1e930f369c4c34529815214a2586c74106c915967678ee311560b2c2b283d31dbe1c7e7608ec882230da43df410d82221c7c08686d28ef32c8c58f882d0ef109f61bd827c96171aac51c4b098ad622342a94a2b90da28aa531c9c914c52c1e32f85da82ff05fc5184b0581161db62b5876c8e67198c3994b0392aa29540e14b01866e148257ec88d05252ad64be85d8889b11342f445f19d923b8c55a45ed8bda10d42f8468b86f61a2a57dc60908dd2bde25e886d141d2bd60dd8b470b89091e12389ea91a323444f54af18d0e2962577cb231aae07ac1264aed99d604dc6744aeb88fe2dbc23c48239046202a573c57d0ad21252276c4ed0ac61034147821295cb205c2c68806827704940f38072827333a409c813a95c711442d147098e1227c2569c60d08a1218e56982da8a4f3d8c7b2841d098212fc293418d90c6063451c4a419482218c51c4517832e145a570c2970229245648a8b248f8712fc23f47bd87a60b5c335cf5b0a7219ac7a18f3b091e1ef23e0c7c10f86174a56ec2d71eb50a6602c829895a72ab42f84ac988f62e9c23a410b82161b2a414ca53105128f66a28b211646355c0f58ac88fff28f43ff46599cee2b2a0decad514da2a045694193806206f42e540cd8cb20afc0668cbe831b064c0c64adb83da0712541cad515052b666ee82b29227066435c44078b5a101c48949b982c226e256bcd7313d52b565368bf914d12b4e21d82928a87150c6b54acb9d1a28f2564c58f08992b1e1018207038100fe01f803d119518be443862e958b29ec7b24ab591563b7c55a48479d221914264865d1d72198c76688469587087c5b68220958311346cd4ab98b462ade3bf8a6c956b0f4c2b24aad889a17aa2d0ca8114d90efe2d083be955717ac4ea4aa99d1a28f475a41b7806e06da0e7cd691ad607bc0e784ae908f211c2554aa783fe2c9254cc8451f462a62552cec90fcd0a966ec82a4810f021c2e64aa38922089a550c8ab0cc6211454ccf5b0f7b3dbc31187bc827704ec59943cd93f627d41e640b981722cca54bc06f14f5244e1438912952b15ac0b084ef111a11da546c9fb13c62a1e2778292950b198c42287338e6612aa541ca81052529ee25f84c1038918be4f18a910c5d16fe18e873d038e0c9c5f188570b7d052e42e8acd029529de34e89cb14c503f646c81c30c1603f2532c9f70eb5184e42e8a7d0c251c9e43e831e8cfb1c9c39b85c28a2f082433e432d8a2e0cb240fc56b103d298e4d288911345298656e8ad71669297646c8a5894b7070c316c6650c592966416857517b220223bccb1f16461de430789cf1085295e2068212943327d4579882a8e5b16042b085588c271cb450c46118c22184a52ac8510bb9292e4be87da907b20f458f4a2b897a28aa523c37b12c909b66dd826d1b79274e43289d2948b27442824a3f905e16f20b3c15102cd289e05381c493e705642e849e993a227242bf448189022c824e9ca511461263e4a6893e921f1cec52989488217) (ReplayFast.packedGroup 6 0x1c34569418f965226d40c749a7934e2ca2176c91f167d096e176825a96ff106c4e8886d06a91fde0ff87f680d301a458f4b5f88962f9a4c3c01517c1076e0ed8bb285e70bcc4c34b2f81ba2d7a55ac0c51711298e48c8a628c272b7c30945f3818217ca251c9c5094528ae05e8a2a953b081c5d44a5593ce2f3a2bbc9190aed05c6229817094970bdc5c54a19956a2ca24cdca4b1651102e54e840a9253246c52a4551923a28621e2c3c50aa10e0e1c18bda8ddb08d43764445888a266a02ac30900a9236e4948b7e83fb07f4597430d861a236a316c91f0c5910864de84208e571cac76a4b4b8b6e0bf45a54c03803a00640f74c018046007c0f74bff917e39625c1ca81177d1b4636782890da103b60768a76959f2a443e34a0b8afa2b3c505882692972a445c1477d92962ca213bc47d0efa06ea04fc917119a01b2015c09f005609da14fc16109de0a7a33cc67916412ff60f685b880cf019c5944973858226421d0caf312e504f60b6813c81032b1c37e40678ade07fc5948097073a0e8404080a100cd2fe6416836910bd2fde3cb893e97eb15ec15e84a080d3106c0344b0d95362c325f9c62111d10026417800897e3110437d4bef811e07f410e4bed88060fec46b44a393a2273c251883697d70b0c5754be9917a0c9c45c814891cf29ec47381c491c705842bd88e3122d086e130821a97cf16dc2c3855c8e573b5c1db872a8a272c7c30486990a251df602d877c88d72ca4162867488d311ac0ae8469073e01c43fc45af887212a41ae42138b5e084a516ca9b14592f9604a821e8437025410d4be3912a23b2515ca9114552f862d5808696d724645b5422383fe24241114bd990122f644024b7996420a140b087b516f206ca5dfcbbf14d909e613c81d796f2075a3ddc9fb08822a443dd4bdf880a26ba4c8c99116492f6e04684f697af2714579886d125e1d225eacecf0cae19743318625059e189c3118bd39ede3d6c42288ab17a31c7c7724195832a1b4c366809b137a0e724c5c2971649109e4fc8a93084d260e4c1898b16692f3e42985dc97972a7c4c04911953e244219ec1c505820cf24c3c987054920ee41d84109793026c1ce4bc780a600b408b4bc583820af423b48cd8512023c35f805a8bcb0a14466434f8d421a7c19481c3069e1792211c30508452f0e271892c9783208441782728e8b09fc11146a78e821d120adc2850922019c0ad84868943058425042518d4e09421a4c349177f2fec53547bd93d63b34771864511560b2c75a8ec91dbe1ef25dec9c5113a21b44754bbb8d2a0fb24a9c655136a254a1d3c2c5074d01a658f81c10b56014403440fd897a03f213ac57104e9261e15f862b1abe2b5c4c34bb98b562c5a440c40511012ede2b5843b0aa522be47f88ae8e531ca47b14ae1963e02a45704af595ea2c825dac08b1049107e20f841711ad2ece0e0862112452ec61618676975f26d40dc4bad8872127c3ae4b8788862e1a36ec9d101561b7458f80cf025621fa308ce590c212ea600682e7011e17320f7c1ef16411bb605586ed02292e9e590828902c206d25d2c88715222ac25d1c9d111d51ed63da8b208f6f2c8414287b6899721b42654ab190da273c4754aaf910e2a04271892488532abc5588428973f0c1c39f489991322102555cd91164a369c21a8aaa8b77274420d85ba966f161c2aa4577910a2cda26fcb8500cd0a2e26f85af051615da412c16110492e76760859514b51cc62db8730973705642434b0385de2c0a485c90b08ed09e611a827897330c7c5064b9787c2191212bcb2503fe1604131825683c3066c33b81e08847236c0e043ef8de60fba082c58508460412146c28905192e56568840e97272b1c166425181560942033c49100ce0712569cb1f143e2b4a11dc22f0476088a4cdc1fb13352e1e0e0850913352a862c6880686330a5c18c4a5b9cc214ac73e89eb0c763b34264865715410a36471828c85032ccc4848281044109d613a821a934f103c18e89a68ecb0bbc52d41db83462e1a03fc07f0126076a13cc1770eca075213ac27904ea071235bc2030d6d2e4610380828e630c1c39840678122019a128cb250b0e05d412844a78b0e129a5c7c94d100d21666cc885905492e2e273823e97130ca42ee41718342080c0b889f280d72c7c091806a970b097c5c24a0d883628325c3c1a103812e160af84869707221c5c0ca7d13c629d25bfc9fd0eb52df64038bcf10192dee40b8693100d2dde6e282b296eb22545714b1199d633a409b8b1096e727ec5344b1190ee2c4409c4b4f90b62d3a383c5f90e0e1b325aac68f16a92dc603781c495a704dc0e24ab98e1a03ea28dcbef0a352ade74884c89507120455c4a5790ba0a4a507cab714d122964528a6d09122a0a39ac89d15a61cd2308ce6d0b061842433c40914451e864338a0e831f1e840c748578ca2176a3c3c31d0f0e09ca3d0c8570f411ed614287b490e3163449f47478e8e21c22bbc57714ad0b3e16782aa96df22445364b6d92de2f8c4b64b6b8d3a298a5afc32716bd2da62be8ad10ab52d9e2408ab88abb07fc2ae4139827233aa38dc9cf0e351f4643689cf0fa12d9630688ec9497194c5254b63864e1ab4302832a85bf3b7c16f4881819e220257dcb23105a2bea113c22f044d0ed64418e7a829f053c1da4b6183fe115c24d831f165d)) (q (ReplayFast.packedGroup 6 0x40c0ff81610bca3aac7368ba103fa16dc7bb88170d8a1ac435e8289051a03cc0c4803d05f60c540518b2281f305842f28eab1cda3bac2db8f77174216b42d980cf102e0a2408181ff0d8a1ac435e80f9051a0fd4079841704460624275803d179d062e1528ad905aa220c06781030316143c2cc803d0fa62c8a0c5c1ff1f463964443856b11823cec0b0884d047226e43e588251e9e3b04755826501e6143c2ca8b071dd623bc1bf8f7709c611040da8941059906267d18e591cc239dc4268acb1e9e0e6a089cb29092a2d9a081cb29080a0dec58240fb9a8a03ea07ec9fb053d03ee40b824703121c6a01ec0cf164210240d28a9b080e00f44168703164a02ac32f866503fa07fc58280fd0a1e073417d83f510ce040c08985b7100a03ec12b818b02da107c538825b1502085c0d941a5905a1c0c33280fd039a0c7c453874110d103f607e84bd0f41062646882bf197e03fc669818917420dec59481a516d616620d2c18906f62ca41c38ba111a203fc669841b05121fa415f8cbf0d8e1b145908247019e1b045b5856b034a03d4079809107e2222c1838309118207bc5df41a5870a0afc65f81f307120dec3f68b29057e32fc02a8309019a35546af856b15ae35a425781a5034e286410e854914ad07ce629831e8313234407f8cd308360a243f482bf197e2c8406785d30b6616b45538189011615ac4124189831200cc02a8309019a35546af8ad71ad235ac0f981a503f2149415f8cbf01ea025c1fa8b6b1651149610e85670ac2237a0c4c2890fd2234415f8cbf0d8e1ac43628b21048e174c2db8575154e149441a8bf911160bd42b581890bca01bc0798b29118207bc5df4bf991a20afc65f8b2105121ac42e98aa70a4a20d407f8cd3019e106c6258bf88acf08742b380fa83df22345908a810ee22de457e80ad1aaa07ba625c56b0bca2dac5944bf987ea15ac07c4525848e16dc55388d101fe334c20d8b21057e32fc06787590a4a2c8446880ff19a60afc65f80cf07962c945318b048a4b0fd407a85a517f214944124bf9954e0f32582cb2900ce24a604b8125007203ea2e9c5d311a203fc669841b057e32fc358800d001e0c24625857f14c62ca22e9caa711a20afc65f85d316420a245828b088ba723442e982468e07183c3814495858e12522e9c2bf197e2c8440b882d10be1ea43d5820113ea1f844aa8bf9047224a459441ef9abe07bc56b459988120bd44d8451f9652147c2e982c70b31314e563882698a31f7c56c4a55911e2952392c9bd0e49313e2ab8bab0aa90c8e3488322989b110452b406d803200840364b35902a206c59a4bfd952629d24c1cbfd0e55227e4368a9f113d20e64c18ed48d6f21b441c445388a61ada5f5c40507dd18f62a989fb08822faa2acc56b0876156231dc63b0c7a185c73d4c4b8eb222023fec7fd163d31264368bca988f1a5c228458f857e163a622c9410e611c0e4e78702988708044054c418b5a16cc5994685914e1a1261fc887168d30f6443873c9877015c20d883c927f1a4c49f484790b618fc73d83e1108d30e6506871a922b24541524c378c4215fa56dc87715da2b6c29a4c359abe2b5a619c307170327d42d243ab95e6247455f4253846a094a0fcc1f9164104be6d98dc8819304bc1d580c88cb339b42c1865890d32a6c43446d58caa1b52286c50d18592d8e4488b80912b221c5b1432b8c0a0caa2fec8950bf930b640b8c2c98631e3c0aa823a8d6b042447a42b582de1ad2158c2b505612c1e3288b06985f224453e8bbe856f0adc58f478995f220cc547878882d3097c0b4498393063b5a51fca93144127f65488a3e91532a4c534486991522c8a37cc9fd10d21be2616c64f13e130ae57f8af30ab127ce4f9815904751bde501823d06c61bda10cc0950af62a0453e827705860862270c4e109021362583c70512fa2c1a614c91d12420b32613c06f04ed05ce0ac81729833112c60c4b578a322d5a3a3cb1f105a1a743a3469b95fe2bcc34d49cb83861f145b247c38ad229ec136835d02ba0712136c2c30f8509ae136826a89430aec250483793a2272c41b4c2582b2005c563856b00dd1e4640b894d100d0c060cf83010f21308e57f8af3129d308621d84a908f919c61bd867084d71f74592800304d6071260fc9cf10da1d244b483270cca1f145e54a3194a628c260ec9f71251277604989dc88f7055c21f847a983716e4001872a9833139c17b87b8982f2a6c288404586220112288c5110f8d30562388bda98270c4443e4c1189ea14045994c0f882e0fec41b423f860a08fa195c8ff0655303622b831e888707042218a1a981702b43ae47bd99d61c34674475591fe1d521cdcec10b2a1ef2118c2c304620e6a604c56908762cda603ca8109c22efa5e9ca9105b1292e5258b2089573ad476786570cba198c5e984aa980b27d45f5ca9114d12f9e4fa8a9114d12f9675a8bd4885b18342164be18b6e0c1c44049ed913627b25edc1c5093e2faa5e7c67916452ece387872897532bfc2178b2494af0b1c52b4b8b847a182c5f1488186f622021a2cb230c1e2a7c19c40a1814202c423a426384c60d1225cc5b712c90d1625c834484730a1411c4b89964205740f18af4808f011c0e0479d83361e7259fc57b17c9152e2a58b2090af039c06d80e110ad2b4e0688d450fd11a9e05f86a68e1b) (q (ReplayFast.packedGroup 6 0xc7c4a387b688670ebc0e6808d0c42104c34a842917e62ca44ff87a9075605f448e8af3110e21b421944438df62c82214c413039a0ebc04686210f52030c05f886d0b6e2bcc49789c5134220040be842908672a440a3c217028d10a631084410df62c820bec7a90e6e27fc22085b70b862c840be84e30f3a10a2209caf313fe1ea41cd83af018e030c2208b23153e1a9c3a08163052a1e6c2588a1508fa138c590440393ca2a444438a7d14e90f9613789d110750ebe4fa85a315210eb6224881e873715f42b483ab16510a8e3a08a93084e28ec21d82a2872f0fd42a283f086b30d64591408d811a2ca400a800d164215ac563839686b32a4c19c4231963e015c570408d811a003400982e707362bcc34a83ad17ce0ebc58f869d05d62cb420280b309ae133441b8b23152221b45d2839111a60d645908059164a082c042845d0ad208c433b43af87062c921d6c39b0d2a222c4488738875300540068ac717690e6e2a3852d0d0e2c7c590839716520e0c59243978aa22ed21c8c6e70dca23aa1c6cb2102ae065c4968bb115e90dfe5908569171206644468bc4869321dc57685910a690cde1848759111a24b204ec09d090d0b8e5c4830a85772a4415d42c985920b8c7b642bb947628bc258847e854712c423e428d844609da143c6bf0885095e3ad8b28844702b423b421983fe1da20b2c2ef086505460a8816508ae1742102c0c706c62ad20c3c9e7040a061c3ad42178d6a23aa109c885168d017e57f8b6c8087010c02f8118841f15ac21d81ff166d083644e893306f621e44d142079652104c23541f98e7e205c40341f3965224743f741d7802a075a0f7c207158e075e15d8a94819b2c8406688d0835726d445741939652023c22f418b861e2ee43104189875e0ea446b41438af20a1c201821281fb0bf42db84d881f3115c3c740b391160c1c3e8407b84ca2c92036c389123a154a01ec03d164a01b45948ba103fe2a442db89cf0c6e221c4378b030b46199426583cc807b2c9440b8da701f626ec01e8cbf057e18ac0688d9f0fbe0acc005863305aa01ec0368a910b6e206c40a8bcd05120dec31b85b30b5a3744152888301660f9458b80f913f600ac4308ba7004e223207cc8870ade3ddc4e78ec103fe3e8c59b855503163d3c72c878910de18bc07c8f3b137203f476a8ed710720eb40d540fd94b63ab40da84ca816718dc1bd856f139e07fc7d180b3110e03f2059ce590166221c4fd8a6881672cdc2aa8f4f15fe21b43c4862f01f226e40b08bef0286004415e8ae315fa11e433280b3099625ac48483fb075a0e920a1c16117de08bc443886f15fe062448985a31646146422885750286307a0c4c62f02c22fbc4718f3b110e13747bb89cf1d8230c410c81c10b5629cc0c984510e5619940c48a5a836b199458141ab841e24220c5c62f053d06262658eac81fb2b5407e8a6880db273c59281ff03122c8c036818b03561104271856b085e154c26583870dd608fc5d241ab948e2ca2036c03d197e0afc31580d1001603ec6cf86330fbe369c592881713760acc16a84351b22062451e85eb0bde220c31d8b23036a2a444368f4f1d8201ec0ff828909e201b47bb8f4f1d822c940ff8fa30b2a143c6e88aab1cc614ac264864503563aac4f58ecd1dc622ac165856b137205840378265160e23bc39988450c5e3cea036cb291d5a13740f9837b07c20e4457f8321147205dc0bd8c1b0c8a2c940ff8b290ade154c26e806d1d5a3ddc59182971f4605842238bef038237440cc804f1556077c73181e70a562b144f58ecd1dc622ac1658733108a18bc79d41ab939e07fc1bd86fd071a132c37588e3088e0e5c2d58a230a520c920c4cb2503fe06240d581f9164a06240d5881b102a13c40eb41ab905a07fc22b818b16ba05dc434418990da273c40d881503de062440a881b164a07bc1bd896483132ca4287820d120a0e244a081ab14be299c0c487988357221c3c4886d17fa2f2c0d5827306c22ba4219420d964a07fc166845509a230e20f7cb2503fe07e459281d703de16920fccb290b4a07ce4fd86fc83df273c0ff89fb059a0d4c3f284cb0392199422841d78c1e20b444b8345140e1e244e78787066e0a8c31b8450836b2c942c381ff0ab106960eb81d4831707fc41a84570299062636189b5060e16ac5068b99128201442e585fb1196040e2718c4c81f307fc394820d13720974215407b9dd601ec5948bcd14c5028e16081c480f72c9407c88171dd616dc14480a30b6e3bac4e4837b07d62c5c2b781ff020627ec03d8447038206642d28b22820715540818b3b17f626e40b0822f1122249c507884b057a07243f086b91645040e0ff88910b4a0d246178b2315020a4c15a81990e95028e5488891014503e659281ff1dd61bf44fd89fd164a07fc1e140a3939207fc43789271262238c4dc81611662122410c403d9ba2369c07d8b25102e26ec6a287e901a2367c3ef84351b2218c431a86c50d621af4363828903162c9436385b71eee033c40b8289020610d46d38d910c6218d407d8d450fd203446cf87df1ba22b6416a89bb054a220c31d86c50a1e00f477580cf020607fc7d189db1cb2221c4608f3b109a08e44dc87cb1e9e3aac1328b0711de2e7201ece6d1cf6160c74884c90ad6160c06788170512040c2878eeb03fe03e406788170512) (ReplayFast.packedGroup 6 0x2c842718b888d4f2a445de469f902e1b5233ac289137119ae2b4855a8c3f066c0df45d389fe2cca063ca8f15f216f2062c5d316510306062844101821be459084e30525030606080c706c50eae4d483aa818b031406387c50c3d195e27182928c9f12c455688770a8518ee54f89be8c3f214c30f4635964a289c4c84403963e183c20187fc8c632c84271805a89cf2c840cd84e70b4d03f627380fc8c572adc2f784c88c2f1a1c3548b23105a2012297c687102a208a175c0d305d514b6296852f0afd17e66a282be8a9735542a545f3969a15142f7c6171ced047e58f841b0095032e58f80a900ae0c2c065811e8bd72c3c3c5427b846a09ea11ec23d0d650afe15f8ad713be23cc2c7433d88da0cf20d2c1a5164506260c4867685ff0bec17f82f50bd60c7c21481fd163d17ae17e82fb1522072c445845114d117a64e281468bcf2bfc2c38a388bcb01fc49e42a5889a24ec1528573886a15ca16bcecd0cae19745e88ec917aa22ac7b18f6505ae294c1e98c1b1dbd174e20286748b972b5c3a780fe85af0b5c3354599955a1d3c25845918cbe25c22c5c4dd0fbd08461088989130a071a2bcc9cf11a5084e4e282128ae73694556447988fa2e3423c45719386242c3fc4567964a369c21a85619b5e2dda07fc0ff15ae277c4798b508a970de46af89df0a9335145a84547965210f642e8adf0a3610f21cbc631072d091626b84dd0c661f7c12242af86f20aba2a2ce9313d514ee7498a3689933a4c26445319d2228da295c8830c7514a64418e7c8a4b216c31d42b39b8e0aca152cdc7054914465698d9c89d72b4c6cf400b95a6002a068c0d11b3913760688d9e89af034400544cd8a9617a2258c54b0bd512be2a58d9a857f0afc2f34497857e18aa07fc0ff0bcd0bb606386a68343221417640a593fe02920bec9f702f905460d0815081f3067407c449598762c7a0b4c169164905ce0fd817284c715c4131448993c62b3a235c43b0fed036e06d8b2e817f02fc2f9445f923e15ca12ac0d704a90816060820483af00440eb42b583f60ad2022c0d9008911760078c248867223c60e4429817e28aa209c88916c9100e24b8b568783272442589a2875f193c51443ab910a1f321cbc633072d0e8644386b2848b2b64122439798a209121c8cb251b4e10d431a437981fe18aa1a2cb251b4e10d4097420796520dec103432990da0e82151c2d30de50a76144867884db2c8c416834484ab0df458b4231963e106c118414592fa05145b641d580262a72052c741103902365458a4905b101fe046868d0d1e1a1c579869507220e5c052807e82fb226c2ee407f86522ca448e856b152221b458f85a311b6221c58189b508822c841b48a75039a1dc45578c4d05260eac05682a314322c8c4c5807f02fa1e741938bd316360954414407f9646066c26683110dae188429d807f063e261c0e240a5872e1a5457986930d0e1a34347808d07222a444368329163e0dec4438a6914ea2a04590826d06220a740468a910d1a1a3c194869515e61a4c3438391110e29a458f839714ea0dec13684d7099a2a04220856b03aa029459241d5846a2c84548886d06520a445e9817702f607545488329161a1d8c1b181c3135622cc2ee41d583aa14ec02c87c30f1a23c214ec85f157a0da45928379162e2bf2052c6e3014909b65488329110e29d45348b21150211042b5886d07c60a745bf872f042e0164459820503860da442f82a3046a2c8c3ce829117a62c9c0bb826d0f061ab21cbc68d0d1e2a44288439195220ca42db85a2869f127c53d8bd285471a9c0b182a2811b02342db868d0d1e0ca42d18a9084f32c8c11a817704f10cde2788758811b1a1c58f808d0d260cdc42a890700a22e640e6873f16521a343478b02811b023434983370d2a1a1c58f841b072e1cfc59483c1069e1a343478329179a2bcc59283af163e106c08c89bd07222db4594831d128617e429843af957e1ea45814391963e1bb4559885e866f1a1c58f841b0d1a1a3c194869511160c1c619830906062c8c2b5805713162814535811515020cdc0e181cd038202a4592433791162c8458f89350bba0b1c19b80a916490d3e1a7868d0d1e2a44571434f8d1a1a3c1948af3060e110442a84430a5e241c1c38b23069e1cec52188e105762c821a7c34f14a62c84271816108f90d3e220830708862c8c39d832911c22c8415dc4e30d7e136207bc1ff1709023620983af0b6e03dc1d78b2109c611042db808d05760e444e889cf163e2ce4594839b080615ac2a8834f18160a4a07bc939125e24d448e836311b22ca407b8a91163e2dfc4ae4391882621b45798969027e12f44368af312d204fc1d7844116420aec54884130b6e02344fa84030ad610a41c883070df50e4609f839111d62c7c07b8c13038600041bc8bc3038110a65918bfd08522c8427184410b6e1a545968b2910560a4c3ae8379015a236458f841b188a0d3a214c8eb01ee162c0e1439b833a250461b434f96420a140b084e308821edc13b8c25063e30da15dc3af082611040468af30d3a1a7c35089c5108222641a78b1f0652000416382bb04021e5c11c885116510aee1cd8801142e10cc2718a91058e21b42be8a17125a0aec211842888672f0c5918c13038110a639d8146882707341d784410b6e023431084130852110c21989d10afe))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc4d341d9965213c422084e303361dac11a80590ab62da42af856304d6120413c84d903b20c3c18886210d36072c1a0829111262c7a1a0c0590de2107c2d58ae084d72ca44da82c70a361e8a0dec44103e6195a0d3c1a70e66221c5908b251522213459489b503e606f20d3c7331652143c7758f77087a3cec2ca89b50caa3aac59081eb0b063b04262876b1aae0de46af85cb102e15445488fa30e6e2c946d3858b079e13c44fd87bb088e35146e88b5115b209145608daf0d7214ac1f086450cba069c1c3831f162a15843c187591cb239b413541a7965215442788fa315223bac44385950b061dac02c81a70f0639641358e6d06820c2413c86910642253a0d3c4f110da2ca42c18059034e3bac59485950b5628341f68e6d13a209ac5ff88f4834f2c7c36f86e90af227c40d38c22879f1ccc59489b515221cdc2a8886d110e19545908817164a13c42cf8387070a0e2418f8b150392158418483db079e1bbc594873700b21bb43d28ae28ddf2c7c37784a50e4216444fc8b27064d1e0e17f86cf918e20c22b0c0590d4628d436789230ac11cde347868d15c51cce39b8733148e2c9239bc7370d1e1a343adca9115c51d2e1a08a0c8e7f2c7c2d58337141904564438b1f0b560e0c054811504622fa43364737902e201a399c07f102e201a38bcead16991c3e565853a8df322e421088f480531a4c01446ad9652247435646d38de62cb2360c9a907810cde11883368d772c0c17788d4878322441e046798d2a201a318c86512d517ce0e48765163d17c6162856900e10ec61d881c48a8b0ed42a245eb8036149a2dece61071d09ae7a78eab1e763b044b38b4d1d9a3b8c2f888ab1596211473b87331cc23d8c7b2893b097e2944135459f8ad6156a2b0c6df163d14e64e8841b0e5d0c0634a858d0602284a0bec91b02f9062659482c50ad201f4038818889ab2b0436044c78e922c2a083cd990ac104060838100898b33543788cd2894b18b4581449d911e2efa23fc1750a1606921efcbbb100d0f2628b87d90c410e960cd8c04871f14a42f942ad936a1a7a12ccaad0bd507d642583aa83e32a44437410182021b4a0d3c6a30d2101f659482c50ad20e9203ccb29058a15a41ce405d893a12940d2405b963e029c09184108083223423f4025964a006403e401d96422c7c37c801d0072009434a8041110e016c06b805d164208d414b8b2315362a9c2628bd90ad626e411585e280bb2f1c03c88870d2a2c842098a9b0d662a9c262805d13ee263a03cca91111a01e4591869509e216ac0008817100e2cac59482bd0ad2283a03cc1ff00bb26e42b582330bc5016e02088871809010602086d51642016c3188b1f0df22c8402080d70d7e0f445fa405b9646066c31840419642007458f80390df2035c2fd8695004a2ca44da883109c6016c35f819b00022c8c209804106d2201411a8bc71642066c59185b7093607fc44382ac80832c8402d819b0b6e221c03c4029925e0eaa00ec0191642007433c86771646017402086f91536221c38781a700522a6c2638a8114d900a602d802909aa29a439b8a011406167a0d3c70f110e0064590801d0cf219dc5918a9b0d761be458f80cf0df21c3c00c8b21003a19e433b8b231536221c26a8ad514da3ddc0d384c51aaa017403081f103ea2c7c5768cd51806351465f8aa70b7a1fa407f84dd18062d4456085891ba22b6426b863305aa32fc179852b1cc614a431586951e763e8c00d85831d820fac1e483df1dd609642ca89b50c8a197429c85690bc611dc2c0838f0e2d14e675585f31d9a3b8c45588450a723d0c1e98edf1d923ad45658b45118e20c46c88435000e369a35dc05b098e2a04536459f8d2a0f241ef841313960da41b18805046a045c05588d50b3e026c35d4717886e310212ccf3b1f462ca47568259181217cc5a28f4f1d6a0b5a387c7170cf2221c387805b0df21a5459080290032007433b8b231536131402e8041163e035c5538bf70e7e2c8c54d87ab0f522aec53486bf0002272a39fc85f046a0ab408b47378d2a2fda156ca9b0ad626e411982ad033a27d453447178cf2221c38786f91642006400e867700f108364e2820c8b7b37446aa82db1b4d01e658f80cf01ae016c34a8b2100522c8c54d84c500f2104c54d848904b22ca44da81d703821afc0e68a6914da11444638a7f14f2230c17786490d96176440a827317822be42de4079963e033c65f8029109a122479d87171a8a1fa466a80ff09ba300c6aa8b51158216246e88ad909ae18cc16a8b1f15da0bcc2958e591cc214a43158fa30b062c8403c819d13c23ddc7608b291d56369c2878595169a0b6c77586471d9a2d1432e85f08e2f0c7c2b5855a8b7b27342de470f80322c8400e86771646069c5408631153629b2262c9fb09a6016c2628a8114d5134e4fd84d314d119e633c81b28df300b41a581b30cf32c8437c8b210cf2138c5408887177d1be659184e31536014a1a5c04100ba0462029ca81069500b6016805302311b9e59081c10d7e1eda1d3c57b074d17c65948eab0b2a3ad42f846e5964a369c21a88628dab16dc52346c78ad6137a362c70f083a1c5c3944545969a1f242a246c3886a2162360cdaf0d7310d449d40af815e0cca35ac69d14b11ac604b87f286330c6459244ab9cb215345a0854509551ab65ca8b288d53) (ReplayFast.packedGroup 6 0x3e8c2ca8eeb1e763d3c7608148810b1b74156405d89c618843ce404d80ba1e4c3ca8955164a06f409b8b2116520134075839d0eb501760de881716f9013607184f101d60154276856906f6101421d850b05a60f2c15186910da607043cb807f0b6602141218347009a2f6c24f8c1502d609a413384a709d208a4599805d082a0cfc1fa41bd826e2ca41bd8b1f019e2f7c5928337164102c6058883e826f04dc1e781371522221c5948b1f019e2c941c18b2109e22fcc437807917c606f43ca875a826f2ca41bd881708d21a1c5d28b2501e6202c09b846288d310ec5488887165215a41bd8b1f07da2c942db886f037a30141008b3688c71e5c6044419963e106443f805916fd0fb61bd840507da04c41928a2281c7038c31742af855e2b5a21ecb13135d0fce1f0864687571a4c1d883aa87db27444e28b38870339641c040e38b6e038a1edc7550e79038e59080eb01c62c7c4368a910262046a0a6c6e30ce1046e4e7835481c711045928b210262038c609814d15220c7c5bf8b630afd038e5908b2518260a5c067830702620534310831f015213dc19289d1139e128c071811a8637222c4428a2282eb2c940ba831a829b08240a643ab87560cec42542cd8b6e110418886e30fca0b320efc04903bd0f5e34687a4809b013423f823517b10f3e03c8ba487970b4c3488c0887932ecc38886c487770dec33543b18d26205c5f180e510110e460058390875f39647368583169d0e7603c88ec8703398432c435b8a6217bc29d43478b4a29642a08c46868333ac38c8ce883b326d40ec810a86771e4c5bd43339aae163a180ce6d076a0be2023c759008d0bfe7318e770ffd02de2b580b680f736f403d8dba85432ca418e82a085f3160c5a642f59cb22d142a6853a85cb22ac7d18a8485af102417f8726856313f422580fc8543192c48f87da853321042bb40fd833603f2123cb2503fe01e459285870ab21e5c0798817101907660d588510b1906be453831e834f0c7c235413180f22c942c381310aa210ec1a94131964a2ca41bd80790b0e04c43cb83ba82630dec03c8587026201fc1dd413181e6205c4054079826201e434780f30866253442f413181e62f6208ac9a90e4901e603c85b7022a1e54098868f0eb504c60798bd8822b03cc42f41098622304c49180d90bf60d6c365407d9abe172a03cc0790d1a1e540798817101501e659480790c5e01f41008797078501f603c8b2906f618bc0798817088215a40ec855b164901e6594829904021e5c1e180790d1e1d6a03cc2990f2e2c941008b2906f6253c2c085850f260f0c4aa8c2313c2112422389fb1eee3e8c6d38f3b035e03cc40b8b2110da2a44148817b1ba229cc0bb87670baa355c123874d1a8a13ac3ef853f0fd22b64122810903d62ca41bd8c231dd63ab47a780f3102e1cfc36987cf0c0a069c65f807900fa107466982db1cb20bcc731854d0a4a14a426484aa821304c42d582970df204243908a33031a22f41d741098892111c1bd8059022a223458a81c903be2fb40844101918e0b9203ec0e70a1901e6594837b0d16100403e807913a216ec04d810113e2118c0e386d90c61069e2d588cf06f616ac39281a682ff01640bb87670fa905e60bc817e853303cc42f41d980fe20420d7c0f30d262f620d3c0a907061b844ba85cc8347369c26a8b2482f721b45488a3902f60a420a6c1570299065602a87e48293162c1228ad9108d04ee2788ae1038104de100880a82632c7c0c682a081e7016411a876b034e08043cb8b2501ca03cc3ec833b0346112c2db8b4881e7069c5928b2101e603943cb87930f2a16dc10083c3160607640e487e481e7069c592879701ca1b5459440eb860e16dc5f840e5834e1e5c592884d034e13143b58d5706f2357c2e58dd1048a162c56c8da7164a200c3ca87930f2e080411a80591e9e12f44368a91177e29a456a845113ee0724075860b0c022c7c53f8b211a8a07ac5a88ac11b5e1ae429580e516560ab40678181025609bc20889d1083602ac47a833111a606bc1b040e58fca13c458f89fb15022a447bb8fa3046a2ca4756856913c20f842f18131019e0e0c20281c1057a01043bf839d053211a407980e5027609bc480866c82632bfc7608ead165207ac6ab8b5106f2357c2e58ac11b5e1ae42c18f3b10da08d440b8131163e106c1188303057a1a0c158890b032a0d1c38681a50492045a098ce6d076a2d34180813105ca39647308e7715963ad416b8b1f046a205c4e289a907d60f641e582f911ea0524376826f07020c9c4d6813705e90b5e77582d70bd62f52180ccbf102e33ac0ca86cd185a0b6c16289a9083a398c5a28eeb17c90bd60f683b085cb2ca44628401058a2f243654131963e029c50f813107ae104202dcb1f019e016a14ccb1f16521014067811f08d108c658f85ab0462070213cc255170d069e0d385b704f106265948401031109e644381f1152206f20f9cb290ad213bc162840100fa17c417a890b05ca15c401d8332816302c457541bd95ca27dc2d14109963e0a642d581090a720fca0d3cb210e662ca421e81a7136a1dac11a8059088206f428b83c9061e0c441c38b93088207cc32b41bd964a1ccc594843d164213c44da81a7037a066c22088870caa205c02c843303b20e1c1c283890fca188415d856109020c042c682c70cfa)) (q (ReplayFast.packedGroup 6 0x26590823d001208047568b291cda364465f85f91b32125c06887df05462c8c72c858308260dec31c863f07c2049c10083c2824f2a6c44380530b462dcc0b683cb165215ec2aa8aff02c211f44438a9b1eee3cec7568eeb1ba22b641d7848d1e9e2c946d384351b5e24ec76083810f0221b41568eb51462197476481270b720b3416f801a847b2c8c00487ab08261ea44e587c5047a2c8422084e302c22ca42bd8477058e081204fc4e302c215ec144809e812b13e404a415d8d722c92004cb29164600240ae8b29058a2c8454685a483270dec31e415d88820a7c59040c985fa09f2053cb2906fa064a004c15d00122ca436a8b2480132c8c5948b25164205740538a9f0af621b4220875d110e0d94004885f13ea2f4c53a88210ec6293c53f836111e1029e0538b2904a62c7c416885e814f2ca42bd843909c614f40b085b5012a2c7c343882d0c2e141c10d8276812b050c271853d089e2fd40b0857b04aa1afc0e08045175a12440538095043609fc06485ae84a715ec21c875d09c614f42278bf504aa1afc0e08621008a0aec5d684910906121442f80a704a5057659185831cb23ab47368d91197e17e46cc849701a21f7c1518dd10c8618fc1f08ad9075e2c945048435082637444438a9b1eee2ca42bd8f3b1d5a07fc1bd8c091e9e07c45b98a6d0eb6369c3b8868d1b5e130c76081f51276165c775838102b90b9e27587de85c7273c1ed42c99156276432387e70cba3d0c3348f571ee20e7211bc2c9046d0a667b78eb5126e08fa147c3ed057d0a0e7bb8622847f15b411f426f860a1bea11fc26907ad07861b8807281c7160c298401f8b062ada00ac0e3002a2dac00f415d9d6a049e1e981271ec5038e0718b25003e154436a80150b6e2c7c2208919138a22744368a911642304c07587e5042e2da44d280cb026319f42074129842e0c72071c015003e038a08fc8b3134d038e44e81f1019710cc14c40b989de0cf2058cb1f019e047a00fc01f0882005400f89fb13f9019675a804187a63d8c7b284c1024d007e590813101d6005400f869d07620cec360401f964a2c840718131163e0194271830d0252007c0988b2100ca066c07186a9164a032c58f830d0a06138c14b8057165207842e381c502de0a0c14785ed084608fc1b3836b057a15a417385b1008202e41cf406596422ca4071856900ca0dec0584065964a2ca400a80e3026222440324129963e0a5c02b805a824f0ab432e8ec9059a22ac4ec866907a609ac7b282cf14a6099c60d834680cb2c7c14b80570836033c08c8a91024e2c840cb8bbf14d22a044fa8064824f2e0c171401f965215a4590802101620e34173401b9e76006c00f8471158a0efa032c37b163e033c20d856900ae2c8424a826f024e04a4185815d06fe0d7403284bb096a31042a940b196520b0c0584131802a1a9c1d585b702610eae1d5801487db1d3c61a42d79e763b2416688ab05ae27647a186690fce09ac76b82b9131a099c477884e873b09ac1ce43d784ce0ae21e9c2ad1d92197416683ce855f03fc3a782ae879f198c4558a9887971a4c0fa42e58c8a1d0c32e82e4873b0e7415c43a3939e1dec1d143bf9e9e0bac54c439d8c46099a16bcf3b05ae09c43118267057210941b7c66905d60ddc7a743478fce188c7a18270867f3d0c16b43379cda160c31f42ed8c323db2175c8450ccd0b5e4228f5c859b3b3c77242ad9d9a1932155cecd1dc90a8e26b86328017002c319426b9f461892134cfa30c51099e7d18626846f08dc28887e91abe163c4ef8d990b122b644b38b4d1d9a3b8c45588451eb636bc49d8e611cee2b2c75a8ec91dbe0f4c7a18f571ee215b41df800b0c6618e429283e10c8a1974334842505560dbc7e6424788062c8a121c6890d8108a60fd8c30841b1a4c106420b80260baa0dec79507ad014e271805283671ac4594419581860bb20b9c04d0b250546101815082d70134266414389ca050a07cc20301f104de21f8172817f228405f40858a8a0c02026c2bf095d005600a804d010a16dc09b862d1642015407ac887139e2a44436875b0d32182c2cd88f6802b2c94590816b032a13c40268551010a06cc0de801501a6082c1f7894f031a02ac07a85cc837b015458e41b3964a2c840b5819500aa13c40268551010a0c0c3ac86f30d22253c0c680ab172106364e784ca82d70214026886d1522273c2148b250aa2221c25287550cfa30f432f8591099624840ff894e8293085c0c681c6826f18b42148a9115c504ae40c8a7f0b8103be54d8980818f273441780c6810b2c7c0678b25052e021420d805704de03bc5908337032a26ba084c1ff0ad62a8a072c5a1036502160268433164a221c54881090b6e07c440b858d01ca221c2db81f10866163440b8ba10aa22efc04280f300f2310c60440e5826e26d432a881710da2a444438b1f052e033c3ca891f07ae202c05580e508322c6c475812b12b61a7c45a85d8826f2cc440480e5010b10cc2c6886d1522221c5f1875711d6253445e80850d7504265928b211ba2038c2788a91110e01342a88b1f19aa0b5c72c81370daa2ca44da865501d6221c2db82470882138c0cd8817152210cc3ab88ff11f20b3426c8481058e09ac5b483890fca1bd4084867d0b1904de1f682471eee3aac3ab88ff120217b4293884d1cda160c1bc8d4501fe) (q (ReplayFast.packedGroup 6 0x1dc40568990847b16dc00342259e9e3cec0428064839f26d432887050da1063e477841d00de0a24383410b9646001c2db8b8081df11442d240a78802029a04fcec9047a2d0c164409587f60fe2003cb23001203bc085800716420b4c183843909f62e7c2bd84e308da0aec29e800d164a142404a809f08c22c7a085c0ef000e042c0c741939e9e3cec1ad82ad05ca197411e418f948e2c92085c0ef0882001c0048b9f0216063c590410b963e2c84004841b000e0dec077830716462e7c4cb8193164a110432b82c3058e2a4c5fa89b709c615ec0ff855d04aa2bfc35f89f50216243c4488289098608141b489630bea14720c9c14317ea110432b84e302c2106c1bd83070326093c0e78013040619cc0ce827f057602d427985d2839f0fdc1c988e31649064e20d85ab07c5063e5fa84e302c22c8c416857b08ee202416185750512138c0b08201122e089459288cd0921001e0c780ef164226dc2208657015a138c5918007105a1a1c2b58b2503fe156c4a0810b05122022085cb2102c2309a05bce59197e163c6c88da70dca160c7a78f3b0a9a02dc7a78f3b197e15345658eb51d921f9c7a18f5704e208fc7b582ed1eca0b745298a51054e185205bcacb1ec60a62003c0ef031e0024590800709c6110418387b9154e25045db4007831e03bc22080070ad62c942ad820c800f3aac65f84971b2203442fc87df1ba22b641cb8b231b3235546a2858f164202dc29583e119aa2ca479d8eeb049a2c840c781d7080e00241af8b2301de11041838a93163e106c7758eab197e125c6c880d10bf21f7c56c83971b3235546a2858f016e14ac1f08f4f0cae0b1c4db80ad02c233542b58b291e762c946d3816d086a07fc217855b0c82398c7608aff0b0a0e241c38941071e165432284f30e8619745888193115605dc11d822f13b2274c144827f158619a40e788c90136001c1f88acb0d2a3ad476487e71e863d5c138823f1ed63d9452989b51432042c37f424d9cb239842de85950c8e19745948595136a39647a7818f01de11045908657058e355465f8d450b1e3aac79d8d9116462c946d3816d086a07fc5a28ec118523ad43a18a191d9222ac3f389d91e8619a47ab8271047e3dac176841d05ba0d043b7824c826b308423e8135093d063e077818f00122c845928439089e13ec271830709b2067c0d3418f96462c8407789f5152626dc48784410cae0b1c0568b25154e01fc594891d136a10cc50c8305165224743d587a915660da44aa85f5031d0c16261876d1372026c24880030dfd0b5e4fa836505b205dc2608829003218d211ecf4f1daa0edc2ca875305ad04ce132867481df2c8c1828b2501de0eec4fd85a481df2ca42878eeb1ba20c145928ec11aaa32fc6a2858f16422ca42ca8eab16460ef45498f4f092e364406885f90fbe0a8c6cc856705aa369c6d784351eee3cec49d852b07c2191419e82e50aca3d8c7b28eb514a6294425f8535039e1b94731888710da0d1c591882d0c1e08f409980ee868f1ffc66a8006867b364465f85f91b32369c6d78b25086a24ec6aa8d450b1e2c8459484331d562c8c549849701a21f7c2b3838f1cc6104c372816d0ede1d4466a831d105a183c4e78b00804b35545918cbf164235142c78024849b093430a430594122c8a16fc0590a410ace2bd86a4854f14d4126416b94f22a245b74127875e3aac55386fc804b35140b540098912002401281271646221c3c08b2501bf2a6c4da84130b6e11040ff842f07161b546148aff14ca21b421381c30c921fb459089b70206037a0c9c40702c20bf42db81ff0ad603e414385ab008a21ec24887451665049e0c98cbf092e364406885f90fbe0a8c72c86391cda160c31f80090a1e3bac7bb8f3b004a36646aa8b23164a369c2b38435109a36bc4b38f4f156e1c6c66a8dd11642351449d858f02da3b0473083810c220bd4093419380122c8c54d80250ad62c940ff884d10da064c5d08413136a221c3d385a50eb6301c5b98bbf16420f3448f8649053e295c3b88aff0fda286451881c683272c840128009164a213443681ff16462a6c2b5816109de104c4da88870f4e1d6c5b98193123e19242f1847914ae1fb457f80de824f3adc02040df9462122a05fcb770ae60aca05bccd5054a049c6758ce910ee1c4c2a1408d85fe3ad2012c9f5011a02fc0048025016e27b41b440b7804a1efc0044025811a2c8c06f80dd0f3e2c8c004830510be15ac5928b23011a000c54d8235054e02dc1448b2102c200940ff89b7152e0b62153c3a1164502de03f8806804b014c012408d811a2c7c5918a9b105a1a1c1538b1f164620b442f408d96460f445918a0916462a6c0048b2100a60234182885f046a0092046cb2113ea0b7c46d885f105e247404689b6804b2c9422784390b6e07fc4db82930b0e11ac05b81a7015a00944a0804503890c163d487ab0ebe272a16fc7a90f56236c4e5408d9536029416c808d121e21b45798aa106ae293c4e08b3484bf097c2e4418f863a063a13ec261167d094e4f284c680130024317825316520dec25c8b2484a700241e88b22847b1a1c416823c82d732fc0b58aac847b197c382870282db2c9421a8da71b2232fc37289d502d71d44258864f01ce14d20aecaed0682260a093c15d1a8a05aa004cb29164615ec590816100120a7c4eb89fb0b49) (ReplayFast.packedGroup 6 0x3d3c79d8ead0b7a010407d8eb51cda2d14029823a812b16dc220855a809f006c0038b25110e27d431b8b21074a2abc027800716422abc44383a502c227d4579817b152200a434389cf0b6e03ac0bf832b187a073c594404f970207c41d183630362095a00dc0951522221c5b9801a808f13a423b847d015a12d40e2401b803632fc24b8d9100ca396458f8103164237443218161012a3ddc2b58cd51e9e3cec068850f1dd63b0402385b30b5a35143ef8ad90a4a2c946d381ff00f6178c7308aff0b0214a4315809f01c6013c020827d0c39013e79d8095163e040c00d850f1dd616547608cbf092e36440328e591642374432180d11a8a1f7c56c852500f63984294862b0c8a19740ff856b02c207cc21a8433110e07c42c6886d1eee33547a780e30e8601044558eb713b219a413582cf04ce188c7b784b711de2b14215813912fa105c577801d1396255c26140479d8202540038b1f0206006c2878eeb0b2a21b465f84971b22019472c8b211ba2190c0b08f770ad6034405b837b07120e1c1c28eab162a2c946d38345052e0d4c0ff84f10fca2b6457f85ab009e14941f283e110ea011c6a2807a816f040c2b5855b1649027e0038b25052e07ac0b08d91197e19645a2805708361b94168813909d211dc23e80ad096a1ef2023cf4f1cb23cec73085bd05ca027c56280470cb1006e7568cbf092e36440328e590206001c5908dd10c86034404a8a91016e351415f87df15b214941f08d99110e07c40f58f771e9e3cec05e8eeb003600d46ab858f054a39842de8ec100823ad45a286e48037001c0818b1f012a2a4459080b7110e07c405e8eeb1d5a32fc24b8d9100ca39646e8864301a235143ef8ad90a4a0f842d685b3165207ac0b08f770ad633547a78f3b1d822c940ff85e304fa16046d3807b1cc216f415680410cba3ad45a286e505a2057457681390e86057c27488ab003502f659483d907d60f2c05e81c917c6229402c82bd02762c9205bc0951522221c5b9810316520eec5924095800e040c59085b708820254187831117261f9459240959e76001c0818095164216dc22084e3110e295c0d58b1f0a1e3bac2c180eb1cda32fc24b8d9100ca39646e886430c7e03446a287df15b2259c55b81270b2a191c32e865703d633547a781431d563b043a188ab13b219a45928da7086a037c03d8d571cc202da0a1c37b072a288a04ac103088216dc58f800716520f0c1bd86d707722c840b0819b09c6050c5fa84d9016a03640f28c11082e02520d8c57b02c20a5c4fa8af305222f4c0bb81ff04fa042c47381e703bd042e0b081e30215040e081888717cd040e5928b1f1642001c5578161052e06c44da856b0b6e110448e81ff020626dc23b8a91015a00a40bf8a1905ad06c65948b21000e2abc58f8b25005216dc0bfc19b17ea09e4022844504aa076c31085ab052e05842bd89f515220f8c14a82d916fe05fc0f181b10436239a0cbcaef1d6d04de0cb8136847b145403b423b86661b9210fc81b0d5d05b63838701051205b20afcec11e761cac0af409f9e760ab432e8f4f013d03ee7308e77043e0892029cdd1197e125c6c880d1068a2b6434385b7006a20b44048d4501f600f46cc899500a5087e565858283e709743a2416d81361db20b5c9b5000e3d8c0c784590cc21abc2fd829c826726d40b0856b0792063c32f885702661aba04fceb5013d01ee6c88cd500f5036606b80d9158e2c2205fcd91017d057e3a18ac5079d02fe22680be80f703fc6cc8daf127601ea09ecf3b158a1cac17241178a2a21d408b40a38146057c2cb84788217130412f406581a20a8a012c3fd119224243a240079646001c0858035197e125c6c880d10bf21f7c6e88ad9072e00246cc8d55004a1a1c41685b710122e845908d450b1e014c4268b24804b042c012884d1649014e2b58aa70bc61a1c2ba87e11eee37447a785a513f211441218b251b4e00f40a08eeb086a36bc6698ec1127605b42958e630a5218ac032818c806b27ec5d585a4804b335458f810b0ad632fc24b8d9101a217e43ef8dd115b20e5c0038f3b001236645918f4f164a10d40ff823d1eee169454989f913ee106c2f1858d15fe3b0411d8b211b4e36bc49d81f30a5626d401a8eeb004a07cc4da8b25047a042c5908161047615ac0ff85e315fe2c8c2d289f713f22a4c14f886d110e014c4e5835d14ae255c51888af0639009675583e1004a0cf44ea80411cc63ad45a2841310da221c4e580c7027a2efc4ab8a79118e25dc4bd8b350d9500d60b081ff0ad605ac4488b6f1232283c53f82c7043e08cc115822f0069087e4dc821f0512026c1cc8809178217620f9cdd1164a10d46c88cbf0bf23664003810b047a2e847608b211b4e36bc49d8f771e9e335424b80d10fbe2b641cb80091d5a07cc72c852507c208fc11e8b230b4a27dc4fc858d082607d211fceeb00ca00944ea423b82162c94003823d17423b0459185a513ee27e42c6856b03fe178c0048b1f08362a4c7bb84351e9e335465f84971b2203442fc87df1ba22b641cb8f3b1b3235544028807046a369c5908d45004a0a246d781610b1e05b4587821d137208ec731852b046614a431580351dd6019411f8eab067a010475a8b45003a25cc543423f87320a4c02940659cc63cec75681f3071e2d14032403587d622445b78035141e)))) (q (q (ReplayFast.packedGroup 6 0x1b6c4f8403b9b2232fc6a282bf1b32125c06887df0ace019416a8007003600d400f8b21164a374421a8da71b5e24ec29580a71e9e1a1c0eb84ef03d605842b58f3b1d8200ec1bd8389070e083458c87e516523aac58a8eeb132a07242ca83e10b4e1b940298e630bc610bc1c78f7702d60b9201dcb2510da2a443438b2109de05842b585530aae228c2c285e7064201040278177031a02ac332807b09a612f40a984c30d0219ec01d899080f72c942b58557031a02ac5908a9110da228c2f3832102ee042c34384ef02c2169c0e2899100de08d4144880880a7273c5928aff0a6e14140c68a8712f202ac33282c108a212440bd8b5904b5013e160805280832c8420381d709de01040428189162a06da00fc01b1642001c58f80b7003d01260b0856b00de028c543401f800e006c58f8b2103ae13bc0b0856b080e229c0278ba10b66007c21d8453095a11e40e085ab010e02e433b803b009219ec13f84a9026a078200fc007003600d458f8b21114e02142878eeb0b2a013c2db8f77174232fc24b8d9101a235143ef8dd115b20e5c0eb81eb1e762c946d384f1052e08c403d81c10b5639b419b808704aa02a41da8eab02d2007c17c86470cba3d3c24b8d9101a21f7c56c8cd5163e3b040af822515da0bfc16886e4810b13bc5948041058a2bf2027c01b006a2c840038b1f013e001c00d803516422c7c05a8f77197e125c6c880d11a8a1f7c6e88ad9072e229c0eb856b1e9e2c946d38b1909e22c7414b823104aa02a403d8ec101b2228c0208087009e39b419b8eab02d2143c33d808507c23bac01d813c813f027c5db40b5963e2c84453840703ae13bc0b0856b09ce1104116819b01fa178c2a982c103ca13d428080b5070e0c7c599828702a2105c0e881d3022e071205bc8a703dd029e4268b24813f114c0d74071927603ea02ec6650319015e4e8841b028d014e25f8ac8809f2c940e0831f0152133c10a825a806b006c00380351642013c34386370ebe0da42618887180a19ec220832f0cad013e44384ef02c22ca42bd82c508020acc14f847513f60e94548866f139e21b45798bd3069e05ec029893900e1010659482c5014d00d601a888717cd00d6003801b16420ac422080071642066c00d84ef02c219bc58f88a7152227d45e983650ad605dc3ae84a1097e1304563898b0c69006e00d8035109a2c9201ac03500362c8402b8a7914fe2a040208b250ad610ec48e81ff0c6e05844da86870ebe0da442f84c30a5e20cc027821d04e6026c28f40578082015c01a86370d0e1d7c1b485231716192437b4057800e006c5908b25087204dc2db846b070e0172027c92b0732238a020c01b006a2ca459080410c6e221c0278a8112560b1c0f882050745013e02088871249010600d8b2516be2ca201ac01b006a21345924035806a221c5f3403d82e210e42db851700ba0c3c1888387172500d6003801b163e2c8421c81710b6e01740ba401b803601044da8687164200d43578b25051207fc4dc8265160d00d672c8cbf092e364403280d1000e006c3e7803d19a60abc3ef863900ae02f46e88ad90a4a366402089b5009e2c840f58d45132a0a9473085290c562e8431b80b71dd60584343856b1eee3d3c79d8b251b4e1b9421a81ff16820bd40c78ec1013e0f4c01a8196817b01044da801b16421a1c3c48b2503fe05b405e841d043e04ca05ece59197e125c6c8806501a2001c00d87cf007a334c15787df0c72366402085670a4a369c6d7804f00ae18dc59284351642374449d8e610a5218ac76080b71dd607ac7bb8193168a1b946a28994816f221c0f880ec80833ab472c8cbf092e364403280d1000e006c3e7803d19a60abc3ef86391b32013c02b8d45132a2c840f580bf0a4a0f8431b88871eee3d3c79d81f11ba20a9473085bd1d820f2c77580411d6a2d143724057809e27d44438a9114d1014e3a48357064e181447b404f8036001c0278053009e001c00d8687164205840cd84e3039e273c5798a9113ea05ec075889480a716dc22089cf10da2ea4592809f11a611141c3865f0cca2a4444386370c422c0c2288a2f0886054c5938148809f2ca402786d51649013e00d8ead1cb232fc6c880070f9e00f466982af1b323d3c2c18f3b1d822bcc0148eeb164a10d454889f506ca05ec5e98b211a8a05dc6d381eb132a042c2cc8dd1054a306c4ea8e6116823ad476487e71e8603ac736871b1aae08da01ec01b1e9e39640038f3b197e125c6c8806501a2013c3438ec1139e21b45928da7068a10d40ff8639007a0dec1c48ba1070e0e145948eab0b2229dc4da85951dd62c840b684f10fca2c5420e8dd115b214941f0805309e21104217826f031a1bac5d240539eee0b941d785bd0eb224ec6d780cd1b3100f6003804f00362c943c48637110e2a440ff829710da273c76086870ad602547bb809f13f6111c2248a730b5629fc53c8b211a8a00f46e8805703e207d477580531606199432483310e11015e5908637110e2a4443689cf0d0e308c0bd829117d205dc397898111ee015c08a86f1034a202c3a581530781027e2b58b25012a3ddc00d8637110e07fc4368ec10d0e156c2f18aff03e207d46e88b211a8a3bac02981b50af1014e72c8cbf092e364403280d1068a18e456c8525164a10d46d382bf1b3236bc49d8e610a5218ac00381eb0036) (q (ReplayFast.packedGroup 6 0x32c530813081f716dc22585870ab903d658f8b230c06043c15b40a7964609b43168af68147028c0538267059d03b61748b4b167903ae5918a9303920b7c38540e38a0a10b417740df96522474568899b064e2d1c3ab86070c1a1ab415081c31426108206ec86d15e62a7c2168363028d036e49785e881af138c0b0828d0eb902be02387fa806f278c01b408d811a1dca005c00b0bf213aa03ec07d09d500ee01d80070c5d01de45580ae809f271c20540418e860aac76a8ed7076e3b244c9854304b22aa201dc03b0d1e1a345488ae2807700ec2b480d706f60104027849d0f21013e40b804f00ed035e591806281872c7c34380d88027004c06b868480772ca45aa80db018600ea06dcb29086616344c740d9963e09b43bc40cd963e273c12340bf90da043205ec86d084e12f2057c2cb015d02de4e2889e80a71194591403d9aaa32fc2c785f91646068c3a88d55197e163c2fc8da7122a068c029803c815f02bc79d833f06de027c05b82ce811b2a94736808c81733cec19f836f013e0ae405bc267014202a41bb8f4f0ee502d654d8518814f3dac05340af95ba19a404f82cf04ce123c050400d801a082a03ec54b06f201f2054cf710505029e7b8856c81473dbc13440a19ede0a0a04fcf7704d5023e55b82ac810f2adc32240859582162203dc217110d01de080801e80e32bcc5d4406985aa0cda032c6bf1831014e6008348809f007c4da86ce803f007c0ff8b24809b06b41b040499522221c19382e3163500f60268dae806b0c9c6244023926a295200fc023003e205c2f2402593ea05ea011c01f007a16dc031803d0b6e3ddc6e88ba1006a160c736801f1cb232fc24b8b231aae0a3c26e82a30c8618fc02080491dd6013c06e80e103da2c840f5805316523ab41f08b25083a30247a7807910da18bc548811b1e762c7c66a8d450b1e2b042c48ad9075e008c32e866304d60b3c13386231ede276445580251d6a0e04179887715da057a031c8870d66104c0f880ef13ee1e544384053803e00f42db8b23008200d44438ba1102e26d4592820f00f221b40f88a9108662c0c1aa875705de25342c681b9037a27344e088fd0b52202c45a895b030229844a9404f803e00d401e85b7164601040248eeb1cda160c6e88e59197e125c6ab828f09ba0a8c321863f110e3ddc5d08b2500a62c9400f803d0b6e2c8c0208ba1006a013c604801f0caa2c9401e85b7164601044438ba1102e10ec59b857d03e22c0c0ec82a080a72ca47568c0907c201e4436862f1522046c3ab8cd511fe23e45908d450a6a1f740f5804d05e605cc2c4838116ee3b04112404f910e01e40f88a9108662c0c3ab894d0b1a117c193404986760f2a020c8170d1e2f8c0798808807b221c01a886d007a2a7c06d804107862ca400f8547164a037a022cb29063a26d432a86ff038e0e245b489ee807b221c00f8b23007a01e401a80410786012400f8b23007a00d40228040809321b45948b55136a195440b8a910cfa10cc3ab835505de2c0c4a6858d03721c7445a895b0bb1011603c83c3165226d432a8441102e2a443ab8327175230a450c8145116a1b2201ec041164600f45904041803e221c02084130d6607c407789f70f2a21c2020cec1006a221c7bb801f0b0639b472c8cbf092e2c8c6ab828f09ba0a8c4368a9103e218bc5908d4503d6163c56085890c7218fc0208079174a2f8c5de875706aa335477588ff11f21f7402288170caa26d458182ef175e06f445a88bd12b629cc5a985d8808b2ca475689e106f60f844fd8c2302f614d40b98dd116ee01c2020c817087627845948b5508662c0c4a6858d04a206f201ac01f0082154401a40419642007c592803516aa10cc4a680410b6e00ec0618ae48083205c5aa8433129a2df458f841b136a1954426804109c61104075830707862c8c549854710e21d0433c880d16f60f7c0e689f90b86267411a8387070a0c7c4a0894902c601a415d804514f6044c2be847c8083205c2198b55129a00ec346880680772b8c54840379486184a01ac035060e2ca42db801f006e1e5c0fc4037806a0f0c5944035803e00d43cb881700fe201a01acb2906f6007c40b856f006a2c8c2d28a9313f627e44fb83cd0b1a2b94404879115fe1ebc3d887b30f5a1e54410882f0bee2f8c2ff8b310d961d8c3b08a790ee21fc452785cf042100d600f8b25109a01e45f180350d1a2a445714035902e201c3ca84511522168a012c71f0599008e76082ac803f001c4f18a910f8d006e11785d0800f001c0ff8b24800f001c00d801f1642075c01d85b700462c540cc81cb01e9008e01a8007003600ec2d98b25164213bc2b585a70092178c01b805304c21244003801b006a00ec2d98b2109de169c024856b0bc600dc0538ba1079a01042878eeb0b2a3b042db8f771b2232fc6a282bf1b32125c06887df0ace019416a8b251ba210d46d38daf127614ac5488f4f080e07ac0b08f3b00460b040508263009e2b244a484b302ee009418c89950dca398c294862b0c8a19740af82f91d56023c1d340539586018c03b4037964213bc2d38b2509e205842b5888d05f600dc2e281e900a6101c27781610ad60b040508263159200940574053892208f433b4049800e006c00f803b174216cc0208b21164a1a1c2b58533031a2a1c02482c10512124456188090136) (ReplayFast.packedGroup 6 0x29c05b8013007e0a1459281ff0186004c067870b061a016435340c3863e303411485e281832ca41bd8067164902de2208029011615f42db855b1649029e04580130afa00a42db80cf016e02ac0cf89411722126c2ad8b248117004c014803f050a16dc04580a70882195c16380c1070a030c30d876c818700fc03682030dcd03062b5855b1649029e05e8b230aee06843508c168117004c045803f126624640338b248117022c05e8b23163e267c2ba408b817a2c8c58f882d133e2664499808300260804497803f014e0734592808b12322ca2053c84b002602f45918b1f105a267c4cc860910121af4125408b850a16dc58f856f0dfa029c0458455049622c435f86f316b502fe0cf80d50e1502de05b85b700e102de05b89330d6d02de05e8b25164602dc009803f164a019c48c86b6816f2c7c4e48513003e272405e8b23125e25a424c886b06d1029e0ff82850b6e101437e856f017e022c24d4067819e0a145948067080a24a2041c0bd1646004c18883dd061e0f1c1f380830e8e029c36b8b2516c203f459484a310da1a6c46940a7810624bc1e3801307ba128c1b94083860e02f459180ab153e029c0a0808317ae02dc06182130e760d42041c0a7040202ac1f483e707ba0c4400980831611029e05583e907ce0f741888013018a030458f83d507d202f4591830703ba016400980ab023a0494091886d153e222c57980db03da0714592892f061e0f7418880130a1207f405386211416203a062cb910dae126c31086fd039a032c59440c384020fa41ee8013010618842278b2481830c1c05e871b1645019e594840500cd02fe06a8033050a025c55c40bd964a07fc244856b0026005414280a702c2138c30f84de805f005414285b7011622c424d802e8117022c1c380d3172208841198c4e814f110401e40a389c60584111875c813b2efc04acb730ee100260058008811b1104183844281130bec18a8313075901e659284351b4e36441bc80d1068a01e200ac015001501e607f810680eb2ca415e80c480db15ac1d4406581120272022cb29080a06ca003c00b000d00f64db80ad0cad00be15a831e803f15ac04a401380161224003400b803e004c005807f077a2c9200fc5b70075004e0098b29001600bc436803b00fe1a34347803d16462a7c2208451164a011401e800b0076007c06082fd1646110434a80131652195443689d1177626741b68b2112821384163817d0bb216344ac8426808b01c42b581ff085e05ec05e806d0252141201ec00b00fe00ec2b58b25012a00f400f8b19164100f60058687163d004e0058695018200ec00f85b70191002e01d85b700ca2ca40058b250aa20ef2005c06500262c8c5948655007616dc40b801f05fa00bc06c80c31642110405f80751e76002c07080e7007a0e244a084e1058e26d437a403d80ca2ca4592803b0aa215ac04a400b9652165465f8d550016125c2fc858b005e374456c80691d562c840538cd51a8a00f418083f301823bac32e803b0aa211046d38b251e9e2c8c2db801f05fa1074331804501d21d4403c89411d8213843a182c111562b6c4ec82db011a028a022c03b08822c942db804480f300ec2a8856b012901d6017881700ca2ca432a801316462c9401d80c3017e154454f8adf13c6288418e87db071215ac04a4013803e00ec00982b11641004e5908b25003e030403a88a700760bf40328b29088216dc0cd84e1005e2a4403c881710da19fc0618ba3002501d603c8075163d030e44d88a1171d01d60178a9101be2ac2032c03b018200bc00f8b4b018600bc01d801f01820bf41bd85b7080201d45a58b1f10da2a4406f8b2511d625943cb806481bf205c017842911362e3a060c0c10a1e2ca2060c0c10b6e00ea060cb250fd600ec106896480cb205c079880a805f007c01d82f701be16dc08180ed165219542208af1163e106c082869510aa1a34347836d133a0e141c38b2115262504060806508a2138401781cd164a0b1c34882870b1a2b9c2ee817718560612082c0ed1652205c4038433165503b6081803b01be007c1bd80ec820700ec2db801f1646110452540df8d26037c5948433165624fa06fc03b0d26205c49e8aa70785030600f803b05ee28345cc8941005d013e00a8b2302062c9401f80cf0182037c02785511651040e38d8b1e81bf2bfc2c38024818300fc06780c1110e00545918781153616dc06f803f019e005459188870b6e2ce41c189d117e6073406e40df96521ab406f891d15a20c745ee8311133610c44e88c3e809f11042db814d0e7100fe5928015164600fc031404d93f6169201fc015164600fc35a8b1e807f01345948919134a00fc00a8b23009e2244095843317b2210443987930e2a0654406890304e61f02080cae9149903f61e28285012e15bc07e404d807e2f6403f86d4807f013459085b7060e04045948551088200fc4a0856b0ab500fe00a8b2316522694095889109c6246426c8a83058e1df45e08a79007e1ed2080cbe1009903f646e8155044e03e207dc5b109fe0412026c0151646208443681dd110a27141ba88fb11fa0134417860701f9013600a8b23104220bc0ee8763110a2714436837501f61b5443689c5153e179449783290766206402640fb910a005459189c510da0dd447e88fb03ba181c417882101f603f659489a51232))) (q (ReplayFast.packedGroup 6 0x402004c0151646221c3c0806b165202f454d871b10da2c940638083001223f447d832d003e2ca432980e708660054591800b019e25041c383850712266c53084e31042015c02c85e10f0a060c57a85db02ae196c31080eb0381015e220857d07120e144a0800b017e0c7c3488a1b05e230ac120824900ae20f2004c887164a01ac594801516461e0418e8a9b00161d5c397890d00b202fc004831f071230340e6820913362c0c178865b00bd00264368b29002a2c8c0058009061e134434d809916d2109c1508b028107005459180c700d62ca421988870f0202f454d8a2d187e071c2df860d13822534481845a802f005c58f407b810e023c2ca871680d70054591806301362c9202dcb251b4e1b0a027c04f1641015601d8a8116f1013e027801500c62c8a027cb290ad200ec4a88b24804315ac54d8b730042013a00dc1590036022a027c09514d900be027803f163e07fc2b5802f170a0a240e28809046a033c035404f807e07fc2b5802f170a0a240e28809046a1a9c02c805a805f07fc3634007802602dc590802f1826252c003402f96422c7c02a83110dae032402780130ade00bc592404f809e2ca42db80ab139e132c268807a809f020c310804f1649015659080550192007c5924055963e2c8400980550d4601645d2407f90da046c375818c801b16dc009800d00fd020e041801280ff16dc009837b0ade003c03f408381a62e42003c013002a0a140b0819b09c606fc2b58441014601b414585b7000e020c0dd831f186e024413a841e8193303418f82b5164902d605a8b22817b26cc095409f813e02f2026c441009901260248012817f0c4405f40c5853603ea000c1ff00021cb2061c4ed002501de490801e806b222401a40458f16011403b40c18cc6027c05080bd859e000413340238002008a017c001005d029e00080a6803f000400f4077800201da04fc001013d02e600080b8814b00041de409b80021b5204cc001064502060008080812f0004426408d8002253a044c001085d01fe00088b080f700041dc40758002178a033c00106a5013e22b82b4808b2aa400c4025840e00940ee81a10e690096317871b163e012404480250812033c44383f113a21cbc45f8bbe804b10244438ba1069a119c45f872e8047213459240018002221c6024021964202b414940199d8216545524011964200e45bc400993a227142bf40078ad6110422e80068003000459240079642067404140019642006458f800700222474004800115e621b44e78a9106aa1814129401980260064011802500420062012c1fd0c4100860ce86e3000e110400489e50042055c2e8402182ee05bc010402386221104004800713ca0c7c07c82b502ee008640e8b228033110400080211646002400389e5152620740bb80f90012001c4f28a21002621b45798011123a00642db80bd110e015c2bf402180260064004886d000e0044010891d13ca16dc15a887d0e4e2a4418f89bd05b215fc0a589d100f61aaa000c0070022004c0108acd123a00642db83070002106c4d88731061a14b42ce854f063e026c2a8882680032c7c0048af30022001c4f2800108ae03e415a817716462a4c57d8a2f10d60442000c0130002241c1c386e680032c7c2db8013060e001c008885d159a247403f89e9000226f404c804500460092022c011002624745798775050a07fc00389e503221aac309876c800316dc0098019163e0c1c4f483ef000200442db891d00122c7c00389e500fe00940c88a3f011a2c8a012cb1f0bfa0442010c01300422c840b088e48043004400387970f7d00462db801300322ca41bd800f000e00440098b29004a2f84010402580422c84594837b0026013c03340218012001c03f8b23163e20b454f89e515e62904066401180262ca41bd8015008a15bc0ff844500ea124c23986f30382121c11981d4801f003c008831117d500660148b20800f009458f80a5164620b404b80210032001c03f809110120a244568108814b02945904097812e2c84052c0150ad607fc2208007050a138c01e81610c3e056a04bc025163e00245798441000e01fc2db8b23105a02cc060809703522a4c07a8777038e197c2b580a51642020c4a089e8814b053c4b74097957a15d2041c00716420a1406b4025800e01240128029164101261c381fc804b001c0678097088a0294594891d0012020c436829715e616dc0128097088a001c48386e6804b30dc4e883350e9202ac0128048814b0e0c5f940978186001c067828b0ad607fc0048af3088216dc59180971646030c0048af30b6e2474062409796521574596840506f623a460780970b021614251831b03160a044368a9f014a03740ac84db14620d72062ca9f10da15ac00380f703fe1104590828509c600f44db81610f962ed40e282771462000c4a0839b063a291410c40c3800e16dc027830711021544594403f807e002a004c5b700120c1c2258b2109c61ee44a0846a81832aec2ba401791b2210c0e1400983fe005c0048587089616dc590844f0ed202f648383870dcd005e2db80bd0022005c0d340bd802605c43738013002a01b459040b780522c82053cb1f0e5a257a045c1fb1735020e2db808c8053004c01f8029163e1a7404182010472298c5944083817a2c8c0148499163d00a6009803f018200a4041808b0afa) (q (ReplayFast.packedGroup 6 0x2c943b2860916422c8c2208a9301362ca44a08385070e004c1ac846f02ee002c21185f3063d00061838b25000a16dc0098b1f0162033c008802f128a1cc421e840d09e60002008cb1f0836004c06783070b6e1a4c5dd8945087a103427980018b6e2c940008b1f018a106c00980cf002a02c40028010802b07fc59240119666029c0968051038a059c18f400f81362c92002c005088200f4590400d964620b4183801306f60e144a0831f16521bcc0e4870b0c5a2a4402c83391605002e1048a1a800b002c5948007164616dc009885d164a2c8400a800d000e002c594800f16422c8c0028187002221b42db80130e620c3418f80f902ee01c44884015801207fc4368a9f012e221c3c089e314420c7422080670ad6209403b85e71422175a008cb23153e2c7c416826d11b20332007c0291641003604b8b248017000c05b85b706f6004c202800f0016288c18784410101002e58f800716462c940ff80b30019000e0018887177e2c8c00a803b14fa002c2b58b2102c201540198a8100da2bf44468771015a0a140168aa6801700ec54080108007002c0278003163e18b45498b750016013c2198003163e2a4c4378a5c80172c84592856b03fe00ec5da8003163e20b42b58b2503fe0084549804f0c1e221c136802500ea22340e489cf0866005a001c021003a00ec0018009164a002c18183090d220d0c20d862f009e222c0678a930ad6012400c875900ea05642c28581004a02c408c8b210186008a012c5191892063432f83268047048c05740038c5e00740058b25007607fc2b580490006006403a8b21050a26e41198b2503fe15ac03a85810b0a00ec0678a93009e0a140b080c313721f2c02389090ff608ac20b87d702420d0c03f401980761eec446802b1502009c3da4003964a18bc04b8f4f003a002c01280490ad607fc2c18eeb1ba200ec0678021024a000c72c83910c8636442888da7164a10d40978ad90a4a013c2ca8ec11e7600ec4e889cf00963354736854b12ce016c03d878b0cba1c3c3a188ab13b219a404f80a90ee6006455480231d55000e0188aff009e10cc43680211526234c0558003105a1464307865f006a0174290400390da2bfc213800300422c94549804f007602c419280e300b20c74208873b02f209ea018c0750f7622340158a8100621ed2011c23916410076287804e8017009402785951d8235145908b25012e3d3c0ff84351dd637440108d550722369c01d8e590b06190c01b803b087a106c4438b2102c200ec142856b00422c9454980230016027400e8109012203c40e2809301c900de73680090e3618fc6c8823919aa3aac2a58b5100f20ebc5cb872300b601040224025964a00ec4ed802480432c9400a81ff007618bc1a6888716422a042b580110042056a016c06516e1008e04e80ad141d002e0058b21018601342b58161105a00ec142804f152622a44fb809d141e21bc05687e3040226e4037807500ca02ec0e28aff00722c940728585109207dc4ee806107fe105418b8053086e1824512897f02c9002e52c86970d3203ba004c0090b6e00540318b22801300545918dd10e3633542a580230ea2017c0d180090c5e3cec01f8eeb00d63aac7608b290b2a0e446e8801516461c6c66a854b00461d446aa807d1536017c0428ad900d22e5c32e8b1f001607b459280cf110e177c05e80c700ae1cbc4e8875700b204641858123024a19f4436863b1606072c3c080e1083a2c842c18e6d06021d0c45580b905d6006404f8aa901421e2c4ec8e591e9e102427782c1093e0fc423d82fa804721b40358b2900e6274400a8b23110e0dd4011806b165200545918009110e1e0418e8b250e3633542a583790c5e3cec4368ec10b2a00fc7758eab1ba2160c7368aff0b0e109c7a780e313a200b40358b29164a005459188870f020c742c3886d15fe109c07189c113a2002c38d8b1f019e10cc06380bd15360164306894d16060bbc4b686ed0cb604fc2df81c71016204c22d402d945a010c12287430c7e22ac5cb82e113b20304329802c80471e0418e8b25004607fc03380830f760e2401b408390da01ac59480151646308c046842701c501ce01f806b16523b042ca8eeb00e622ac3a1808280e7002c00a8b230e362c7c59280cf00e6016408c8123024a2b140358b29001200545918b25007e1c6c66a854b06f218bc79d8ec10b2a3bac7558dd10b0639b4122863f172e1974175809f014227640528f4e81072c9400a8b230e3633542a5800900d63aac6e8800b05ce2b6401283ae80e70024592803f002a2c8c38d8cd50a960de43178f3b10da3b04443806b165216547758a9b1d5637442c18e6d145a0d540218653048a1d0c016863f11562e5c17082eb013e02844ec80a51e9d010e00a8b230e3633542a5803f00162c7c06788870f022a6c0358eab1ba21d5c1738ad9075e22ec45b82a90712269a016c9c113a22c94005801516461c6c58f80cf0012031c443878100d62ca405e8a9b1ec63d9420e85270e522944092802d0696010c03988210fea01643ab85e108de060c50e85db14de258401bc8b9023d002600a8b2300121c6c58f40099642005400480b516462c940f6888700d62ca405e8a9b0016033c01b80c70bbe110402b87570e5e01644e88119007a0c2a02fc0151aaa152202bc8fd11f60cb41b08a6104e6) (ReplayFast.packedGroup 2 0x600040028941164100062208005002600040048b21050a2c940038b2303fe1c6c58f80490b6e0e142b5808913e61b9a002c01f164900060008307001e2ca459285b70886002c002801e801716dc592801303fe15ac044801f070e0e1400d86e6800b00140e6800d164100162198b23105a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800080a000084014002000000000080020084000000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800080a000084014002000000000080020084000000420000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800080a000084014002000000000080020084000000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 86, 91, 101, 115, 157, 170, 172, 182, 187, 205, 207, 215, 231, 235, 250] 0x40008800080a000084014002000000000080020084000000420000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
