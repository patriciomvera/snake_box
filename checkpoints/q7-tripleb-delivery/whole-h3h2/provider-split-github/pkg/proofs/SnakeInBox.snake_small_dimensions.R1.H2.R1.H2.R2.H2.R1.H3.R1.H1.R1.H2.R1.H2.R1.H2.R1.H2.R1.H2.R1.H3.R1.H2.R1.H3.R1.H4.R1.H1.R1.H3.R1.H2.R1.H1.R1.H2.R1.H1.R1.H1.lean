import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2642c83903a06c0d019822) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x111197) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3446688d)) (.fork (leaf 0xfe1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19a2744680d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x104147) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1c23746689d)) (.fork (leaf 0x16626c49883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62ec5983b) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 57, 89] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1021842c821) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x10f1d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c6588f)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d44c839) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e3346588b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722dc53837) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1a233c66851)) (.fork (leaf 0xf21dc33857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10d1ab) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(bitC h 40 1 1 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x202304588a1)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x1b22644a889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c456891) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f637c6d85b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722dc54839) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1a232462889)) (.fork (leaf 0xde1b435863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19224444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21d439855) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1c237c6789f)) (.fork (leaf 0x16a2744c895) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f42e83d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x87)) (.fork (leaf 0x1e62d459893) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de3446784f)) (.fork (leaf 0xf61cc31833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c23746d89d)) (.fork (leaf 0x340580a012223846010) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43584d) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2b45582d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x114621440))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ea3946a8c5)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023045f8bd)) (.fork (leaf 0xbe16c2781f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b635469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f63746d85b)) (.fork (leaf 0x13e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c63847)) (.fork (leaf 0x1ce1bc33847) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b235c69857)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de33c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2644a893) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1ea3545a895)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ca354628c3)) (.fork (leaf 0xd619c31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa34c4a855)) (.fork (leaf 0x1021f43a85d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023e478881)) (.fork (leaf 0x1762d4598a3) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10c145) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a224446889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2ec5589b) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1b235c64859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1c234467891)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ae2644b893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1822f45a89d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a631461883)) (.fork (leaf 0x1021842f85d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1e22c456831) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4778b1)) (.fork (leaf 0x10e1a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1f636c6985b)) (.fork (leaf 0x11318f) (leaf 0x105603262))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847)) (.fork (leaf 0x1822e45a899) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d234464889)) (.fork (leaf 0xf61b43584b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4b81f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x11e23445883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1322240c809)) (.fork (leaf 0x17e2e45b897) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c175) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1822f45d89d) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd219c23827) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x5a034)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a625449883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x2023e440879)) (.fork (leaf 0x1762cc5589b) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a23346284d)) (.fork (leaf 0x1da1b42682d) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a859)) (.fork (leaf 0x19a2744888d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f45682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e639471863)) (.fork (leaf 0x16e27c4b817) (leaf 0x115623444))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1a233c668cb)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x103133) (leaf 0x1da394718a5)) (.fork (leaf 0x13225c4a889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23344684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63746d8cb)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce19c31827) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x1722d452895) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0x13a2644a893) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62ec5583b) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1aa334628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b62744d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235469855)) (.fork (leaf 0x104a07) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61d439863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14224446889) (leaf 0x132834))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xb215c2a853)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b63346588b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23a473869)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c23646b899)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1dc39857) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1161ab) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x13583a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 20 1 4 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18e31461883)) (.fork (leaf 0xfe17c2781f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22844c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x10ea1b)) (.fork (leaf 0x1e22c456891) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023c4778e9)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b634c6585b)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x20230440841)) (.fork (leaf 0x1722dc4c839) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d232462889)) (.fork (leaf 0xde1b43584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19226444809) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca33462845)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x5602c)) (.fork (leaf 0x1762dc59893) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13625449883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2ec5583b) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba344668c5)) (.fork (leaf 0xda1ac2682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e891) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235464859)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xee15c1b817)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c234466891)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x1de39c678c7)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da3746684d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x122814))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822e45b899) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b232463889)) (.fork (leaf 0x1ce19c23827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be3646b857)) (.fork (leaf 0x13224444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c31823) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1d239c638a7)) (.fork (leaf 0x1762744d81b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba3646a895)) (.fork (leaf 0x1021f43685d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x85)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0x124818))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a228448889) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2ec5583b) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21b43584d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x17e27c4781f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15a2444688b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x13a2540e815)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc2b837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac5282d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1ba354668c5)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1a632c61883)) (.fork (leaf 0x1021842e859) (leaf 0x11a804))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13e2744d88b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3a43c86b0d41a630849052)) (.fork (leaf 0xf61ac2d83b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc7d8df)) (.fork (leaf 0x10e1b1) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439853) (leaf 0x123816))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023c4688b1)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f636c6585b)) (.fork (leaf 0x12223c46889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722d454839) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e334658c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc4581300))) (.fork (.fork (leaf 0x10213d) (leaf 0x1d239c728c9)) (.fork (leaf 0x14227c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15623445883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b837) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc39857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x2022043c861) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x6a054)) (.fork (leaf 0x1e62dc59833) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16625c49883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762cc5583b) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21bc3584f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e639c718a3)) (.fork (leaf 0x10d197) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1da394718c5)) (.fork (leaf 0x114197) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3446684d)) (.fork (leaf 0xde1ac3384f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844f891) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x19a2b44680d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x14227c1081f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19e31c61847)) (.fork (leaf 0x1ce19c31847) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2744d88d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2e45a895) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de37c6788f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x109147) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3546689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ca324628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1111d3)) (.fork (leaf 0x102a03) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2d459893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x102145) (leaf 0x1ee3d479873)) (.fork (leaf 0x1662ac51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a224447889) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e26c4b81f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xda1341680d)) (.fork (leaf 0x1ee2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x10f1ab) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x116a2b)) (.fork (leaf 0x10e195) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17a2ec5689d) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1722844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b635c69893)) (.fork (leaf 0xf61cc3585b) (leaf 0x1298a2))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822c456831) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x114a27)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1f636c698cb)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1f22e45b899) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3686b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15226444809) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b627c4d893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1aa3144a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x4e01c)) (.fork (leaf 0x1762dc598a3) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x12e25449883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee1cc33863)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1da3346584d)) (.fork (leaf 0xfa1b43582d) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e899) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13e25c0f817)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2c45682d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1be35c678c7)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023045f8b9)) (.fork (leaf 0xfe17c2d81f) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822c4568a9) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a3144684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3345686d)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1622b41882d)) (.fork (leaf 0x1822e45b8a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19231c62889)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be3646b897)) (.fork (leaf 0x10ea1b) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ba3344e85d)) (.fork (leaf 0x16a2744a893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1021f43a83d) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x5)) (.fork (leaf 0x1762d459893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31833) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16228448889) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf61cc2d853)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b633c6584b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc53837) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e234467891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1da2b4558a5) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x16e27c4c897) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0x1021842f859) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3603c0600b115c2b048030) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xee1d439833) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x1141a1) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x11518f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xee19c2b847)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3184b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e2844f88f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13623445883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x15222414809)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc39867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 88 [87, 86, 96, 72, 120, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xee1bc33863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x2022043e861) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5d03a)) (.fork (leaf 0x1e62dc59893) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be33c6388f)) (.fork (leaf 0xe618c29833) (leaf 0x12581a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13625c49883) (leaf 0x133836))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc35867) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4e821) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1b23544c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x112a23)) (.fork (leaf 0x1da2b44682d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e639c718c3)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x13683c))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1ba36c668cb)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10b133) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b635469893)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63746d89b)) (.fork (leaf 0x10f18d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1dc37867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c69897)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2e45a895) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be33c4784f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2644a893) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3a473867)) (.fork (leaf 0x1762744d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea35469855)) (.fork (leaf 0x1021f43d85d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2d459833) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1f63d479873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16224446889) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x17a2ec5983b) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1dc39837) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1622b45582d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1822f45a8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19631461883)) (.fork (leaf 0x10aa13) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x110a1f)) (.fork (leaf 0x1622b448831) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4778d1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1f636c6989b)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xba15426845)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b234464889)) (.fork (leaf 0xda1ac3184b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1922a444809) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae324638c3)) (.fork (leaf 0x103163) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5702e)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16625449883) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x2023c440871)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a23346288d)) (.fork (leaf 0xfa1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f89d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x4207c0e81b)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11562326a))) (.fork (.fork (leaf 0x10615d) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1622b454831) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1ba3344684d)) (.fork (leaf 0xde19c2782f) (leaf 0x122894))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6985b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf61cc1d833)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1d232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b235c4b857)) (.fork (leaf 0x15224444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x14227c4e89b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c63867)) (.fork (leaf 0x1b62744d81b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b235462895)) (.fork (leaf 0x1021f43683d) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39833) (leaf 0x124898))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x20238440861)) (.fork (leaf 0x1f62f45d83b) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2444688b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc39857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10114b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1da394668c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c634c61883)) (.fork (leaf 0x1021842e821) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x17627c4e89b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x10d1d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf61d439833) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45a899) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b633c668cb)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722dc53897) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c66891)) (.fork (leaf 0xf21dc39837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(bitC h 40 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee19c31827) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762cc4d83b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744680d) (leaf 0x130830))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021e43a839) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e639c71863)) (.fork (leaf 0x110197) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1b235c6a8d3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bf444b810304a50a0648889d3135509e648c814e84ef06042824273898e2d02138cb33137218ac326426f82a6094c41c88d284db2cdc0bc84850339091616f824484d72b4c55f4269874e0e8c0a842679522098e0e48b3684c300245838a8f15d22c9212fcb4115962b8412c425d8f2e094a12dc8cf17ea234a12ccb41158a3024560425793f627f40a7425391be23640a94251823227c40a7424f8af6237c44c424d8ca22cca125c42509d6130a124c95d12be054a123c6551665091616c814c848713b4261424191fa24040a7423f86960d240a6423d89aa1d2a11dc33d0672053211cc341067e053211bcfd91fd106a60d48e32846b06a47184233835238ba118c1a91c5908be0d48e2a830b06146a4422d830a351a115c1851a89089e0c28d42844706146a04189831234ea110c1891a71086e0c48d36841b062469a420b831234ca0c5c18b1a3908260c58d1a840b062c68c42038316345a0ffc18b1a2907f60d18cb683f7068c65a41f5834632ca0f9c1a3196107c60c88c948333066464241ef8332320a0cdc19b18ed06960cd8c74831b319c0d2818d18b107b60d28c5483d72cc42c841e9965e0af20e3cb2b0541058e5958162811b2cac04641c18142103c09241bf9222274c4d041bb868e05320dcc82f14ba286a0d7c82f14ba216a0d6c1570b9e241c2e141ab9c8a212472341a99c4e000471441a78f021e0c3c2878702a623d447b8b4c833b071459b417b965e1b0c0bd4195824a00940954193991a323c0c7c5d91671062e68881591a25062669786c31a61061e68f8b851a41061669e81651a7d044e3168b3a8183044c673400b801633dc6738117001606840d18cf70182329c65b8cc9001633e466f8cd0822f32ec5bf8cbc8183339c64e8b73193d002e0d380c1034632e40d08cab033a326c0cc8c8b022e061c0c4818b031e06140058fe71fca306a005c00b185106160c28c36831f064c620418b831e313a0c4c18b18bd061e0c38c6e822f065463e40c1834606840c88199033633346678cbb197a32dc6538ca9193a325c6428c77022e06340c48c5718b2314c62380c11889045e633811718c1069e6718cd0834b06946218155188906960c48c46834732b40ad8cae834306440ce8c98832306840d18191031a06246348c6b18c6315c62c8c53188e02fc62241a3833631e20d0c199190d06760ce819b032a31ea0cec1991911066e638800318e5066663f8157190106560c3819118d9061e0c5818718b9062e0c7818b1899063e0c9818f187d064e0c981951fca3f8c60c41958016309a0c9c185186906460c3818d18b5061e0c581871895062e0c7818b1879063e0c781911fc63f8460b4191801630920c7c185186506360c381891891061e0c581871875062e0c5818d1fc23f7c60a418d8016308a0c5c185186106260c38c390312062c7ee8fdb1821062e0058c1e831306146164187830e06247ef8fdd182506260058c20830f30bc0c2cb2f1855002e5958c1c801300245de800a830700245dd800a830300245dc800a82fb00245db800a82df00245d7800a800f00245ca800a800b00145ae800682cb00145ad800682b700145ac8006800700145ab8006800300045aa800282b300045a9800282af00045a8800282ab00045a7800282a72cc45968b4882a32cbc5958b46829f2cb45988b44829b2cac5978b428297002c593800882872c8c005413b963e002a09ccafd001504de54d800a826b2a54005413393ce002a098c9e50015048e42a800682432144003411f909e001a08ec84d000d046640f8002822b206c001410f9032000a086c80f0015042e406800a8213202c00541078daa001a082c6d3000d040e368800682031b3c00340ff8d9a001a07ec6c9000d03ee363800681f31b1400340f78d4a000a07ac6a1000503ce34e800281e3185c00340ef8c2a001a076c613000d03ae307800681d3183400340e78c12001a072c607000d038e2df800281c316f400140df8b76000a06ec5b30005036e2d6800681b316ac00340d78b52001a069c5a5000d033e2d18006819b168400340cb8b3e001a064c59d000d031e2b08002818b157c00140c38aba000a060c55b000502fe2ac8002817b001c2ab80048177001c2aa80048173001c2a98004816b001c2a880048167001c2a780048163001c2a68004815f000c2a48000815b000c2a380008157000c2a280008153000c2a18000814f000c2a08000814b000c29f8000812b002429e800a8117002429d800a8113002429c800a810f14c400440858a5a0022040c52b001101f6294800880f7149c004407989fa002203bc421001101d620f800880e71064004407185960012037c2c9000901b6163800480d70b140024069852a0002033c2930001017e146800080af0a1c0044055830a0012029c183000901460ac8000809f055c000404b82a60002024c0b50009010e0598004808302bc002403d815a001201dc0ab000900e60538004806f0294002403580f60002019c079000100be03a8000805b01c4002402b80de0012014c06d0009009e0358004804b01a4002402380ce0012010c02f0001007e0028025000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (ReplayFast.packedGroup 6 0x6a410683f31c2d08361f08e24840708d410183f31c29080e1f08e2283e708cc0f983f31c2507ce1f08e2083df08c40f783f31c2107be1f08e1e83db07b411581171a4e086a0f6cd4b1aa106960d28227041a080c69241a59a96353a0c9c1f3073e064c0f781a503da0f8a277c6bb1671138e2bf8b3289b73e1c5488f8882bb05640ba815c89ab00044208820899f055c2e485c287131d6c3ab8a4a869b00041c442ef82b20bba1a0ca5914b60d341a042a782ae0a9a0d7c005035d092e1258b4084fb09f459f44cd87322e6c1cd44cb8c761cac0d644c9873a2dc41cb40b782b602da263c4cb1681130e2618b40898b13345a044c18e9e2ce225fc74d167112f63a98b3889770004410417d82fa2a7a0c0c181160112d6002885a8963193459944af8c9e2cca256c7cf167512ae3e58b3a84c32754130429780020a5a253c0a3166217ea0b7c16f13d512760ac815c8937059436b407f82ae01fa018c1550061072e0e58b36836706cc59a41b5836a2cd20dbc1b71669119e2338b3e88c3118459f446588ca2cfa231c463167d12560ac86a68517001c14544938e062cd2246c6fd1669121e37f8b348907060c58d4481958a2d0223dcabd168111e63e88b3a88ef1d2c59c446995862d0222fcabf1681115e2628b40889f055c2e144478fa62cea20dc7cd167508163e48b3a83eb002429b419b95060d6c50b4117840a2ccc08b8d0519a233ec67e8d070cf6339c6758cd7033632ec0898cbc822f106c0fa8ce719a2335c08b819a887b0e6413483a50742078c0f28b4a836306c459a4437936a18ac4d142e185c20b9c0a6443581aa03440a6443396661f742eb824c885b2cdc0ba819c88572cfc233846516262e844d04423966e05c40e981ce884325c44bb8b4c883f2cfc2338ba108c90f8e1f18c6483eb07d467743bf877e3eb220ec3bf1f55106e0fa8cf08327064c648439f873e328220cc1db166d102e59c87850e9d101e6e787891ba1100e0f884130cde049a1fdc19502a10fe6002815087e738340f88e0a87e337746e78b911ba10fbe74b88e11d310fae242827c870f094c1c38152839b073459b43e983e22cdc247806303390f960bb8b36864b2b345658b4c84fb119c5ce845e83f7122c23541f184fa2cda0d1c1550ad1068659c875317b61d3a0c8cb3915a2062e358874a83131afc3c18776830f241c481814e825f04a45b8812e830b0e941d08b4a82233a5c1928e988183269460089a08017061c1f2818503120664696818b03f607c400581910342068c6868cfb1a1e32ec66880c1197a33f464786411665030664a8ca9018232ec67d81111939030665b8ca5196a332c66f80c119e507c60f88cc519a2336a0fdccd103f6337c67a800b1a1d0f966a58d54830f35a46b383e51aae061c6ac43e5833234a4110822d0413352c6a9419984120f940fa8cf5033207ec67043e59a1607d46778ce71a1233f45c18cfa83eb066466d8cd0833706346604199831a07c4663418d83ea0f941f4819903360f8c0c643e98326324a1f2c39f19450f8e630806518c50f8670c80071c350f7e72980051ca90f6678e84131e350f2e7bf8a851ef90efe7d4835b1f4d0ef67e481831f9507f67e880091fa507ee0f88ccb03fa0e7c0d08ca683e307ec1de819303e10ef61cf8ca48327064c59943bb84f226821dcc6b90e950ede59b8485075e09a41d9c17303a607321d7cb3703ae0164131439f993a028c64f439199f633f4348868b02a507264dc85731129071659b81c500aa07221c6c9b90afa22521c4c2b505c20a5a1c3c82d11390e0e1ad8aa309990e063c2878304a50dfe2e8875486df1d4459c436d8d721d421b4c32d0f320a1a1b1c74916710cb63cd879f04a50c9e196832702a10d0e04c815083770d0c0dd435f89922d02036c39300da0e621adcadf16710d6633a815286af194c599406580ca2cda1a9c431085e05321a8c46f08e62d2a1a7c8f311f2054a1a6c68d0d1e2d321a0ca5f14b6296452e81530d0e1a245a6433f9ebe29847b0433993522f544d54335967e119c5cf8460865727344ea8b4c8453373c1148dd086531a4c34a8b4c84f3246c13c432396761b6439f87ca863f24644d1431d8c4a246c4d1431b96761ff439b87ce86331f8c3e54315966e099c2468313970e072a188c79316990c3e6c28d9a861b275c4d643078bd61de2179c6c105e50c1659f842509060bb217fcb3f084a121417642c593720b1217acb37039e2e2413142f395de095c178ca4f17ea294a155c2ab16690bbe35786a685db117c59f42e59f2205f47c942c993720b2216bcee707523ba216ac33309910b465608beb158d0b3e75d8ece859b3c9c0b78f2885833ecc16042cb974e132a08ac841022a2942164c62113520a3e604828e858f2cec3158b0d0f9d0b163158b0d134903ee07d8fbc858303ec7dd42bf94b629645a642bd966e111421e81ca856f1e0c3be42af915e225a082c10516690ab65268c0f14a10aae08180ff0df903e607c8b34854f186c2e14105820a040437e42a5966e122c13142a3914a225a07dcfb703023ee207cc0f901f61bf2150c9b9051d0a663a0873f029d0a5612b8abc8527237453e88968523189432641cf839e2cda147c621051b275c4d2428981da03fc0a9428791b623745a642259b9e08946e8428596661f8c1384283966a)) (q (ReplayFast.packedGroup 6 0x1dd45f087728c6b1c9c59c450f8fb62ce2005c2370a1e19246b586470c6a002a324c1ed0015191e3028d568c8b3ccc4f98f34846f347c2778d208327064c5998581046d19067888f0f0c7f272c59946379f8e07f231ac199022d18c631985f1089d18be55c8ab114950ace15983a30991047e08f8a528c5b209c50b418f831e175c1bc45bb966619d42bc85bb0c472f14257461d8cee19e45a645bb8b762cca30dc617178a15a230ccb39016602e435b8571020e0dba153c5f1054d15a659c87830ad1185e59c87830d6e0dba090c8970242225207fc47701fe130230ac03f0061047e08f8a4a8bc3094c2f081528c271b0c0e545dd9d6e3b3476f85dc8c23094c0a9882f11390c8619081508c1f35fc0f38d808c1b35b40f7460b9d8e3b6c7784609967212fc5eb84c0860f094c1c08306831b33440c646079afe1c3c6c046059afe076c6c04601814204922ffcda71b5d0ab6504847681fb03f408382ac8bfb38d441a8e368bf71aa424a45dd8a5a14042978f070a6208c42ee45eb8f0217aa2fcc6b714be28522cfc7830b3d17b61348378820304041b745eb8f0e2d322f1c25302a620e446a45e1905e22622efc5f50ee5177629a8f3b0bb23d1c2edcf571ecd17661ec839f01f60fcc10482c1045917563c281528b9336bc6e145c3912e2fb444c45c1967e121417645bf8f0a17bc3bc40db966615e444b80d701b62f141ab45bd8b96113a2ddc5790cea0d5a2dcc57d150622522dbc5f3089d16d659989c30afa2ccc2eb87eb096116ce43c8883143d035e06d80d7095d03ae23b80eb06dd16c62af85708b5f11d459a86b9150e28722d6c20f042606722d5c0a1072516a654884628b4f26c44de82be8b4b2a4424588ca8b4720ac26a45a183f207dc2a0459f8d7e1dea2ceca9108c5166e4f984608a7b094c3c7853c8b3308145ef84ac834715cc0d145958db61b640a745918aea068a2c4c1770939161e0b282688b0b18e459987dd0ce617444dc824c8a8f10d42a3458395ba20cc50c42ef8db20bba2bfcb330ba619cc12642b78d7e0ada2bbc15304a620ec46a4571943e2874417856f8d6e054a091ca1d0246285a2b6c9af136e0afa2b5c38104a615a635b84be8acf27bc4f8814e8acb209c25d45638bd61e142b0c77d17ba1de22abc9ef0aad078e27684f908f507760ee81e304d1157e52e8a5f02a5157641384d48ab7063c599455983e212b2189cb370626098a2abc82909a9155614e82968aa70ae414b4551968213b4261854f83f207dc0a6454d8ff21f5c256454b83a6075c134454983a6075c0a84547880a0f522a2cb35008a075c0da45438c62113a2a0c2e905d6053229fc9f513ee053a29ec2870f16094a29dc9f50a0720fc25d45019dea0b5a27fcec31dad13f674e8eb2835706ac74344f59ce63a1a1f0ce731d190f7e1f083de89e737546f543e39baa37c2111c2231b7d0bce6d58dbe845f36ac6e2420d9aba35da0ffc1ff1ae107be6ae8d70835706ac0f7820d045e38f20d5c1ab1ce907be17981ef0a06380a179c2f30a0237b2179c2f309fe375a179c22309fa3702111c22309ea36b2111c22309e63672111c22307c6361a111c1ff044635ca0ffc20b03fe357a053c0ab014e0bca292c9e30b3513ee5498598882f2bec49143cb95f618021dfcb170bfd0ef658b859485872c5438e427f962a1a62103c27f040d05ae13f816a834b105c161408f89f6023a0bfc52502fd06360c68ceb034a0f2c681420b831a082c1de8cec85cb0b941df450585ca14121ecc3d90a0914e67ae8f6c8a6f3d747b545359eb63daa299cf3d1e9914c679e8f4a8a5f3c2c119452d9dca3bea295cee51df114a67718ef88a4f3aec76845239d263aa2290ce951d51147e74a8eaa8a3b08ac73f41a99bee06a228dcdf9035114666e68de08a2f372c6f045159b9a378a288cda31b6d002e0058d928a1f002c6c8418d8a1e0634661450f997e33620fecfc103f908b67df81fc84433f047e242099f7e3f1208bc1171af507b608b8d788017045c0058d7c833307b46b041178a1e08241168221022e0664695450f83da3592284c1ed1ac507f67e181fc81f73ed407d43bf9f4a0efa282cfa3077d10767d0841c87e73e7c20e42e59ef60b921eccf7905c90e7e7ba839e846b3dcc11a42339e3208ca118cf1704610b3678a82cd07b23c82166c2cd1e5908ae721822a844f3904113421b9c7e086a1efce3b041906ae11783f307be38e40d58e4887bf0f7c72b43f39cc639920d4ce090351080e703820283e738140f943e19c0207ba117c503045e0f846ff83f31c1d0f861f08e1c8a0737a4280cdd309ff36f427ecda909eb3664279cd8307c735bc111c1ff1ab5082e68081a483ff0f2c1f182230416348c67f81fe87c7352c6a643cb99d20ef665f8cd48327314c0c9423798a2064a0fec23703fa0ef47e741fd83fa3f5a11bc23707960ef47e643cb83fa3f52172c2e51f1e0f2c7c242e585ca3e621cfc39f1f1a0f2c7c1439f85ca3e5a11ac2351f160f2c7c0423585ca3e52119c23307b23c92119c2cd1e6108c611883d91e4508c61668f2e845708ac11881ab1ca108c61ef8e5e8457398c7364227844e08ac0d58e4e84570f7c72e42279cc639aa10dc21b044e06ac726422787be396a10dce631cd10836106821b0356392a10dc3df1cb108367318e668353) (q (ReplayFast.packedGroup 6 0x1b41fd453389da16aa298c56b167108ce1198532843708cc29841f383e6086a0f6c1ed1b19045e08b8d8e8a6719e429942cd8cf23d22115c2cd1dda3c12113c2270bfa08ac7404739844e39f233dc2271cf50b36166867a84633c24118473796721fcc599470781661c1a38bc9c30e2d19063208b3a8c8b1f74599461b8c362ce22d1c9ef0b4515362a68b3a8a77245c29d45438e56173c2a1455d93de157226bc72d1671109e1ad84d686630b6421383308b6f244c2db432791ce0c9c47686448d8f2464363458988521622398c7230b8e179c22745998b322cea24ac7290d5a1b6424a45579206155a397c6fb06b62a9c1af408d8ab60232106c50904191c9e56984688e3b109c214814c8e331cb422f47178bae1c4a38ac57911351c4e4198add12811c46783823080c3018401847078abe1adc50c47058d621252381ca5d107a293a329c6b916710d8e59c836308ed04b620483d48227044c599412b82562d94096452f8a5e14c20e3c835038d18de33d8f03059914e667e813f19f50f6679f8f431eb214e41ec80fb0c6e0b041f98653073d1c0620d8be709551bfe74b8ba31d31131e5a084571752131a37ecb3b0fee1f6425646fb96262cea345c68b16651be631285cb0e460fa21b1cbe106c51bd66dd84071b863762328cb350afa19421d9c3b3166d1bae0df8bd105011ba64d58bd1134108a65688a1e844b08a41128b4a8dc3243c489814e87d3244c2fa844e87cb0f941f443f19bbe0fc46dd8dc28dbb157c52946d796661fac3694553884e154a369cb33137215f425746cf936a268a366c09d00fd1b2633c8f468d53122c0ce41618fbe29fc241401b82c2006c2898b3b1626128425b86a90e5a2ce2359cb9706ed1aa659989b916762ccc31581590d522ccc59d87dd16711aa625586a904f2241406184b1095e156c074837706ea157c41a8b9701ae226a354cb3b0c56268a353c7ff0b4d05864f681608d4b18f431d814e8d0726ec4d983768ce72cec31e815e86331f6c23b41619676058418c44b39092132218cc62b166509561cc8b99072d058612a816102b209e459d8b1300562cea12acad1167105860b08ad11671070e59d85950631058600d8b3b162612cc25484b9096e2ce4396815f166a070c0b08a1917de28720afc0a9014a057c59d41c3893a1b0c0e189111562095452788490991114e3fe877284ab05dc59b41c395de2b220dec0a1073105b63ee85d70961057e3ed85950955011e50c8bd9143d00ae39b8aef159100a600181528037006c59d863d02b218ec33986d280371a0c229851316762c4c283850b096612e40af8b391522006c59b847f090a070c57781bd030a1a9459b817500961b0c59d872d00062cd40158029036a095402384ad04e22ccc2e886bb058a100c55c80a3023e1b3a00dc01b16761cb42cc81f1166e11fc0c280590d4d006e59a801b166e11fc2a486cd0309057e0ac8b3b0d922ce41348b3702da12740af8b350d662b4435446d5908a12ea369c159029e210436346d188fe0612367c18902a51b3659b805904ca073a365cad115911ace59d87db0d651aa657786a88d931cb459c46a783ba073a341cb3b162612cc25c8b3b0d0618ac59946838d062cd43538b388d8f27d42b246c5966e072c5b281cc8d072ce45998b3b0e5a1f743418269058e07c41d746bb8c5626e44d1469f8d1e03aa015c04b005606dc02a826888a72cec58984b30972114c34f46a993da2b2234fcb390d3e2cd459d8159150a2b4435c86a90d4d1ace59d8abb04f21b6c25546a98c7a18ec316c14f0a7e18b2353cad116761cb43ed815909561b6c4f68aef04f22b22352cb3b0fb61cb459982850c5626e42e584ab063e165234fc69f150a2ce43538aef00961b0c5688b3b0e5a000c4f68b3702ba16c41d787850d491a9e24e8197166e01640e5469f8d3e1274134816d166d1a960f8877a8d47120c1a046a184ea0672142cb330afa0a1234fc15f04d11a764f68aed159100a6016802903691a6625681f1039d1a5627781b48d1f1f6c3f081b28d1b02840934685858e07c4131468382be12740b68b368d0304a401c81248ce718f413c463387de3a822dbc6330b6d0d6633983588aab26e44d2433186620ae42aa429596822bbc14a419b904e066a1b8c371174a0dca33fcb3702e6074c0e5464582ca054a320c47917aa111a2eecb330226111a2ecc9c113922d3226dc4db1eb214e432985d8846f136c32086451d4e3ae475085dc833308dc6b68b37166a356430281991aea362233ec4db0bb114be320852e846b136c11a42cd8c820b32284c2370a110f7e2fe83de843717f410d42278bfa089a28ec5fd0a3907b611b81ec835708dc0cc4117846e045a0c9c193046e17f40d54223846e064c11141ff832608dc0ff420b846e064c105418d846e064c0c64511801614421ecc4db07b10b9626d82e48a0b136c282439f89b60e7a299c6450a6514c632285308463190411842338c823c34119467b8c8a3ce233cc6451e7519de15c8392805706c401581b68ce32ce438f866f8f0a0682336c1530abe20ec528466995220bb2331c90b121a053a330c48502ee067232fcb3f09160bb232cccfd0cf633ea305cebf05ae182a32ac55f13da0bc2329c33f1ecd19463f584868c9f274c4d6464d967e11d4232464b81f60fcc16086368c93) (ReplayFast.packedGroup 6 0x10dc59d47c98f9a2002391c3e107de205a28dc0a50e45089e28d8226835306a4113451d8a361472110c1a90a3903ee07d8220841303ec10445278f92149a3e6c7c91d991f2e3e48eca83db07b43e64117822e1f32101cdf504051ede6c587ca83bf077c59946098f6e2cca14cc91105310cb6304832c8f0f09543c347d1903a2cea281c8fd0a051f1e3e88b328f631f1c59942d585aa2d023a4c79b167d1c1e05c8706840318d4100473390962cea318c9070c61150e4f885428cc3172c3a445f78f622cca177c661166d058e39989f10d820bba046c4ef02c500be01b802f0119114e36085f708a5214e2f788508f83297c35e87968ba72ccc1a0855f0ba61ec216ec2dd0f81062e0c58b388fb31f943ec82be8f7b29947b043e39bb20f8a124c2490abe1ef40a9416d82da2cca428c6c10e421dda427c0c7029d21362948edf0a5e3bd4418c7110ff33d3c79f833f0ff1176e29a85da861f0c3c11742c18d923d0c7ab8f531ece3d8c1cf82c08f7b20f441884b4833306643e547af8f7a1eba425c61f0ffa2072421c4071bb110765d68716828b33f40a28cfa85830b9411a80fb083a088416081fc907f103c40c472381561c8a409c1b30d2a204a0a4ccfb028e052241cc5d50eb61d5c08f482d8ac6167c0a9482b94ba20ec52a482984ea0492412c0bd016a02ec33641eb80ca07aa409c73706c5150e390854281a7034c25847cf9ab22cd459b8d6d0c0a204a319c6330f9d20462028810846f3a0c1f7823690430cbc0c2839c903f37cc101481d8e3e1f74256467789d2053411f8676903736243e5481986962042318c5cf0c61205e75087ce838309d40e044cf8bce133a40ac9b30d4a268a409c1ef061d1c8e31286ce8c631c8c31841ad8e4606b2408c09d0725203e0a08126870f270c1c3480d8d7e297c35b87830935202e1878db083d321240f442f3861e0bca404c32f068709a41a14807883a0b02402c55f14a108de745823686870e741cc82b1068507ce6f781f290033b7c29685010a5e1c4429a86c91eae3d9c1cf864a829305245a547fb81a2027409247f98a6a1b242edc5db0cf90e1e12983868fa715e444b45538692154a2f9cec91db60b5c77845438d821c12196c4c1097e1cdc3e9425d865a09721a6c34d029913f60a785f30a8513d627a84fc87732ce456e83b88feb04f41d680b684870d1412147f3865626a23f3cbdd0fcd1fc64eb89a881a7034c12647ef8bae062e56e818a8fdb26d425845039052140a3f4c0ed02a51f9e05a80bb0fc117360ad8548854f173415347e18abe2954178883b0d7e054a2e1c6bf05e10e1e2e18579070d064e0c984fc8fa713bc0db47d18c5215cc25847bd8b3e0c1a3d7c8d1178623523d3c57902a51d2639182a688331e143c185eb11ca054a1a6c23f06990fce1f982c082fb10640be43d98f7a0f6226dc7bd09b508de3a487bd046d19f63de867c89fb1d2427e45278e92149a167c749059d064e3d387af0325088e3d387af044507fe3d381fe831b1e9c0c6430f8f5e0c3a288c7af0a21002e3d7800b1b4636e207dc7bd01f50b063de82c08f9f1d2475b47cd8f5e36823e5c7af1b3d1f263a48eb88f8f270c2c084b086d31b04525425d86d2097414347c5968213145c684568f87187c1ac86568bab1e0c2ea4113822612b23e0c03f0ed9192e3de85050c950f8e1f181f28e332d0456887188f7f0cdc4828378805b009401682f48e4f2d0448287268dff1bfc74147bd9f5e2be47d843f19b920fc23dbcb3911b2237c12987b58ba2077e14487b083bb07740ef81848f6309345df82468203041c080428988ee0a2426047af9b2a18d46cb44f3967e11d423044e394ba287a1efc4f307bd0136271804d16691eb652e80468f570e6c5ba839c8f532a1423144bb829e1b8425d420b8f4e082c59947a79976044c65e42d589da0b523d1c67b1d1d0d761ae839c8cb31ca4395814e8417082c0c6865919cd1e862b989b911351e760ab814e8f3711d4231479794a22fdc52941a38c52068a3cac3a7012e13323c9c1f31bb237ba193ce97064e3a623c8c3330e990e561c98ba507291d3613482b30732025c0a8451988161462020c37300820dea0f9c74d03e50f7e3a683de84071d34101451b8e9a146a0d4c74d0351064e3a681928f1f0544134829f06f11e2e31089b913591e1e1cc83970826212446a478180aa014c0db476d81aa0174018421d89a2134c39d4219843a08640ce44f789d213dc24043d587b60cbc1ea47698afa2cd2164c9d705911d9e1978337134509ae5a0890504d511ee5a08b0d122211ea2ffcddd07e2101c2ff47639496302c526432193660ce2088ce971d320444190476193661d4a0dfcb0d0c7a06fa14ccb0d05321a723afcb0d00551d4e4e989a8869f3a5c1a78e988ea3028420283928e9f2b9c3c387768e9b37f439b8dfa822f045c6b68d748e933abc75683368e872ce456884768e831ae4419873f942a302c50b40d981b2054a39eca1917de287239dc1d903aa2d2a0cac40503291b3e0c386ce8a3303fc0a941e5904e16e20efc1df03ca09a20c0cad50301145628c85151b9e37446e38b911b751b465688a168cf326cc48289ac8bfb2ce456880ea81d312bc07484b08b57106c37d45878b62157c1ad8bdb15ba286c0dc883502a6161c1bd456b89121b421fdc1bb080a)))) (q (q (ReplayFast.packedGroup 6 0x1fa200dc6fb176a144c2858507095212dc0008b37052e2ccc59d872d0fba0b1c0f888a90c560d3455c891915620b142098017003615240a6809d10320e6442483a507420ea41db82c902a2059409a848b05320a6a1bec26906ea12cc2ad838909810cb64dd85a706e60bc42ad875706590d3637d851316662cec31589b913450a5e59d872d0df606da033c01b0299017e0f883b680031bec289850b0a0e12a425b8b3916761cb4000806708ba2cdc02f841313a60e4c1ce80a3014207743628aef0d861dcc0f883b715a227b442a82f1131a0a0202fc2c51665000637d8bb50a26128425b88e71672017c285850700010a0652c856c845321d44d24135839a1b0c5258a4f026a15b2000c22905022aac14b8b3b0e5a2ccc31588a90fba0d3459d872d166618ac3ee84ad03e22cdc15c884906fa0e141d283a1075207742b58b33166e2cec3ee872d115200040b2829905360b122b5c2c904d10d361ba837b0ab626ec25880c304f203cc23b42c9966e0b241d78059101e15aa14dcb33137218ac35185d104a606bc0a980db17de1e3214cc16516762ccc315891b15622ae43268a9108fe18bc4158a5516961b0c07a80070d32053c47580650186169c46880e901ae054a140cb3b15a22152114c015001e004c1a641b795a21a7202fcb39096e128425485130df606dc59c8ad100be2cec00084b70952144c1b08299099106de568805f16760a041d381b7123621520dbc29d053620d459d8001117a2b4459d872d13da1c1c43b8b370a9215b439e8047045213bc3588a85029e06dc39b8b330c121e8234ec9110d391a1659d872d0fba1a122b6ca5b15a22cec39688eb0fae15b44d2816106551f5e59d87d70fee12b2475c7ff04c122f63158b328fb3152436246a3939a27545588ab9166618ac3518a911496295436087d90f8e09e2351caab15622ae459986c50d860bc43ec8465049a2a143514683966e122c45e428189921a0c14048e995221932473c513120a000459d86fb16722b4c40a89fd0ebd0406075810102a5239637d8b0d0f8922de59b848b00c610b20d3c8b711de069a01cc04300720e62359c6b306e918362848b371ada35d4306435d9b5e37242ff4017803a005c04b82690731012659985d7136a093201ec049007a0dd21aac35506b9238e04b84cd0086049a470cf6704130e7c10448298afa2a0c384480196720404400441f967e1214212841e88df11bc23142379d061ce411b478d91be1c52325c0e50ac1026e04d88288a0b05342a0876c87e71e3429e41fd9cde07f2104c5050c960fcc58982088bd317a422748cd8666241427484c48c1f21042b241e19afe360459b860f03c1199e051866702492316197854688f72d04576847a917b075c02d8312907f13a415d883f05c122de2f588f1034d221e5418886909723ec425486983e222da3a0c90510d117ce21885f28b9f2ce456e87408773173c1dc442d84ea10b245ccadd0e8109ae5a0872d161a09aa3a0ca830e8113f65a0872d15a622b20f0c1e102a109b613a826c8483090427e48b78d860672306c60d116b191c40d47758eea2f9c3bb46b58d6a297c50d48b189ca2d2a35ec7db0cb212aa0fdc47503f51836106860d0f6d17ee35e85fa8be7122c17642c19da617cc280863704620b023dec7bd1ebd210e6d28daf10862ce2456c469181e117a454c7dd0c5612aa101cdd90405229e0c6820b19ce1ccc66948a394aa2f7452848a18b162342229caf708a508de7478236912b02cc35b84188ceb2ccc2bc8675095d08de769823690c32ccc313886091271fdc3bd488f93e21b0452944f59666270c27a43638e3e0d8a446c579095d1c9e5a08b0d0e4d219679f8ed31dbe14b4432488b9d4a149a111cb390446101c1ef42379cde0fbc73b8ea50a4e08da444ca8508ea221e419889490ff20cc44f44f58f8e061a0fece8307de13d2088c11102b60d3a07dc0fb03f921f612b875e90031adc50a4149829233f23d3c7dd03411d4642488470ea10d8e4eb87fd0ac608b2186c639061908b612985770b1a096a0c5cb3316721c5c56e8b3f166e12144d988331522062c4f987070fce2cec315843302da03bc3d3418b96662ce42eb8add045a2cfc59b84850aba26cc5488801166a21cc0c58b3b0fba1c7c0b6867101fe0d8c2bc8153070e28143f3487794f2296450f487385b613ca116cb33167e2cdc2428b35136620cc5488b3915ba175c38b8b3b0c560c8421b87dd086605b43d889cd13aa2c1407783410af208b456e8a8508ea17e41c3487195ca0602437c7391d1d1df65e6877c90db159c2b2814e825b10d409648638436218a435c55f0ace294a434cacf10a920c619984be8e4333f41948cfa8c872a1423a81c88c5314bc4184625859e1f2c42644bf89da06f20c5c5d715ba26cc41986290c4a053c3588721031612fc321838111351fc60a785670d62285a310c6210fe10a660df8298908708bc42144198e3e17543aa422d966a1c7c28c836303421f9c34a84190bd628140be4209841208b2433c69508ed1f9e3f3882490cb14bc280883090c708c43fc46f58dea07ca430cb33138615cc0b6485f9766115a3f7cb390e521f743f7485d831a07ba42dcea50f9521661a284e90985215e737872290ab27b43af484b93a60c82400cb3f0a261bec4008b32903b2bdc42387629003) (q (ReplayFast.packedGroup 6 0x2ce4568872d079e0f241718025161a0f4459a832513da013c2188aef0901013e59b815d04b2263c027425993da2b443af404f95a22cdc0ba84ef009e27b439e8a5d07f627b4568872d109228a4299825887f70fec54881cd032e119a1fdc4ef15a21cb446a88df02021f74599432584ea2cda0f1c8410d8d009617582e307920f0c1e783d30a82027c03f855b0c9a2cdc04f807f0ab60a1459a8b330c5626e4095809b004a019401d827502ae2c3426b8b390fba1f1c33f89d313aa263c1928191029e21044688a9100ce0fec4fd81e28cff2ccc4dc87c7135a064413c464d82ae2c344eb84d716662ce44dc878b0fba24643e38191029d0c9659988df11ba236446d80a116721cb4192855b0ba2175c129816504d20e6425f837715f20d6c234432596722ccc2fb81df0d260c921b2c60f121e0d941cc4641850e0cac12d4195814206522f4cedf102e14022e2c5c50bd118f609f81508c771aac39e460993da2b442d8438395f20e0a280cf3f0a0115b659c8659065a11da255cb3b0fb61c7c25545019da6140430588628ad722b45a044d59676165435e40f581ea213a25cc3dd07ae1cea25bc88104a621ec07444a98e5a2b44240429d853a0dca205c40b167112861ad836e80b7016c131443d966a1ab4328441b977e2262205c5d10815009e0e680270339081620d8be3040909363ee84af049a15e42e8855e88732cec586872d0ce61af221bcb390e5a2ce435c87db0bf90ee64f9827c852f2c3414b438997d21d941b7438596262cea1becf671eae1b24388836185ae3bd211fc3b91671003e00a800f047e13b41c9434d950a1182196c35b15a21f12164c413080a2692159c8270da90a6e59989b90b750a665a0872515de0962130c55b06ed06fe20989d30731000659d800116722b4442a41398ab6143c23b41358e5a1b2a083c2f1149604e45468b4c80032cec0008b351232246c2ca8aab15762ae437d8b390ce61f6c13c86410d5a12543ab836e8003000459c4041966e121415983af0079000659d80010c562cca01ecb370a9205440b986c4800300040df8b3b0e5a12dc25485130df62cdc242803d16761f74599403d895a07c41d983af007a26e4599403d8e9a104c4d2401b90060982000cb37037e006c41a8b3b0e5a000425b84a90a26141c28586fb020e01040aa863d02be00f459987dd058e190c09a81dd0d0a1a6423f8185058a100c0a08057023d04d659d839908260b1208fc78104d101060208b328237095c0a7827909a901060838b37037e006c41a8b3b0e5a12dc25485130df622a43ee811b04ae047c37d851316760a5c00d8b370e5a1f7416381f10236095c454862b020e20d425b84a10a0e142c568813503ba1a1434c826708fe1b0c0c280070082095c59d862b1562294c52c856c808313544d18041029e26f44d88ae901e60afc50c41358d660a6409a82788533156c12b84d50322053a08fc2c508261aec00b827901ea03cc08f85490a960a6208fc5130df62cec35d8ab105e22aac4dc878d058e07c4133811f02010a6603584c8852f241421b41358ab6064208dc62b123626e44d141079676144c37d8107123618ec59989b91345041e5998513020e046c59d863d000206fc59b805d007a0164032801b106a1cb425b84a9176a1bec45487dd01860b144dc84130726005c036884902a2059407482530f42234417c88e8823700040df8b3700ba00f400d8b3b0e5a12dc25484b90a261bec599862b115204d4548829704f2056407a814d0c5e2124259839506c2046c36642979372268a09acb3b0c56095c14b813505890a5e31589b9134504d659b8ab116ca104c1c9801700da21242a48134837f2cec28986fb037e0a5c31d89110e5a2bc4020429793a624444d0406783a6019a083c01b106a2cec0008513176a1bec599862b166e041c55c891113720a5c17389a508262cec39687dd058e07c459b848b096e12a4283850b00c600f414c8684852f122c2328a850c860a5a14cc1c508790a5e36886b104f10a0624582d30c99041e59d862b1372268a033c17103990106568853f159100f604b809d00cd006e59d85130df6006c4828ad31366268c31e863b10f9006e25b84a10952144c37d801b08b2117401e8b3300822cec39687dd0c5612b40f886eb166e26ec4d189a515722ac420983af002e05442a483b3039a1b0c14082f080830dcc020837b0ab62cec39687dd0c5612b40f88b370a92073436183b711d62bbc37e8ad113da19c419680d30ca900f6599800516761cb431588a90fba1bac1d182b3020d006e59d872d096e128428986fb0036001401e84b709522cec28982b31666274c162403d966618ac45487dd0746041a00dcb3716761cb425b84a10952141c285829716661f7416381f10036017414c8485076e19fc17a819d075e13242a4874d087200f41ff82770e750a6637d851316662cec31582990c562ac44dc89a285330a6455c89b913450a6637d8513166e0a5c599801b00ba2cec39687dd058e22a43158299166e017459d872d0fba18ac0e986990d860bc452c856c85330a645488a8d10d215b4178429982aa144c1638b3b0c5612dc25084a90df626e418e86bb063e053c55580f501e60df4178811f00060402083c37506f6156c4dd84b101a609344d180c315722ac4555827901ea03cc1788755020e) (ReplayFast.packedGroup 6 0x7400c84850079188e59f8513027105b6599862b02d909ae5a0826b181e1c9a1abc62306ad199e358858286db2ce43f5836c88fb2cfc169830488df1b24333442d88fa11ba1cdc55f0ace10b2147c28f0c4107461cd84c901462be43b94197832e0742431c35d103d1f8e599862b0fc5217e59c8ad90c2d09ce1af8bb504e5216659f877d176a013a42ac9b90639171e361819c8a43171c1a1c4ed06660d0a022c045166904d64f681348a3f147c29086ff1d1d1e4627487908a7b36941ae42b587022ce2007c40f01420ad400741ef841607ba188cb3f08ea0f4205ec7dd0bae2b7405e414b91ba236c0a583110a79208e3c1838110451f4631587d0909f2cfc23a846490872cfc17686fb0a2620de31589d30aa920ae12988238fa61842350cb3702f21a82407c4530dc120260c3818a900720bc52e86cc8f1b1e3446f85790cfd1fb637087248f9f0d0412641f3833207cc3e7820b19a101c6035807107391fa676986248643061c19047e5903e37920f9c84303e637923a8c7ff0bd5120656889ed090114de1a2875085833b4c75f8ec71dc20d8410d860b04621b2429b82c08fc71fb459942439682144c2a7824289b320dc41184ba887f371c6ee416b82d6136221dc43b087e06723dfc0a516721f7432c85cb0d6e11da3d3c6b70cd91896737867b0c491e6e2eb86568f172c141f9478196721cb43d3477d8efa2cfa2f4cebf1da639bc1f78e771d4a3a2c3e585e88a033b7c280477f86b21aaa312cf3f1d060fbc74785230c491df624582d303c511164f986c3088a293a3b2c54b04a91d7e2af88a28eab2d04274812489032be427684808b8f05c40e985c6854f241c15347538fc62ce432c86b90e6f172c23b445784862d020d9c35b08ad011602281d703651aae3ee86aa8e4b26e43a94487890e2cd238cc9b116991c3e06788d48e131f7426b470182a617542f7877e8dfb2cd42be848c8dd72ce4396836e8db7076c3878b348a9b053c2a646d5905e054a248c49103e91b460328a9103391b3650f8bdb14351b2e4d28c0513451af635c870888f70d4c4f9847a8d672a142d846259d4a1892200c401101101a6034802102991ab613486b28d5717442fb46a39522119a34ec5d102a51a6659a85950ca32a0c35c86508d27172c258405b966e075c02d443d966a1b6421e45b78b9616da243c57d090d08fe59c87db047d1a164e988ca89ef13dc3a6467f97de225a1fac6b907e910e648c891b1676165421c467d906a157c4f68a18845f369459c822f0cf3229c3e746679eae14dc470465f97be1232326c3c5137626aa322cb3700ba0962316c97302a5185616f861481cf1dec07387728c1f15d444345f3968227b438c45e5967e0b8417645c7966e07345b481ce8b4b2cfc289843105b611822c8ca851522119a2acc35108cd0cd65428334855b281c156454d8dc2085220fca85083d14fe0a980050a9114ce2ad81a089f32fbc44d44dd88fe12245a544d79672174433844ab9ee20f443fc44838676144c1964469967e0b8c182445f8816054a1becec71dc214b4297853506fa19f222ac6db0b21113e5a0885f06bd10de4e1857d150621fa216caf909d21b04178441b89da028413a806d024e00e40a840b7827e02da1fdc62b161627542aa43f5966a165424342e7967e0b9c32f43f393862b5c53f87e509050f4659f8485084a119a1e7c9d70cf10e2616d81e283a309d403181d086cb106c44e433789ba22c2192c5c70bca113a191c1f703f20b82168c4ad166e07c4031819c859715f43f186568567094c12d41ed83da35fc08b81ab1ab2355c5c58d8085070cdc48e42819666272c1fa40bd817a2252136cb410676144c261425f92220cdc00b414b82960fca12cc26d166d085e4f7860e842b27bc159420f8be62cfa102c42d166d07ee4548b3a83c71e6c59f419585a607ea0aec859168104e64398b3e824b2d0416584c2813f081459d406785a22d02027c281167d009e3be877a804b07c433340238e022cea00dcb3f16760bac17483c907a20f3c1e98023004a084c00d40239682154427685a113e60d4c1af809f00fe0d945a084ed06be2ce404f807f0ab6055c59989b90fba1f1c0a786590d6208f200dc025167218d45868b3707a6006c0278639004615643224023804a2cdc00d8b0d07a6013c31c863516722b442d0802708aa22b448d8139166a075c0e780230d1e0c6a027c2750329006e0128217004a0f3c1e485a11672006c31a826915a20854586839912222bc4234401b85c6009459b804f166a2ce42d08635161a0f241e783d303a62b4409286390a9a083c4eb8ad1166e2c34033842315220194467801b13da22b412f898302c20a1a092cb37014209d4362812500ca27b44568481131e13e43a885a4809f009459c87db0b4218d4586804f0a82055c3398ad115061ae429f845f0c5a266c1914139961a24644cd85950955013e59c86b9004a18d45868b390ce6056413c87db0b422b441c48468804b2c340128b390e5a06da012c02502b20b6c59c872d15a2057421b87db0d722a0c1b78283166e00940ac82e303c61a9459c872d161a05743ed855915a21ae41e783c902722a0c0ba83c307a227b4027845b0862009c0338719142e09a412c4283864a260c13c857505050c964f687db15a21ae458683890269096641a87be82bb))) (q (ReplayFast.packedGroup 6 0x18d44f789f10d4a2cfc51f8a37004227b45a0833309d2055c0f88b3f147e28dc60582b9070200b417088d111aa104c4e98017073a01040238b35038e1752016cb3f06620ae44f68b41066613a44f789f10d4a28fc60589f30aa620d4016838115061ae4127873f0baa1d1c02383e9099100b659a82ed00be144c37d8653099100860a6805d038a067417a844d04c22cdc02e82e1004204bc1c0802d11aa09a44e984c884c30bfc283850b093e077426489d312260fa42c48260838f2a0c35c857b019a071a0bcc9ed16822cdc13a8179167e19140fb81f90c9a28fc51b819d00fe019446586850826028433b465f81422cdc13a815f166a096403f83b700ca06fc465465393a6244c4d0464d967e121459b45219dea205c388832f0d9218dc26d451185a6274c103423f8afa26e444b40ad814a02b459c8659047e02ac404418d831a1edc6b6885c89e314442784503841a045c28a843f0a050e6e2908b3682df02ac1cd40f18f3203b4078879f169a0cac0b7463f8f0a208a31dcea70f9518e675387cc8a4f3a9c29346339d4a1f3228fc7390a3d189e39c8e908c1b19ec28f41ed83da36ca2ffc1ed1b69002e0f6800a822f045c6da420d822e002a105c20b041914261058508831b0634106424d849a2cca0e8c7ab03a1136626c814e8bbf1abc39e453789da14da2e4c0a50ea51626589864c8b07091459f449389262cea0fac41103e9158e4f8863a885b10b459f45598d522cda00ec01d166d14f605687be8a771f4459d44a989522d021c4c6ab1665058656c816086970e2459f4273968213b40fc834b04e5006600c8b3686af0d5c599450f84e62d02186c9b3030e0c3210ac90f0429138e29e881e8927189c0af43f5966a1f6c1fa449193da0a620d4cde51ada07b46dd8491114e06a43068492896b35b40f68199096a37940d4881f0cf2138a286cda50b9113c628a84f08a07207c0d444f190c606a2249c493103d13960c6850889c736d46d883f089c326d40c38620887f36ec203843e896b002c6da8514892736d46e385fe892336ec00585170a2a101c6d38db2838f071c59a4039812e00e409344799d063a2c319444f937218ac365409b8812026a221c19f062511061438b4d151a235220ac27b082a124204dc063013507d613d84e50a1a07d21fcc3f9072110a612984f910550f3e13484b28763122420881f486a312240fa41c180c607021a3c2870656235219ec639161a0f3a197ced30c150af623c8bd5088d0aa61f78e831cde19ec7478ea50a4e3b4c11b8e771d16205c3e48b131675092659c86950d3d090e56889ed0c12054c5f78706847727bc28142078e1e232a100c8cb11aa01941c0819d03e2009a0dcc9f304f9024e38f87fd0ac502465a083450a261312008cb370e761b12006c015001a00445a08353048501fe59b8063091e1a82033ca830bc1010e17182db04a6024c59b848510e61c9c12d806505d62e8402181b905c60b6c12988730e4e010c39e825b17420cf403f858b017e054c2bb8091105e20ec25a892b0752019a03fc2e304a6096c3938873008601fa0dcc5410e3a05640bb82ef039607c40dd820100ca0bbc0f88b37090a05dc0e58159174229142c881b91436054c41380c9019a053c59d82050e6a1dcc05185f5080a0cbc266854b166a143c24642018aee235406480cd109221044238a491676053c10284050e6a0cbc0e8854b166a2a0c0e3c65f092506ee129825b0b1602fc2bb85910bc1024e5218a4711a9024627c82ae80ff055c16d873d166e094c5d083470122000c0648b3b00fe019c1348019166a2a0c127816310f5024639e8b371742054c0dc8a8507a22d045688b3880ff160c59c406786b6019c0198b3900ef2b44227406786ee0dd431f88351135011e41784b50751010e1718b37090a094c439872704b6019417482eb174213bc43a8043109222fc4208847148e29242bb822d0b1610140338541086a06ec0ab8811013a1fec09584cd0d5e110427884e104ca01dc1a88b34808721d427782e3166e121412988730e4e096c03288d5148a290c03f858b0086011c0ab8b3710fa053c3588b38808f15040ac8589040a0bbc43e863503e2177c0a740438b1a162c0018a43148a2cdc242806517421014048815701a20d1c04e87fb02561334132827b167601dc021809302c6011a049cb35007a01b41d884410ab1024620284ef166e1214032854102ee162410282ef039618d40f8877301460cbc266854b0ca62cd203fc2e304a61c9c0a9882f096a054c002882f10ea0b8c12988730f5a2cd459b825b00ca12142718a851742119c15e854905d61c74220844308520ea411d809304920bac59b848505b60b8c439882f09c62a145d087ad166a119c38e800504b6019415e8549010610a411d83d116820ba429d807f02ae02fc0a786b1167101fe44d863f06f2071c154820704b210d4048820100fd0d461a8846680cf0b8c202825304b615dc2c58b37090a21cc03281590b120814177814f0c6a07c43b98b3b0146038c033834509d20e4a357c6af008d21f610a810f0a76287c20f8b40808f011c43dc827029d024e049839690eb2f6c59c4873947e28dc46a4727945e289c46a414b8296224c143463b94be18ea26dcf3f1e860f6458984da88d70b6c289846a803f2ccc2e88284803b018c1524019803e) (q (ReplayFast.packedGroup 6 0x31451b8a3b147e005c03c815d002200a42b38a41181627cc4e9868511aa031c2e086fb1676268404f80230e3e251c3ff87590fbe06040a540c58cee13a415c841308220e5c46580c70b82141c37d809f03e2077401040ad93da0d245a04029946e28fc4f68b410ace05744f88011002e2cfc4f78b3b0d4a2cdc3b7848504ea0bfc37d817d013e00641d780c700b2232a008c15d00f2005c59f8a3f147627c451b89ef181627cc014845d0df6116459d86a516721c7c3eb801113a617d436588cb11aa10ac2b389b70702251c0638181013e1ffc143401193da2d040148b3f0666142c283845d002e028c2748011082606fc1c9844d038d00464f68b4109d200a437d815d13de27c459f8b3b0d4a0ccc59c871f08b211740088017147e28dc4f988cb0856199407182830ace248432f83bf094e27b45a084e9002e2cfc5208a3b13de056c2f380e70ace07c4020817c805302b422589ed168213ac0148a3f02ba28dc4e98b3f166e12145208b3916761c7c10040ad802e00a42fa856702aa05744e98b3f166e12144f68b41147e290451b89f3024a18d459c80ad047205dc0fb8200815b27cc0ae8b37167e01e401489d3002e17bc2fa8567147e28dc465806513da2ce459d81250c6a031446a8b41147613141ad83d1150a2e740dd82590b3e185c2fc87a5045100a659b801102ba3a0c03c8efd002e028c59f89ed1f3a2d0451f89f1146e27bc60589f309d20ccc3aa84c50c6a0d6c59d80ad01ba179c2b4807f166a006429881cd0f0e011c0148058839b094c2bb88d5000625641e740ad9ada36940f68b390c6a3cfc16b8ed31d7e3dc459f8b3b1bca1a940fa81f303320f441ae87e509e22e7428f886f1cde0b3c1f78e770a52216c745852f1dbe1482027c6c5009e0ed42a4401193da2d0400889ed09d22d02008c333167e005c05189ed168227cc008841313a606fc1c983670892113426285070a16071a008cb3f00222e740ae801713da2d0451f8a3713e602b44658b3f1682031459b802d07a102b62b380df005a2cec056827c838f2cdc0ee86c48023057403c801701462cfc4f68b41147e27c451b89ef13e626cc0d384e90666071c3078b35039a093c20981bf07260e941d083670892113446685070a160042127cb3f1196031405f8b37005a22241e841cd966a2d0419984e9039a134c268836703160e64264841107fe113400841cd96820ccc27484c516761bec40a41c7814627b44f889f30ace061c06f89a313521bec0df83670989069e47d89d30ec2232c06f80c50acd05ce2fa856682bb05744f6817313e61d520aecb3913da2d040b9847d049e071c00b89ed1682028c0ae85f513e201e40e686350ace05cc5208a3b13de2cec35281a71665093e00b89ed1682028c0ae85f50ace27bc0be8b3a834f2cec4dc844f0ae62c2c582824f0f662cdc3bd83d1034e2a1444b424f96761f7459f8447166e1d641e8836f1412190a0facb3b0d721f6c2ca84470eb20dba0e6c01713da2d04051815d0bea159c0b98a07140211f40e48b32838f27b45a08173167e27cc18283230ea905ce4f68b41002e028c0ae80790df62cec2278b3282bb13a420782bb0729030617f8b4080f32cec59f80c105d20bac4f68b410a26005c05189ef13e605cc2748091068a2ce459b8485080a07d402f84cd00f2071c4f68b4102e60d1400b80a301822cfc17589f305d2144c0ae8635080a133459b84e900be121406e807f0d8a2cd42a541c78ace05f41e88473009d05e65e587ae82e727b45a08b3f018205e431a8017166e05cc2f782e3147e28dc2fa856705b6290451d841f16662ce43ee8573038e186c2cf885f15aa281c3ff81cc82fb2cd4541817c839b052c1b241c784a6071a0bccb3702e62cfc06082e3147e28dc4f68b41090a144c52089f302f2130c2258b390e3e274c10041c7914217820bcc9ed16820cea0b9cb3f018227b45a089f309d6168413640c1967e27b45a0851313e6170459b407f898a2ce41ad86b90631005e59d8b37148228ec00b81f104ea192459c405f82ee113440c814c809f2cdc362801107560eb42a4402d8a261bec0604017946e27c451d8a3f167e005c4f786a50c9a27b45a08a4113e600b400c83af00b213a41998755076e143c283850b09a2017c59f8b4109d22ce438f87550df609b44d086e1009e031c0fd8b3280bf1e4426483ff089a0042027c68511ae01fc15a8774805b2cd400b89ef13e21a944f689f3005a005c5f38b3513de2cfc4f68b4113e613a419987550a1e1bec59c835b0ce6159c2e48b32805b1d5437d8b390e3e166200bc9ef13e21a943268b3f13da2d0451f8a41147628dc60589f30c6a2cdc0bc87730eee005c2b38b39031200b419984e902aa07c459b8635167e0cc413e85130df6127c3398b3500320ebc02f804f02e600d401981bf01821ab20b9c14d05de019434288cb08261e42016c17307a22a140e383810f0a07c400c83af00b2235c016858b0c21071e59a817d8aea0fd20b9c1f10a261bec3398b3500320ebc02c89a5005b26bc01640598826274c3c8402d83e20e044db88d50ea2007453c817c802f005c59c4021966e0734131817300b209a200bca3b0c6a29040bc877303e21ddc4f789f10d4a193459f81ad002e0bbc03283e5147e28dc1c088d0802f27b45a0833309d2055c0f887fd166e) (ReplayFast.packedGroup 6 0x42431587dd06e60ddc14e883500a217442e587450e8e159c41287071432054c06586a7095d014606381f100ca098c23f84890c561f740288507030a0aec3c4828b028e091a028c0c703e201941318a9105ea073c36184750c561f7402884750dda1a5415c82f70b362092028c74305de27cc2cd8567098e0b7c0ab805085df07c403282631522073c36182f50c561f74412824701961752174c7dd02750b86084862b0fba1ffc3ad883914a6032c2d384ae816b031c11e86ed0d620ae42fb80b50cb607ac1de86e30dbd0146028814c8577042402b84b1048e26c4065865b01da1a5c0f584fb0d350ae65ed85f701960a22022c045023d09c63ad85d510761d8a127c9f10e0908be0e782f504c61b0c54881a7108e04de4a88762800f1f7409b854b0c560ae418c835b000e06841b785cb0d6207ec06386e10b46053a0bcc62b090a109402c842a826f001c0f8806505ea098c54881cf0d862072003c13716821f7400389b903f6031c56885f304f203cc2b1837f085104de09b8b3e8277156c1384137800e1f7409d854b026d04ee00381fb03e201941318a9105ea073c36189b9018e18ac3ee81a105de0b842e885cb0852159c35b8a5f05e20dbc5288af906b622ec04889a4826f26e40d0855b0ba20ddc1ad836f0d6e10a2003c007167d046e471841107fe1cea003c0650fba07c431581fb018e04ec09b8bb513e637947698dd105ae3afc6b68da5034207b42ad85d1000e075c0e981d50a961e3c35682b906b6126426984a509a220d41b687071f3a066425a835d1b5e207c11787930a3e0b3c294811b09ba1ff41ff803882370b5c75f8859069e3cfc23a8ed31d0621bc42d8edf1dea086c0ca400780ca07c40fd80c70c560cc43ee81a10b9617442ad813b026e10bc5da843113e6098c244847f08b63dc412781f100ca073c36182a504c62a444128e830fba06842e585d10ab635b46d281ed1e7e37940638ed31ba20b5c75f862b074e001c1938371106a046c7ce817906de2b5456c82bb0de2135417486cd045229643fb832a8577066425a835d1b5e148c40f822f059e1e4c294886f10b63b7c77a821b0ff21c444628efc849f0ae41bb8179094106561a5824e82f31adc1a4413b968217cc13c80f3057504de03281f103f6031c31583311bca3b4c6e882d71d7e35b43ee8da5034207b42ad85d10b96159c79f817900ca07c40fd80c70c560cc43ee81a10b96156c2e8854b039e0a9413186c31522122423f800706e220d408d8137019626e425741378ace209443581530abe2be409d86b70e0e294424d8a1b01222b5456c88bb021604dc38c89a482f30ae41bb8835053e0d6c1b7836d0e0e03cc0cc84b506ba36bc40f822f0f26147c167852906921524063814f09a2134c2b38179032a23244598497012e1e1a0bcc84102f23e740ea834f067e3d3c23a8ed305ae3afc0328e8310de216c76f8ef5043614d41b08a9109ba1d7c1148097027a100a1b0c33f1e9e11ac77e87110d923d5c7b38f7104110d26063856700ca073c15282630d862a4433680cb01e6053c25785a312fa08a208dc2bb01e6046a003c0c70342172c2b385d106b6134c1b7818501e61adc003814f0cda2104065820714a212bc0a185a6866307c43ee82f50a960ae414f854906321e541ad8413080a10441ff821d16820dbc07983ba863314cc1bb430587fe0872177c1a10ba2156c4dc89f303e2019421480b30d6e0dbc1ad837306ee20d42a5889b039e099c45286c304c10ba60a9855f0d6a1bcc24d42e195a21f743c086eb0ba21adc214424f849e12aa15dcad10dd50ae63ee820b031e0d6c260418b831609f215ac911034d005e4f6801684db14f42b34261884a2012127cefd0e2108e676f852b1dea14bc388846e84532104103420f9bca2cdc59a86050332202c117807884170dec1ba8b330ab6272c3ee84b0805f00bc1ba4201967e122c17641f5967e0b8c10741cd8fba1e6a0e3c709167106ee0a786e1108a15920d4c77f1665069e4dc864e82f3210436340fd96722b442fe836f01fa054a0afc0af015209e410b405587b62312029c05500a606d20aecb3f08ca2ed4231414b9d7e3b4c1f087230c76140203bc35b00ed038607384a70ee5037644580dd0a4d037e42d863b01bb1bfc74540c58ef221a43ba40c1966a2a0c24340ad84161edc6b681ee813f1e240d040799672101c3c9406d8d1e219a02fc35b15a20d7a027caf909d62952016c81b0c8e0632014c2cd07b1008e13a868c8043075c0e98400802f2b3c482802a802b2ce4008cb3b166e005c00a801100f227b401087dd1665008607180df01c2028c5a080210df60302010cb3f090a2684199865305fe104c283850b099a12b40ee81f10041005659b801113da027c6b68b3f090a005401484071b76159c0aa89f102ba01e40088e831dfa005c05189ed1f3a2d0451f8a3b146e27bc4f985070df6142c59d8de503521a9438f815f166a35640cc884f0c0a06ac08b8e6f087e0fbc1998179103e148c67387a310ba222c4058dc30f2639dc74588170c66008c0d3802d082613a4266806d00be013a04fc2ff1681008e79f8f711d7e3b1c770852d06c214bc38886c909b618dc1978843166500564f889ef166e00543528b3a802b0054009856702aa0574008801701462cfc4f68b41147e28dc4f98485015a))))) (q (q (q (ReplayFast.packedGroup 6 0x1940e782670d8600dc00387b316262c3459f8b41062207c403281cf0d86093c133804b06b611d431587dd084613b407e8175007e130c046803b13e617442c5866d0abe042201bc43f0ffa207440f8ce71da6089c27285231aea0b3c40d85291b5e1bd4437803682131adc39e404b800e2c4c59f8b0d16820c4423a89b90c561f7408481d703a6152c356837b0ab60be406985a9009504260038b13167e2c345a0831108ea37946b681f10fba01940e782670d8604240f88065039e2c4c586821305a904263fe881d1da604242ad813b0b0203242be827100a1042616b8ebf0efa3a0c1f78ce709ca18146ba881b0a06148c16785290bfe10fc40f8f3f167e11d45a083111f3a3dc41b8829d05f2118421885471dfa14bc3fc87111dea3b7c42d886f0dea36946d740fd967e07dc0fc84a3048a13ca05bc9f314a102d616c845b0aa1023611e81a109de1ae42a285f704d21e3c3c480b6807f2cfc18884750ab608f427786b905721514002882502a227cc041858309e500ee27683110efa00ec2e885cb0ace053c4208a510abe000c11482690f1e02640df403b967e11d411e84ef0d721a542a285ed167e11d401f804d05ee12c4230898106a6168c3ce403790b63b7c77a821b0ff21c4477e82db0c46169421788c4800f001c5a08aef00132d044f684a8800f001c06481f10fba0194004803706b61ff4205861b02a600142a48045167d00de3ee862b0012152c4dc8007019200dc1bb85490ab600142ea81a0801300ec5488007019202fc0f887dd00ca0bd40e786c300120d6c0408271034100260048b3e810317442e5855f0ace1e9c39e40518d2a12f2004c1f100ca073c36182f500762a4400380090afa26e406480bf0fba0a940b087fd0fee1ffc13881eb0b260b0c0288bdb15aa0a1c0408a791416023459b8b3503b61c6a046c32b09ae126c2bb408186ca20d41b9855b034101463ee80510ab60682028c7dd06e220d40d085d10b96159c383866c806f0e9c01b837680772cfc3ee81f100ca098c00380c900760d6c0288549000a186c22f4051807607c403282630ffa011626981d503b201b410e83370a160ec201ec1bf0aa900ee3ee862b03e20194131854b1372001c06483770ab600dc2a480050baa068201bc55b03e2019401b803b0bee196c09382c880132cfc004854b000e03240f887dd00ca01145a0803d053e15240288a91090a1224025821d0ffa01b2028c009007a0a7c2a4815b0a9601140e981d7000e032405f87dd00ca21a4028855f01020d6c18c87fd0eb607ac17883bd13e21b8c0fd86ef0dbd0206004803d053e15240ad80070192152c2af8835017e18ac040836b011a172c2b388910d9902363ee84c10f1202dc2fb40818012001c064854b017e1f741bb855b08ee1bdc35887fd03d60ef437186df03f501b604b813d07fe049a025c04b063101662d48bb508c901465a084750c56109423580590aa900f6004854b008a2d0400380c9017e1f74032837b06f2063c1ad84d309a208f426086b100a211d40e981d703e212143fe85d5000a00f408d86e102f101460288a91009501463ee835b098211d4064862b00ca21a43ad87850baa157c002854905e200dc01d89f3080611ac2aa404b8eae09c2022c0090a96001c06480bf0fba2b44022856b04f21ac4025829f0b9a19f2025c18f03210116003800915a203244f6804500962a440288835053e15240ad855f1122287a028c54b031e20e43c0404b800e00242a589ed15a203240258835053e15240ad855f1122287a025c00106f6129413e404580020c42004cb3f000e03242c080bf03e2019423a81cf0d8600245a085f315a227b413c81590d621254029806d0492156c33e8379008a0dc2004c0090ab607c4032826315220bd40e786c3000e03243ee8271034100260f8806504c62a4417a81cf0d8611d400380c90b0202fc0fd86ef00a606d4025808d02ce05fc0bd80090ba2172c3b8886a801307c403281cf05ea11d40038581054a01440fd86ef036a012c029808d02ce05fc0bd84ed02d2069431587dd016a0ddc14e82730a1e0e8c0f4814d042200241c9861508260f342aa405183e201941318a9105ea073c3618475000e03242c080bf0fba057c56889ed104a020437780530d2a092402880fd0dba129445d8ab10c461ba2040c7dd049e053c2e588670d721d2a003c00716822b444f68298808b0e9413480450a8a0204046816b084d01461b986ad000603ac33e4007967e001a004c1f100ca073c17a82630d862a4440e4007800e09fc00381090c561f7402882bb06b607ec06380090ab6091a004c1fb018e014415d835b0a96074c0eb8007021218ac3ee878f06f21e2441a80b705c2172c3a2800884ff09fc1ad82e885df07ac29286e485d31f744dc862b051217443c18428851303fc32b80ed085109fe3ee813b13720dcc41a83811135091e25882471362032c32d80ed051207ac00285930a9209fc01d86968013159c0048a1885c302dc3ee82468013025c3fa84af043a00242d340b7812e02da15dc54b000e042431587dd06ee0dec2ad829f0962091c2a489b10196196c076813f0d2e1a6c0fd828b89f6031c0f5405185d207ec06381f100ca098c54882f5039e1b0c003862b0fba014405a85cb0ace0b82028c1fb018e07c4032826315220bd40e786c3000e) (ReplayFast.packedGroup 6 0x156c05f85810afa17dc0f581b10266165c2778417097a0a0c3ad875702322104083402f9682074c0eb87911da63bf42a581d503b20b5c75f8281066e0fdc1cc8039073a023c2a482b100d60144285821d005d01467ce86250fc900ee59f8007139600c42a5862b161a1f7403281f1134a19ac0b3803b08261aec028807500da049c2a480a3000a1754577818910a2054c040827880a30144586800115de0022028c007139600c42a5862b161a215403281f1134a104c36586bb00ae074c0eb806f010a01f40438091106a0144242874d0876119a048cad100e101be0f8800708262c34018828107ee2bbc047806f001102062b980e880a3012c46188bb0f420142038c7dd06ea082c2ad85810afa06c4277847680df152c0ea81d9066e097c1cc83510a920874038802e807718ac58684810075015e0188007139618ac3ee82fb06020f9c1f6806f161a015c59f406f967e07540ec8b41066e01bc58982ff1682152c0e981d703e202041d8821c81031ab410584c50ab603244f981a10ce2157c3ad875705e101be0ea81d916820cdc2a581d303ae07c403286cb134a104c335839d0072152403780910a161cec10e80810d5902460ea81d916820cdc2a581d303ae0d4439d821d0d5a020613b855b013d015e00389cb063a18ac4d189a507da2e5c1f380310a9607540e981d7118622ec02b848509ba2bbc02880bf0416134400440578c56272c4d288bb11860b24365806510d22b444f684f715de292a028caef04f2095c1b4403b8d96269420981bc80632cfc00389cb05ae3afc302862b1ada002c0f88065054a073c13182f51d061b0c548848908fe0fbc0288e6f006201ec58983c5051a012c3658efd1ee2339c76984e51aea206c2ff8515007618ac589813c80772d047ce8de503f6088429182cf0a52015c276803a80af10fc40f87a310b63b7c77a8711046600a431b832f102e3a2c73b86f51016217408f8d588063014403281f1054a0bd4131847f09122a440e786c3000e272c31587dd028e0f041e183c702ce02045858b05161a264401887fd0fee04bc012874f050e09c440e88d50eea2be402b40818fba18ac4e58167078e0f0c1e0806503e20a9417a826308fe122454881cf0d8602443ee862b1396059c1e383c100ca07c417a82631522073c36189ed02761f7431589cb02ce0f1c1e081f100ca098c54881cf0d860bd4300865b0b1e17dc568808082772bbc41c813a812300c43fe87f70ffe04bc012874f045e058413882870eea2be402b88d5068e263c53c8a590b7a225c04888a2828f014403281f1054a098c54881cf0d860bd400389cb0c561f7477e83fb026e3b4c0a38b050f662c347b88de51f3a39bc16b8ebf1ada002c6d281ed0a2a0884312881f06ba06642be8a830d7a0a4c44b82a302160d1c12e815a828f18ac03281f105ea0a940e786c304c62a441fd89cb0fba15540258161117627343b1813d16821fdc57382bf068e228c53c89f306ca225c1c182ad017e0324040411f8de208fa048c0bf0acd015e1ee83c1109212cc1aa88210122051c0a0805708a21b4c08f40319682059c0f880650c02196c2c784af0bee02042c0835b090600c4139835282cf032c446415b95aa0db209ec55511762bbc3b1413b804a1dd2028c06503e20bd41318a91039e1b0c00389cb0c561f741ed830b061204ec58985551176046c3b181fb0eb6031c2b385cb050a014209dcd6d0c0a001c66885091aea206c2ff83db1dfa0fb41f3830905f601940f882a507de0bd4131847f09122a440e786c31d06272c16b8ebf0c56042408d8b0d1bca2d047ce8f3f026e3b4c09e8f3f1f3a2d042848d75103617fc16b8ebf044a13b46d2835d1b5e13c440f8523059e14a429784ab0e223bd476f885b10de1e4c18781ef0eba084c09d8d58827b10fc281881f0a460b3c294852f09561c4477a8edf10b621bc37a8da51b5d04ee02f836c826f211c09b872482370fec2aa816111761f3c528410993e613ca01dc1f1084600ea025c8ab134900ee4d280a1080606fc1348141030900de58689a5134622ec317400783e21f740328007161a2cfc5a089b9006e00ec2a5804b06b61ff430d840b008a15240028153019e15e409d8379106a226a046c2e70aa1012e0038b13161a379401b8e6f0076152c59f8f9d0f660b5c75f86051ada002c3ee837706f6156c09d8835017e03242be8d59033217fc28a822100961f7401d854b06ee156c3ae81a0809710fc3fe881f19ce183442e82cf10161bd473b862701be14ac01f8543011a3dc445788c906ca3a0c2c889f3009617a2046c08d0eae0682046c03f0ab609c40d0404b8df206ea01fcb4109d21094262403b806e26e40f887dd00ca098c17a81cf15221b0c01d835b0c36102c214882b017e1604064857d150a0204409403b80ca07c40038b3f054a0fbc74181cf0d86098c54882f5006e39bc5868f9d1bca3dc458982d71d7e18146b6800b007601940f881cf161a2c4c10982d4807736ec20387fd103a145c6738ed3044213942918d75059e206c29485ff087e207c3d185e90dea36946d74037800e2c345a08b3f03e21f74032804b06b600dc0eb81d30ffa01142a4878f000a156c09d80c90a3100de6b6800b000e2c345a08da503da145479f8b130efa0fbc59f83111d0611d47ce8de51ee20b5c75f860503e2)) (q (ReplayFast.packedGroup 6 0x21e412e88010d3a06820bfc13f16822cfc3ee862b13720fec42389d3106e2c14392890f0d3221640bd82d905be153c13e89f3027e2d041998847137218ac3ee806504ea06740b381790d8611143cb8af9128a22bc39781af03be1cf42e8856e82f711d42d48109040e2354441888510f21b342af83410ba2195a0bccb05161626e431587ce82eb05d40cb849c808b1654022417180ca076c189416b816602e42d8416993722cd434c88270b71056e3968b40829b09d430041498172129c15b4147962612b20a1c21d0e76137c1af41418be2158202bc41304ea015a09fc72d161a06da09ec407040504ee57b821f0e06017c30d8700800f1c7c00341278a26049c3114133916621640854131886a026c0a6412f81da0682093c9f30fba0b6c23a85a9040e2354441888510f21b342af80e8824709b430c411f85c6080208cc09f049904363158b0d0569042e4dc80bf0cfe1e8204fc10d013d041e26b810186b616c2048ce77012103c62c78240819b120c50e812302010306078837e816f071c3af40b5819a0324246409f94b2296c1a085d902c1025e17a81d70f21025604b813f024d024631380de811f2a0c35c84930386022e2b38827143502265a0866309f9021e2e58566810b15f434984d48103339c67d81270446025c0f0407d818e2cfc4e1804d10662b740f583bd0dc61b7c05580af02b21fc42a0834c80f7159c26b875e80eb3afc1be406d8fba0cb403f80eb0b96157c2b38b3f04fa01b416f80b480db2cfc19685af08c1001e00387dd00da1ecc014c029166901ce59f88c91182122c1dc88a280df27cc196406d800e2cd43ee86b90afa2a0c24680cd021618ac4dc8161150615f435c87dd0ffe01b439f889f15aa0a1a036c6b9104e20bc0e185d50b9612f2035c7710ed61d8a02bc0230a16141c19984bf074a0e840ee8263039e13740b881410835012e59f842507d500be37081a680531ae406040078ffa00a46b6860519ce13946ba881b0bfe00bc59f8b0d1f3a2d046f28f71160a2c2c589862b000e26d42eb81f10fba01940258413131626440188efd1e7e1c4c20e8131129a12fc281843f0fee207c1f788c7118622ac45d8e83086e148c6ac885d10161bd40208f4f067e0afc11b88a300a327cc0c5404189d20102025c02f167e2c345a087b3162618ac00389b5009a175c0f887dd00ca218402587b30a86061a025c9a9080a1fec02880bd0a86012c21784310a0a1ec2025c557029e06b439880250c220f4c1a6402f8ffa001c1358b3f005e18ac00389b5009a175c025883307e6015c3f7818680af26b438981430fee02f4455836514f20cac210862c8097031c0fd402f88ea1f7400385d7005e26d4315804d03e2019456e8051134a012c018843710ce1524002851880a3144c028404d81960132028c40505ba1fec1a98138809b03240e6403b903e379201cccd103fd00c604b8403027e0122017c04d0fc5001e003802986662d04586862b13721d9a003c7dd0c56001c4e5802902ce0f1c1e0803100ca00e43fe802e8073001c01487dd0c56272c0b383c7078200c4032803b0fba18ac0b380650ffa00e201dc7fd0a960f040ea81d907ba0f5c5a08337073a0f1c1e281f10d021524002806b0baa00ec59f402f83e21a04300812f004a15240028af7005d00ee5a083d706a208742998374807307c43408601025e00942a4800515de00be0c4807102a500a659f87fd0fba18ac0038031007600a458980391bca1ecc5828b0b00ae272c032802f00a201cc03a80230a8601ea028c7dd0c561ecc5898051168218ac3ee841308220e3c4d4821d06be13144898953121e2544217806d02aa15cc2a780e9031210a2028c06f0a8601ea017ce6f1ada002c3028ce709ca35d440d85ff0a2a08840328cd11ee23e745a08efd03b2074c0eb82d71d7e3b4c0178089011602540398149083607fc21f880b103e1bd43068e77059e189c06f85291dbe3bd4028402f9cde35b4005860519ce13946ba881b0bfe145411089cb00ca07c47b88b411dfa074c0eb82d7005e3b4c2078f9d05ae3afc2718624805f106c21f881f005e02147698ebf1ee23e7403286250916232446087cf10d202dc233407b95ee1c944a986e1031215cc074842880e31a2c1c4406f8f662c4c5a081f109da0d4410e827311ca11ec0aa862b0e4a244c487806d8a86053a028cf3f0c51011635c882880732d044e581f100ca00fc1ad87fd09ae185c02281670a7d00a601d8f9d1682015c7378efd006207640e981d7000e272c16b86050c5635b400580650d962694209866b19ce106c2728cd11b7635d42038517103617fc21f851d00720224045809507de05240ff880b1b86080c4638f711da63afc737860d059e14a474187a310b63b7c77a8711046600a431b832f102e3a2c73b87931bc900e602b8e6f0062075c032862b000e272c4d2841300762d0436581d30cd6106c2038d6d001636ec28b860519ce13946ba881b0bfe10fc28e81f119a21e447698f9d1dfa0b5c75f8f71005e060c042807d010e01ec01c85cb050a35640f7880b118e370c1018624807300c40eb862b000e272c4d2841300762d0436581d30cd61fdc3ee81670f22050c35d80570a9600e441a89a50d96012c46188bb139a1e840f58597082e0a0c08c82bf114500e63fb81430cd61f741ba820b00e2) (q (ReplayFast.packedGroup 6 0x9e3128ed30b7e244c01380c08053135c3f040238fba26e40b3800d0e3e001c57c87dd0042135c3f0402195f2167c4dc8a91115e164413e81a50c2218fc085882701ce158436085e7029d006e4dc871f0fba2cd4014857d15061ae40b180c70dfa02d40f587ed0b2e0f2c01089f30ace172c00d807e80432a0c4dc871f100603942cf82b702d60524386870b15ce2b6407187f2801f0b14461800e80372be42cf80e5105e236444f400f93722c3442a831f006e03d43ea400d8e3e008c5e1858f167e0084289800f0fba0ccc003801b001a27cc2b3832d0cd212b429e8999064a08b2006c021003626e40118d6d0016163459f8513001e3a0c3ee83ef05ae3afc0038065005a015c737806d161a26647b88f9d001a00f410b8da5033207b41ae85150a3a148c167806f03f21f940f984470f46024429585e9108e16dc05f80f5085e1614130859d00ea0c52037c02306662cfc0108513000e13b42c689b9005a01b4586803d001a017c261850f085e13440374075833e1412037c01b13721f7413a865d080a23142578389049a0d4425c85810e7a1acc34a406d8fba12b202bcb3f0042144c01189b9005a2f0c0078537024d00b6199802c80472cfc0108513001e1f74199800700ca053420280d101aa008c1a980710e3e0cb40c881130bba031c4dc801b1322059c1a681230aed008659f806500422c4c41b85550542015a010c71f066626e4010828f051a2c142c783fb09da1f7403689f313de159c19684c30f8a172c2e4856d055a068459a8a0504ba03f41b2406d804235b44dc828f1b4a07b47ce8f710b1a3bf40078e83067e3cfc1f782d71d7e3d3c003803d03320d746f284f1103e148c16781f310de216c29580750a5e205c3fc8e8b0e2239dc77a8e6f1dbe3b4c2db817e809f0c3c03c403d93721f742be8a831006069c35a8827088e16542e58284805b16343ee8065166a01bc2be8a83062a200c0d380f9020a1ad415581150342172c34c40218e3e008419987dd1ee2339c2728efd001e13b416b8ebf000e35b46ba802d022e00f44f989ed13e2130c3e28f9d1bca111c6d280fd09e2031c1ae87ed0fca1fa201ecce709ca08346b68d75005a045c28a80210c0a3dc413a80a1001e00f46d2835d1b5e013c03685cb050901b6541857d1372023435c80a104ea008401e8b05161a26e41fd800f0fba2cfc2768333000e111c2ca82171082066c4c5850f04e601b40bd408d819e0a8c15780b6809f356442e830f027a089c04687251226013a046cebf07de3a0c29182cf161a3e7477e8f3f05ae3b4c294852f0ff21c4477a8edf10b621bc03c8de480db07dc122403d937213b41998555007a230c2a581330235008619987dd167e339c27289b909da355c014818d018e35b408b885d004218d4396872b00da143c128818a80db1eec3dc89a280431f740148b350db2031c3f68ed315061ae405a8f711dfa003c7418f3f09da0fbc19982d71d7e001c0108b0d1f3a37946d2835d1b5e13c440f85230c4a0b3c03685290a5e1fe43888ef51dbe216c4378079061e071c303855f02a627cc41786cc80432cd42cc400f967e13b419980651166122c007851305c626e4046858f062601bc01082ed0f521df44f98365104e19642db809a811b0b8c289848b0382034406a835305d9003e463800f16261552007c8c70aaa0b1459f88c111920ccc13a8179035204dc528800f13e602320d4c0650d8615620a6c4050299050604987dd166a00a42be8a830d72031c05a855f0352286c40188270baa050434c40e58baa054c2b085d101ca0b2a0d4c6b90fba159c0dc85cb0b7204845038418819f060c5f780ce80df1f7459a857d15061ae437e80b50db6069c4178a5d100601bc50a41a78fba1a743e141a58b220d92033c7dd166a15f454186b9016a019a0cbc2eb0eda16044dc84b083232a4433482050a81009e5468a250abe009c3c689c10bd5062e59a86990d72066a0c3caf70b3d01163ee804482e3200c0ef85d10b6104ee05d81a88267019436181ce81832bdc06081ba819b2a4424588d481931ea41a5882a817f26e43c68b3f09060d3406685b10d6217440d081bb017e0a2204dcb3f01921a644dc8065119204cc0fa848b023e21640dd87a908c60c4c217878d0f82067c30884350a0a161404d40c9921e085a060c6c105e1013e3158725121e1a640038b3f0e3e2bdc09f8b41137201940bf80c9009e0302064c78d019204ec4f9845b02e220340c388d90e06042c36084d8830f1c7c3808275031504ee4dc878d0666274c38f87dd065a185c0e38187105503264dc878d027e2d0406489f3108e04ec54880b6827718ac392890f027e2d0419980070fba1c7c03285ad057a03d413a813b03390326199871f13720d340c1863f0191062e361819c830f16442f140cf819e1c520c1c0cf0fa5013e3158725121e1a6409f8b410666211c41b8b3f13722324459813306461b842b386b10306017c0278a0b141e22720c1c73d02f103263ee832d069a0dbc0d086b70ba21842060c62b0e4a243c34c8837160a0fec3ee8b3f027e2d044dc8065119222cc24581330f521b842b38897113a1ac43e080c90c2209d42e3879714b2283c060417f8c561c944878699106e2c1409f8b410666274c42383fb0fba2cfc4dc885902f605fc548845b0a22235419688d91106) (ReplayFast.packedGroup 6 0x163c01089c3009a024c2af8023017a054c41d80270619008600d800d0126163c00589c3009a13842af8022801b002c4e1804d11722b7401081c70019008638f80070fba111a006c0c705de003200dc00b000e1f7459f802900360082014c00b0bae001c3ee8037001600b42c780290aae1962014c00b167e00b44e1804d00520cf401988b9166a1f7456e8833068a13b42eb87b1086615fc2af803513e61c1c43b85710d6612dc1ac8a7f10ce001441d81af12e6011c30e8549151e02643c3403796821cb456980370b1e2c343ea808901e611da01bc00b16820a5c39680070fba01940a68b0d022500d609c84570b4203fc1a68386806708ec3f780f0805b00a459f800b000e1f74032814d01a203542da83530e3e01f42ee40298016270c026886110960fec2eb87dd0f16174c01184f5064210742098830804727c4333402196261f742d584ad018e1ca4367401b8a26056c0a3400d801a27c436f400b80162d0456889ed0531003606381eb0abe0ef439e86e30d621b7a005c62b000e1f7438f800b162612b2005c00b001a1c7c19980070fba006c2c78bc30b1a024c2af802104a6054c417883b008e00a401184ad088e2cfc38f8027019a0d940ac80f70d62114c3d485410e7a0f2402f80350731008e006801b0126163401081531076094c0058b3f05b6008a014c00d0036024c2c6802102a620ec003800b0b1e1f7438f816f095a009e4cc866110d9008e5e1871f000e26e4066874902810086003800d00361c7c33282b68037009c01187dd001a1c7c0038447018e07ac1de86e3004e12b40058b3f003600841998999132200a426b89b9080a094c0a9855f105620ec0238a83019a1b7c06480ab02b203dc0608541013a0e62014c2170d321cc403340278fba003438f8007095a002c59f8021080a0b6c1ea89b9132205e400780d101aa059c03983530cd215da010c0b3030e203408181a10b960524301828b088d006e006800b0e3e001c3ee8021095a111c01180c70e3e07ac1de86e3018e2be42cf89b91332085c013801b01cd009e0b7882b15061b7a011c9b9019d003e38f800e8043001c006800b167e1c7c57c859f080a1f7416d83d5137212b4223817901a203540b389991322031c03983530042085c2bb888f0e62053a00dc73101e9003e3c2864b0711002e38f80070fba002c58984ac801726e4006871f000e2cfc00d858f1786163400589f30ace17c42b083810baa20ec066827d08ce2a1431f400b803600344dc86210e3e163c4078ed30b1a001c3ee800f1dfa002c011801b0b1a0034049855f13721c7c0038b3f0fba003c039802706c6199415b400b805a39bc6dd84071ada002c28b8f7101263e7416b8ebf000e2324014871f0cca0ada014c82b150635640cc81ab022e10fc014402d8fce17543328560804f0ccc2c680270862024c2af858f0e3e001c54888af117e05040f1847505f20bec17e824502ae00b41ad805f00660dc2016c61b0e7a177c0a98695000a011c2a4808306f1008e0068dbb080e006c6b6800b0a2e26e4310871f0b1e203c769858d0126157c7b880070fba003c7ce8efd06660b5c75f8af90b3e0c1c41687e11076200c0238a911192008454187a9093235640cc81ab022e10fc011889105f2082a011ce6f0a3a189440f8de48037001c38f87dd001e26e4199802313e600e401b84c506b6071c30d815304a620bc0168333004627cc3ee80070e3e003c4dc8039006e13141ad861b003500b60d2802c8073032c2bc858b010e195a01bc00d0e3e001c57c859f004627cc010801b005b26e438f87dd038e054c129882b1076042c5008a050e6e01ea00dc023181627c40038333001a1f7438f800f003626e408482f9088e031c2b381eb0b960ef437186df0afa1ae4072823d11b220ec023820a80471f744dc8167000e0ccc00687dd0e3e003c00d86051b76101c67384e5041a145c7ce8efd05ae3afc0168333001a1f74003871f001e2cfc00d86051b76101c67384e5041a145c7ce83fb1dfa0fbc16b8ebf15222a3446188c91ada3dc42aa8e831aea2c1440d8117087e008c57b8ae71da61c8401b860519ce13946ba881b041a145c79f8f9d05ae11d401d8da5044e36bc2918dc3059e14a429781951dea3b7c42d886f07c600e417940379cde00a2011c9b9118626a445f88af066600343ee80070e3e003c59f8023004e006c2cf8037152210c4199806503c60be417d8245013a071c0a9855f035e111402389490da2072c1cc837b04f60c1201bc10b03d60ef437184d70abe18441788a830d821b7c223402d8fce00b457b8ed31ee200dc003800d0e3e3dc419987dd001e006c3028ce709ca3cfc7ce89b91dfa0fbc16b8ebf10b23a0c6f284471ada35d440d81170a0610fc291881f059e14a429787f90e223bd476f885b10de1bd4405885d1ab21b9c40680e4806f39bc6f282211ada35d440d8117087e207c31288c1016d00b63ee84d70fc100a628e86250a1a080a013c71f098a0d6c0e3861b0b62054c2c887e6804726e43ee816715f21f740148007001a0ccc3ee871f001e006c57c8b3f004610c47b884990c0a339c2728f9d13720fec77e82d71d7e019454888c3119235b42aa89a91aea2c1440d8117087e37942238503103e031c0f585970796009c57c81e305f20bec122837b02ae152c1c5861301c1)))) (q (q (ReplayFast.packedGroup 6 0x39bc3d1888b0a5226e457788eb1e7e0cfc4f6878d002e3dc475f885b1dbe3bd410d853500621dac32a82f1013e0e22018c0171d7e2bbc09a8b3313721e3419f8f3f1cde0fbc741862b19a23b4c6dd86f51cee3a2c40b860b04621b247ab8f67073e0b9407d8807046a3d8c7a98f430c6e08ac77e84ff131e07f412d822311b200cc67d4007966626e4001862b05920ccc59a87dd167e1c7c3eb853b03e2001c3ff8019006a13b425f80a10eba1dc41d48395109200dc3c6806b09ae2a342af8030806b2cfc59a8b331372000c31582c90a7607c400c8f4f0ffe001c38f8f9d05ae3b4c1f78e8319a214246b68d75009a045c3028d5903de202c1f8820d0a2a379440f82270a4639bc3d1888b0a521f7437a8f3f067e00dc3c68f7105523bf428985e910c2175c05e85d30aae065c011814f09ea055c267871706a618440a982530b2201e2019c071048500c60c0864080330ccc3ca804080072ccc315800300322d04586872d087219cc5a08b0d0e5a2ccc14a85cb050900b640181528033000c0b18b3300321bec006803110b22cfc24582d30b9e2a0c2318035167e11b42388333166600b413d8265030a00ca016c40f00c62cfc35c85cf0666122c00e81c5005900d638f86b9166618ac3ee828506060c2414d855b004e0dc2019c28506060c240c74031966618ac14289b908aa172c43d85b88033000c599871f0d722cfc2e78333091614ec339873303e2018c207801d038a0064599862b0fba21644dc81e50109006600c82d302ba00b65438b330c561f7414286d70dfa0c242ad809503ce1e3a00ccb33050a172c0b4400380062d045868066800733442848d6d1aea013408b8b350c0a35640f7880b07e2083428a8de5103e089c42c8e6f0c1a3dc459f848b166618ac3ee8ed30e3e000c58682c706362bbc16881f119ce1b0c79f805b003a103c16b8741067e01d41cd80731d7e3bf46dd86f51e9e0b3c73b80910a523b7c2978ef50a6a1c443648f571ece0e7c17280fb100e08d47b18f531e8618dc3058857044633ec03e80710ca9000e38f8cd10a1235b46ba804d022e2cd43028d5903de202c1f8820d0a2a379440f822710b239bc3068f71167e122c59987dd012e3e746b68b351bca2cfc2458b330c560ccc00187330536161437d8179007a024c27680630059000e0318f3f1f3a2cfc59a848b1bca00c437d8b0b160a1ecc00185ad0065000e16b8ce71f3a33442848d6d1aea013408b8b350c0a35640f7880b07e2083428a881f044e2164737860d166626e47b88b3f091618ac7698dbb0dea003c73b862701ba14a402b827b04ca0064001814503ae088c362803901123bf4432808d05fd006666885091ada35d40268117166a18146ac81ef10160fc41068515103e089c42c8e6f0c1a1bd473b862701ba003c2078ce71e7e1c7c7b88b3f09162ccc3ee80190666216424582e3023e1ea42168463008e27cc06d84730baa161c0c2856107ae028c03f40199dfa021c0b2801903a600d436285d70f62014c542882a80af33442848d6d1aea013408b8b350c0a35640f7880b07e2083428a881f044e2164737860d0dea39dc31380dd1b760ccc207806319ce3cfc7ce871f1ee22cfc2458b330c561f7402d801d038a1564039854b00ea1b0c77e81d100ae00d41588039009218f4040403185ae103c031833f19a214246b68d75009a045c59a86051ab207bc40583f1041a14546f2881f044e2164737860d166626e47b88b3f09163b4c29d81f100b600740e280730736076c7a786f5101a39dc088862701ba14a403a8efd0d7614bc29a82091ece3d5c36487111dea3b7c42d80311d7d025e0fd82bd0df62c2c58281f10ffa016c6738063081e00740e2839b00ea1bd477e8e770c4e03740434093966a21642c28b330c560a6c38f8cd10a1235d402681170c0a35640f7880b07e2083428a881f044e39bc3068f710dea39dc31380dd01260b5c7698cd10a1235d40268117166a18146ac81ef10160fc41068515103e089c42c8e6f0c1a1bd473b862701ba14a46dd8407167e122c599808907be369417940939dfa015c06f8ebf0aae21841538023029d00f600d803c811b05dc41f40899ee20b8c2348047029602f40a940879b763cfc7ce8cd116661e4402b8035007202f4111853907f101d6207806309160b8c28987fb023e07d4231842f00e900c64308b330c5626943ee86cf0bae249c01880f301a60544002841881072ccc30f80b9027501fe19b8254806b0b5c7698ebf035606342818117087e207c737860d059e14a42978f4f1b763e7442e880b0dea39dc0488edf1dea1c4436480350bb6215c7af8f610f7a088c535872080fb33f43488cfa80f7147c03682cf047101e608e88d080db3a0c437806c80e7018c24783b3012d01be348835680db0fbc42d406796822bbc00440579e7e3b4c16b884c809b22d4056404785da1ea44f98802807b005419984e9167e10943048101098900ee3188557029d00e6737885707c218e2012c187004a062201bc9b702c100d67ce832f0c6e0b3426d403385aa134c245833306261a0c0e9834307fa10340a1402d862608643b2402988ce05d42f2402786b61cfc30b80eb0da900864f981b280372a141e8400d8666002c3ee8b3f00960f444dc8a85030600540068107007d00360e38608801718ac005801b001a) (q (ReplayFast.packedGroup 6 0x2cdc38f8af7101a167c36d81f10039004659c8b3b00022cda007c215166626e43ee85d10f8e196437085c50a99001e59c8b3b166626e40158bd516162c14009800f00222cdc005803b16722ccc59d87dd00562cfc59b86fb0022004c0108bd51372001c59c802b1676004410a8b3317aa26e43ee85d1071203b43e386590341001e0148b3b0056001c59f8b3716662ce400987dd0df6004401089b917aa2c2c582800f0072054c01e804112a2255419c4041907a2cdc59f848b088a0c5c13a819c80530cd401c8153105e200c0e485b90ace2cd40ab80288077005c4e98847071203bc07686890d0e21c4220402195ee2ccc4dc8bd516162c140078b370016010459987dd0df22f544dc802113e6159c19a85730075008657b8b37167e122c017802116661be457b89b902a620bc381883d0d8212ec2b984288083005c4e98847071203bc3c286890d0e0604220403b824200ea017c71f0f0a17bc03180c480432ccc4dc8bd50fba00e2009c02b0df62cec5868b3f084a1d52008cb3b1672000459b400d966602c405d87b4800f00ac59d8b0d167200ac37d8b3b167e0084006833b0496004459b800680232cec5998b39067600ac37d8b3f05c618ac006802f0fba2cdc45b82750916004401e801d0f520104009842f0bc9010659989b9025a12e43b4803a807b122c023402196722cec0008b36801f1f3c599400d967600ac5868b33001a2ce401e8b3b001e2cdc005833b00561bec010403d967600ac37d8b33166e006c0e389891055003e59c8b3b00022cda006cb3b16722cfc015800f001a2cda007cb391676000459b400d85c61bec599862b007a10244dc87dd091607d403182ed008e10bc21a800d03e200e40078152807b2bdc171871f16661f743fe8b370916011c4dc8675105900ee07480db02a500a6245802880572ccc0158b3916762cdc086800080572ccc59d802b106e2ce40008b36805700ac2898b3e800f2ccc005800711be274c12d40079666002c0038b330fba17444dc862b042a1f1c1c48659025d00ae5998b39166e2cec015803b167e00f4005833b00432bdc38f87dd0082185c01080328083071c00b403f95ee06240b98032800f054c137894d000d00f63ee8b370676005438f8077083e0bfc0b5840b008625fc415403b96722cec0008b36805700ac599803b166e2ce40008b3a8077113c59d403980722cca017c4d109be143a015cb3f166e122c01582e30a262ce4599802f166e2cfc2898b33005600ec19d848b05c62ce459d80830f520bb44f9803c805f09d445b8b3b00021ea400e846305da10bc21a813102aa0184017819f087900f659989b909da16ec02f85b08077187c59d40398af2036c06b84f880572cfc59c8b371676000428982e316662cdc245802b03ea011c217873308122cec031843513721f74315871f001a07c425640379666172c14840238ca22cd2006c71f0252008c038800d02a500d622586c48067297c2e140038fee000a017c62b005d00c654880588057047c59f4025814a05f2011caf70049007e2e881a0803326e4415401793a60aca008c4e708290036599857900dd001e41d88d9035d0016582803680071ffc143400180022d045868066800300040018b330df600341428b330b96174431586d7150611540028567015e1ca436c88030bf6036402240058d722ccc3158a8308aa05e4045814e800700040018b330c562cfc14286d7006e172c0028b33050a172c54189b9003e18ac3ee8513001a115404285670aba2104087898f11a61ad4129400587f60d0438f808e8003000c7418cd10a1235b46ba804d022e2cd43028d5903de202c1f8820d0a2a379440f822707de148c59f8b331da60b5c0008b0d0df62c2c5828f9d1ee2003479f833f02f200e400883111e9e001459989b90fba175c0b688330046224427a80510d99001675f807b1dfa0b6c4c8803480030b5c003801913da2b4419f8f3f166618ac59f8001001a1cb40fd800302be1f741638e8319a214246b68d75009a045c59a86051ab207bc40583f1041a14546f2881f044e0fbc29189b91da6101c18d8aef11d600ac00b8ce700623dc4188891b1d7e029c17885b31e9e0b3c0a786c30ed61afc12d8529018636ec37a898f01d201b477e8da505e60f7c73c84790582064c29c807d07221f840028a910fb1006659989b9000618ac1648b3f19a235b46ac81ef166a18142848d75009a202c107833f1e7e3e74003847505ae045c1f8820d0a2a379440f82271da614ec3ff81f100323d3c0198b33137218ac3ee804910c205b456e88330aae027c4488a1f0fe227cc311851a80673afc7b8807b00663bf2008c33305ae0fbc7418ed31cde1e8c4458529166626e43c68f9d1d0618ac3ee8b3f0e3e004438f8b3313721e34315800d0fba012443085d7017a155c011803b029e13d40ab84cb099e1c5c051825302a618444b9811d04b62a1453c88d108260ca42d486a3025610c403440118bd2004401f801b06b605c201ccda5009d00d6084825b110621e436640338a260b6c2d28623085e0152018c1191665001e59987331ada2cd459989b9167e18ac3ee82c9000e1cb416381f100323d3c599862b167e0004006872d0fba0b1c67382d71da6000c1f78e8319a214246ba804d022e2cd43028d5903de202c1f8820d0a2a379440f82270a46) (ReplayFast.packedGroup 4 0x4459d802100322d040078b3900060ccc0038425065a1f7431a862b001a005a00ccb330042043459d4003967e00a40108b3b1666000c007cb130a2620da001c00f16662cec59c8b3700161f740108af70022001c31a801d13a6001400b825b0b3e185c56a8002801f2cec0098029166e2ccc59c8b3b0fba006c242842500422bdc0158333000e18d40078b37003602cc35b880d004e076c01a84c4801f26e431580190c7e214c007402b966600840868b3a80532ccc0108b3b021a2d02010cb391676000459b4015802a1094196873c803b1744337401180222cfa009cb33166a15f459c87dd1372007401b869880232ccc59d80290022004c28986fb106d004e0148b3b00222ce40038b3300560b8c191844f004200a40088b370056001c1918b33167618ac59c87dd137200e40e3801b002a004c016402180260082015cb3700c62ce42458047000e1ea459d8b330c5626e40148af70b5a00bc009815301b500a659c8b3b00022cda008c0111671001e0038b38803b2a0c413838c800f001c5a089ed15a20a62008cb4115a21242003cb39000e2ccc59d802b0022007401486fb161a049457c84ed166e002c38f859f007e1ecc0d140298df61f7438f833300ee185a00ecb3900562cfc00386b713e6109452f873d06661cbc57c80328027))) (q (ReplayFast.packedGroup 3 0x22003c0070a99000659c8b3700022cea003c0a90049001659987eb0afa26e401b40039666008459d8003162620dc0028513167d001659d8b33004204345a04003967e001c001800d000a2ccc59c80210d6e297c1998015002227cc0074011866618d4196861a801f2bdc019400d80422ccc59d810d1681001600280131675001659f8b3300222cec0038b370042211c59c87dd0c6a0034005800500062cdc5998011167600645a08021001e001c0068b39001607dc0fc88470b42006c4e988ca800b0fec4e98005002e234c12e801e80372cdc5488669006210bc1a9850500ba110a006c003001a019412c400d9666) (q (ReplayFast.packedGroup 2 0x240038b331676001459f8b37000611d41e881c70019002e0058b3a8013002459d400d967e000c23a800113a6211c46586a313e6003c00b4005800a2cea005c001027e2d02004c0031666012c005400796760014001800910b22cda002cb351666008c36c8b3500020014003400996762d04586800115da) (ReplayFast.packedGroup 1 0x59c8b33000218ac59d400180022ccc0018385000e000c59f8513070a0012003c2b5168100160008b3313a61552001c00b166e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800a40000804000000000000000001000a000000410040090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800a40000804000000000000000001000a000000410040090000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800a40000804000000000000000001000a000000410040090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 42, 52, 58, 85, 87, 100, 174, 183, 202, 205, 207, 219, 229, 231, 234] 0x4a00800a40000804000000000000000001000a000000410040090000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
