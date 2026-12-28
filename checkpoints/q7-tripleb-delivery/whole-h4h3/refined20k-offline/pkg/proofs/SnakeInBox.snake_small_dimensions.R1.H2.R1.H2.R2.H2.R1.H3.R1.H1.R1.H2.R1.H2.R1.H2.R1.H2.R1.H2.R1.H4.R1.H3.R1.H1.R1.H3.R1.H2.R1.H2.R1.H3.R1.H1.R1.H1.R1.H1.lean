import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21842c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a473869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e1c5)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0xea1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da3ac568ab)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x14227448821) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba56d236)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xea19431825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe618c29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x13a2544681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021e43b869) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x134838))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1b432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d44e895)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd219c32829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224446889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f470881)) (.fork (leaf 0x115197) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43582d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a25449815) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc4087f)) (leaf 0x34c3985b0ae15029c43026)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232462889)) (.fork (leaf 0x101163) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1121ef)) (.fork (leaf 0x15a2744680d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x4f01e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19422825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c619c32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11318f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2d4568a5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1161b9)) (.fork (leaf 0x1b21642a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c54869)) (.fork (leaf 0x10117b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be35c63897)) (.fork (leaf 0xf21a432829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1111c5)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61d439853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1da394668c5)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbc5712e0)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb355f2bc)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e440879)) (leaf 0x1ca2d452825)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x73066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f43683d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101c7)) (.fork (leaf 0x1c61cc35863) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a32c6284d)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3545a895)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758730c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021f43d86d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238460881)) (.fork (leaf 0x1722644b889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11d80a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c436831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba3344e88d)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf616c2581b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d236464889)) (.fork (leaf 0xda19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb155b2b4)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101df)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xf21642a849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x130830))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10d197) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbbd702de)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d638c5586b)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6334658c3)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2744a893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x10e18d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x108a0f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c440871)) (leaf 0x16a2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x72064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43a83d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d239c728e3)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a815) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x10d18f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3544e895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc758723e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x121892))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10817b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61dc39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2b81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e470881)) (.fork (leaf 0x1422644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1a432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10e1dd)) (.fork (leaf 0x1021c436851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2b44e88d)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1111f5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x19a2744680d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1422744681d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xee19c2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45683d)) (.fork (leaf 0xba1542681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2644b893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11518f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x120810)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21642a819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21e434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61d439833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1141a1) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x114197) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbcd722e2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11a804)) (leaf 0x1da2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842f859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f44087d)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4581300)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16625c49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1de3ac738e3)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4e01c)) (.fork (leaf 0x1ba2844e895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc21742681d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023f47a8ed)) (.fork (leaf 0x111195) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e634c59873)) (.fork (leaf 0x11218f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x107169) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1141bf)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3345688d)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0xd219c32849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5a034)) (.fork (leaf 0x1ba2744a88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1ca19422825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1141df)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1be2844f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc9d8c240)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbee452894483df2684517412983de2b72093c1270252064a122cd51048a354a17acad7105e0bd217cc8e903110bde0d585ea85e72b6c41782f285eb2b5c4ae86e485e72b6c32b8a430f590bc61858305030d0bbe57184c30996028c277818a85bb2b740cd854f04150ab618a82ac8593066c27042c1831e08f215fc3e907ca062a15ec1e915b90aee3748ad6857317542d442b792da25c457842b592aa253457842b3873e0e840c342b18dda2b5a156c30f030d0aae2428ae508f612545718a9505350aa60a1814503150a9e2eb809b04650a962eb85a8853721dc4fa89c08533232c4678188852f0e6c1cc8186852b2b5c21d829380fe045a148c391071e061a146c45708ca0a2e464894685130dac1b8818a850f3d447b0420f841e36ca142c20f1b6109f61078dae84f7083c6d64279841e36aa0d8c1b1199909de0d88cca84eb06c466442738362331a138c1b11989070e0e18cbe84df070c65e426d838632ea135c1c3197109a60e18cb6838f071c6504267838e327a132c1c71939098e0e38c9a84c3071c64c425f801632420eec1dd187d09760ee8c3c84b7077461d425983ba30e20e2c1c5183d072e0e58c0e84af072c60641cd839a30020dcc1cd17fd06ce5f881b303722f8a12ac1b317bd094e568887c84a32b54338423f95aa19ba115cad50cd908a6568865e844f2b4432e422595b2027422d813484470e5c0c342218a9a086e175835c8433067c35388d50d35085e09c8ad8842b37141768dc6841f369c0008da8841b328c3b18ca48417079456e41e380aa2b720f0c07f00f1010e19b8043067d077e56d87b316d61ec20e7cc17183207263598ade838f32540d08c96838732cc65a819d833a2b720dbcca3165632920d8ccc1034a330a0d7cc8118fe31545928c568017310c00581db03ba31ec0d78c2f187e313c00581dd038a31ec0d78c7d18c6319462a8c57189630f40ef8c2c835f31b46358c251632309a005c1e103c6077462081db1866073c61181cb182a07240d881b70386071c0d7800b1ebe3d745d2400b80162eca0d7c1af1781071e0e38bca8387070c5ec41b7836e2fa20d8c1b117f107260e48c0683c7310c62941e183ba076c0e28c6718d2315462b8c43189e30fc61881df983e305c5898c18836706cc5e68199179d06ce0d98bd083bb30d40d18c3683b707140e78c20838b076c0ee81c5037206cc5f98bf517da2f845f18bdd17a203f45e741dd839a300a0edc1cb1821073e0e781cd039230120e7c1cb182507365fd800317f9072e604819f181507260d881c517ed06c60db81b117cd06de0e181b717ad070e0e381c31791071e0e381c91eba3d6c5d141c980162ec20e3c1af177d07160d881b917c906c60db81b117a906de0e181b7178d070e0e181c51eb63d645d041c580162eba0e1c1af177906e60d881b317a506c60db81b1178906de0db81b91eb23d5c5cf41b980162eb20dbc1af177506ce0d88bc3036606dc7aa8f53173506de0058ba8836706bc5db41b1836206cc7ab8f55173906ce0058baa83632ee40d7cad31769002e5678ba6801300245b4800a835b00245b3800a835700245b2800a835300245b1800a834f00245ac800a800f002459e800a800b00145808006834b001457f80068347001457e80068007001457d80068003000457c80028343000457b8002833f000457a800283330004579800283272b545688aec83172b4c5678aea83132b4456a8ae8830f2b3c5698ae6830b002c56580088307002c563800883032b0c005416f9582002a0b6cabf001505ae52f800a82d326240054167930e002a0afc89d000d056e44d800682b32264003415390c6000a0a8c8610005053642e80028277216c001413390ae002a098c855001504be3c28006825b1e0c003412b8efe001a094c77d000d049e3688006824b1b3c00341238d9a001a090c6cb000d044e343800682231a14003410f8d06001a084c681000d041e33f8006820719f400341018c82000a07fc63d000503f631d800281f7001c31b800481ef001c31a800481eb001c319800481e7001c318800481e3001c317800481df000c316800081db000c315800081d7000c314800081d3000c313800081cf000c311800081c7186400440e18bd2002206fc5e7001103762f0800881b715b400440d98aca002206bc3010009035617f800481a70bf400240d185f60012066c2f90009032617b8004818f0bd400240c385e6001205fc2f1000902ee177800481670ad400040b185620002057c2ab001102b6153800881570a9400440a983620012053c1af000902960d68004814706ac00240a183520012047c1a70009022e0d28004811306840024087833e0012042c167000101f6059800480ef02c40024075815e0012039c0ad000901c6055800480df02a4002406d814e0012034c0a50009019e051800480cb0284002406380ee0002030c0750001017e039800080bb01c4000405b80de000202cc06d0001011e0348004808b019c002404380c6001201ac05d000900b602d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x33520e7c1cf04e609ac1318ca8839f333c66941b984b2119c0e782570372095423f46118eca2b7a307c659007e2b5a0b8c1a1032a05c2232c00108c901e60cf80b7012e01e2306c81515c1126e542849a871b16fc1c6444183321102305c19f013601e21c2c19f00fe0e1403c432b833e1a6a004c00906551826151884884331f2410c413d95ae1b9c5b982b0827304e409e40b5834602d2270c4e115c9181e3f58ade8c0b1ed456d4603800221920d4c1a914c118064e08ae28bff279457245fd93ce2b920d5c1ab156117e64f58ae4835b06b430b411b82362b5a2fbc6e515ad17c63738ad68bd7206c57045e9902e2b82161c0010585179e04f8ad50d8117960d3898a8987130c57145e3834205c22f0c1a50f0d17760cf8078822b045456b4117822e2b5a08cc11915ad047608e8ad68b93066401541eb83d62b72181c0050605132e2658ae28983130457144c7898e2b8a262c4c515c5138e2718ae489d713ac57244e989d22b92273c4e715c9079e0f38adc83b3076456d41d383a62b6a035c00300d507560ea8ada83af075c56d42af83421d3a003c007055d17064e18ae28b63271457145918f562b6a2c7c7b315b516163d68ada8af3271c5714577835a2ae22bac009158915be40e8ae08adb1f9c56f456b937a2b8a09bc13715b104d609a8ad88ad31c5c56c4567833e1a6a2b2c71315b1158e38c8ad88ab71c5456c455790322b8227cc81515c113d6004861e84cb13d427c8aee84b72b8c52683f1077d0736132825b1912322c6408c7f035e155c12d8c89035e31fc6408c8b0e4a31b46388c5b188607322abcad7029631ac6388c5b1886073212dc25b0aae156c12d8c43039a3174622825908ce073c12b81b908fe09545ed8b0717b9156e12d8c5718b6310c0e6455798aa316c62181cc83a3074456d455386320c7c0c3455195ca176c572819b038d152606780cb030d14f656b88290d620aea29bcadd032a082a29ac9411716251a297cadd031e07cc0944525808a062a28dca2d171a289a23fc47f17dd0c061808f248a1f0c04791425b84b631da0e7c1cf1835119e2338c288a1b294451645078076011c19c4503813a0a7411945019e02295478144e59c2e0dcc70c44df9cca2474733446185461184388813689bb25cc56c44db866e032419c44d9915e0c6c4a144d7800a062a26acd8d0546362a268cd611a7e351a267cad7022e2c7408a44c992b2254c1848336897f066c27444b9867e2c1419d44b5810a082a258c2d7076912ae15f84a786fe10a41de41ed83da2b72250c19715b9127e5408a7d15e1126e5718a8905ae130a24cc2b5128d125e48c891515e1047e56b811f160a046a24acae305ae16fc26144098aaa148a151cae108120a8c56e4409908e2b6212fcae308f614ac26141db89ca2b920e3c559081107160cc8644838723544688188836f0f9c1f18aee836325145c78940801706dc24a81b10386072c65881c70016310c0e28c4b04be06bc62f400b84be06bc0ed8c6318f2002c6494495999e33620dbcced19d6125466d81b719b912560e58cad04de09dc133cccf19ad072e133849504b631e40e581db18c91256647825b18ea31ac6368c8d19022c9c63f425b8396318462181cd8366311a0e5c1b3038a31320d9c25b092a125c0e581cd08fe06ca24bc1cf183912562338c2a88ff2b745f6805717d511e66cc80071b3511de6e980051ba911c66f088af1bc511be749845d1d2911b6237846d15c63bdc5278ef888df2b6c77b85471df111b677b85431df10c061808f2107e23c7a180c30115c509767a081ad1e8507767a480091e95076e0e28c5103ba119c0ed8c2e838b097423681cf038911b62338c2c839f305c60c81cf01062b5a235c7610fcd11a656e81f700920af2233cc25013e309a0f4cc7f19021d0439d819283cb1934372408995ba079404481e888cb0b9418c82c288bf000418682cd058511463f68ade88973b6c2808edc8883193432244398de60aea219c19d013e08ca216cadf150e1fa2213cae313862e1c4e2441d8fca2b7a20dc23b046602540c5824704822bba20ac0950315103e6a88d5310022b7a111c3930445102e1ea80c307b5102617584e08803265c4cc818887f31ebc56d43f1952e2b7a1f5c71f0325035619f804315c6132c26180d50146062a1ebc5270a5e2bba1e8c6eb15ad0f3e05e8ad8879713bc278818a8793124c2488186878b11741b343c385120ce21e0c5bf08f616d21dfc9bf15c50ece5218a3d148a2b8c16b8336875f3b6c4fc8edc86530e0c194424f9aa2093c6a9434595ba0d142aa832306ba079405f808903150be647582f8875b22840c443ab9e4e177c79443a7905e205a1d2c92b124a064a1d1cb2d03d50e7e4fd89ff15e10e764d289a303110e666848d1e827b04f456c43979e1606a4786438d88f616ca1c4ce6507d6399a1becedb1dba280c5028192827f0a7409f4377827e2b621adc3830b5d04e656c8b1502710d6671d8e4e86af3a7c0d38ea086673cac199435590f22b8a1a9cb510b610d3e23d85aa868b15541b042ff85fe3cd2199c2ff1e650cc64f989f115e10cbe5508a9d15e10cb64f48ae486572a844228ac4865316fc2d643278eba064a192c3b916860eea191cadd0aaa0af2190cedb09e63b72180cf1f0b8e3c8217fcf2f03563cc217ec95d12ee) (ReplayFast.packedGroup 6 0x3974394476f811a01ea3b6cee31dca0c847648ece8ed7340c1048d048ed333c413541cf8b860bda0d9ce471cb239aa0d7c1b3035e073a3b2ca8515bd1d6e04086828eaf38843a9cdf71c151d3e68187b91a091d3604083e906491d2e68181fb1a090fee73283fb1ccd1b8656d818b0d0600dc37041db95ca076c5a384e88e932b6c3ad87b90b1d1d1e75e8ece8e8b2b6404e81348e83099c13b473f85da0f7a39eca4314511cee18e8317030d1ce604880b48e6f35443fd8d528e53190c31186451cfe196413d87288e6b0aa40a0415d990231fc0ae8161031504ae095845080f701ec2ee47339b6a0b646db472f80a61a6a089c5850226163a396ca3714822bc2394c65f1d661c6c76087279da63b8a202c40503151576780855d1e051c6e312846f05fe189c133833304ed1c6635385668e2f1a8c2b3464b8c96071238ac6550e3e0f42389cae314762634364470f95b21c7435e85688e1314b420447078d7e159a382cad70d6220dc2fb47038bb6066c28141258ada049422846ff95ae1c7435582ba8d932b8c35b86c88dfb175c2d446f9818203140c346f192a2257c19846ed80ea01c408e46eb894a12ec2d946e98a6600f419b46e7846e2cb411c46e58182031434246e38d4207b2370cadb03a62ca40ec46df85aa0f941de46a595b6136c34181d2887305940b18aee86572b5c352843906551b7632781c48db72b8c5788331148e170236bc453017a109236ac6510389123e24789a715c91b4e0cb85e28da30ce45a0833c8d9f2b5c414871d0d56257415d46cd949e2b6a356cad70d5a1c7415d46cb95ae255c356871d105e0aea364cae30af216c443a86c78ebe064a362c5b102b60efa360c94f12b60cc235cc99113260622101c827103d07f60fe8203057d1ade4fa89f7032507260e48ad68d6b0a8c2f546b384762c6c11e43a395ba0e8c15e46af947a28c2354c311018a19f2350c28f053e2bba34ec2cb05851a6e01780c50b911a660be81d68d2f175c2d48695843e08740c3469380661a02348c2a309f11a3e42188210bd51a360f981f7057d1a2e14185ea8d130b340c3817709060874343c1950bc51a16246848b030d1a0e0f981f703151a0616b8541066d171e45e88c3077d0fc61f885c715c519fe0c78249046d19f601885c88cf725644a9895715ae14cc01e83388c470e247374215842a396a310ce431cb5187e7218e548c3b3874719461b9be6381a23ccdf31c1911c623c84708c33355c6b546179a5e350a26acd2f1a9111fe23f8d1e84c3098467d447799c233ea13cc26119e909ae6708cf484af08543118e56842b08543108e44842b085430f8e34842b085426a8e1e842b085423b8e08842b085412b826b04f236f210ac2151be9095e30a82570c3a360a30ac6130c3635b2309c6130c323562309c6130c2e3512309c6130c2a34c2309c47f0c26348223fc27108fe342a138c26104e233da0f0c19f00260a440f0426184d20984671402b801e00340cc805105e200aa33cc45d12f519de4c086c88ceb260433d467194b619e2337cab512f919b655a884c8c5b2ad433a446d956622021cbcab30f850a1e5598744836706cc31641cf836631c40e7846d190d09a60d98269050e31ca180c397060118a61cb86288c4b189431446679db23ba2331ced71dd1198676c8ee68cbf3b5c773465d9d6a3b1a32cceb51d891916741827c8c87398c73a46419cc639ca31fce611ce518f671d8e508c77384c71446399c2a38aa31bc2751bfd083e6bb820e8c6b35e410746339a9e358a318cd291a79002e0058d168c5f002c68a462d98e209a20d9c62d03663122316cc4518b9077679c81dc84ef3cdc0ee426f9e723cf2133cf371e79072e0e58cfe84ab072c67e400b8396002c68041cd84aa33920e5c62d04ce09dc13781cd039632ba316c25519d118ae12a8ce683bb3cec0ee42ff9e5a0bfa180cf1d060118a678d83008a1f3c6428746279e2e143a1cbcef5072d1896779839688cf3bc4233446f9dde119a142ceed050909f6748827c84f73a3c13d43579d1a0d5c2378e9886af0d5c75246239c821886718861f9c3613567028477842a37c213acdc304e909ce6e0827284db36fc13644719b7609aa10ac27908e211dc6dc82151b9111de23b8dd688e311c46f2420f9b12083a131cd8704c509666c2825888f3360412b42798c3a09e423c8d7f09aa363a23cc4791b3918766b4861b9aaa18666a086179a5a185668e86139a0e11fe679827184c2337a134cc85039d0986236847f04e209a46538c8304c111fe6678cd088db31bc143cc4518b106e65ee81b884bb2f6c0dc41dd850e077412e8f4683bb07747a74287850e11b412e8f4488db07747a64397872e3c242368efe872f0e5c789446788ce3c1c2368efc88cf0e5c7884285850a3c142368efa850b0e5c787427d84fa11bc74e427d86ae3aa213dc27b08de3a6a13dc3571d4d09d613a827b042a374213dc4771bbd09d62388dec84e709cc13a82151b9d09d623b8ddc84e711c46f5426d84da09cc10a8dcc84e711dc6ed426d88e237a2135c26b04da08546e5426d88ee3762135c4711bcd083e107826b09aa365a135c4791b49098e142826309aa3652131c4791b45096613e825909aa364a12cc4791b41095e13d825709aa364212bc4791b3d095612a8275039a32ac1364255999e))) (q (ReplayFast.packedGroup 6 0x62a434c03d0d49219e21e894690c311741e2836105be01340c5485d9cde3b8c73f8ed304f6211e3ea8ec09073167c2cc817115b9171e04e87fa86ab210406d85fb15c215f42ce885d108e218442d8ae106aa184441c85c710ce0efc56f8adb116e151c0b9803d1286234c39f843b05a21fb40c5856d0fe607dc56e48678c2229341df8a8515bd21962aa820a90c720ac524857690c316642cf817115b9217e4108330908f16342cc8ae110ba211c042885f131e1e2242fcae3107121763e58ade90b72a0c3b2484195c221043e58ade90b32cfc1dc484195ae2b8442085e890af13f44fc8ae490ab00b40c5485385aa1cfa423c5990b3e05c456e47ff826a2c7409b44b5887a254c1dc44a195c618442b5435585b21cfc41c835482f305e453a85990b1a128425a898f15c620e225acadd010a2b942a784e909c2028c063818b09f20a8c3ff84b4901f05dc56f883315b512860bc85990b3e12844d08ae48ff70f6c5a283d88e7f0ef458883b68937223439f417981b615f42cc859d02f229a424d8179150e2b7a24dc76515ae203c56d8533093605dc3fd449b89362b7a3b2c85305ae1d9457147fb8ff62b7a407cae1074d05e606d85fb15c215f42cc859f0b3a2b7c3e5883315b617a44148ad7101e05dc0bc8ae30c0216c45c2853305b200f442988d30992250c457884690a710ec1de483390662b82407c5e3101e2b72426c43d1285207640e8ae290972b64424c09d07b5201e56e8807008f2b74026855506c2011c191404b809604e2423c173007a0a2419d484190522b7a41ccae102ee2b7c4198ada839320a435885f68107020c0e4481b95b614cc40d48358006062a419c8270bd120963e58a8714f120763008b7b0af1128625085e2903700f40e8481986120f0a40bc19709c12056001819281b7036c2aa8adc90272234301421195c2209c40a40db81b617b42f985990b3e0842406c23b162a08da0f5cadd03d62c2c0f6480780aa0d12288c43b0dd1084e21d87e88423144457085e304222b84109882715bd084e57085e90f962b7a108cadb100e2b7c3e5880d0422084c0db480d95c220642f58829101a1fca288c08502e22b7206dcae10bda17cc2cc859f0a22204c06d8817103613e206dcae1036e036c40c84f90f962b7a40dc81903fa2b7240cc2a303d9205e3e58ade902b29dc2f44813901e2b72408c43d12a60ed2407c08502e1203601b8ad6901709fc0db4809853a082a17acad70cae0bd2403c173057d20164c78aa314f1200e2f582a302511ffe01681ec8ff72a1457147f595b605fc0ea47f3904e20b40e947f18596061a3f7c21700ce04d20bfc17f0c222b8a3f6c8f101060ee23f5c03d0a760cda037c11700de046238ec45b013a0f521f5c71d07d51fa616b852b066d1f9e0e8808f03a51b3629986cc8fcb25744a2414985a20cfa0a3c14702922bba3f1c38105d21a723c7c0d703151ca656d8761147a16121c2c09b07090d3e2df834e8e3706bc134878318d5096e571886f04b5140619a8b4d067909760d28192841b09743c785011c4e38e47108728839b08346788add15b633743a581cd19f23432322c25d0e3518ae3c78644850b097414243578f1e0d5a309c20d0c5511c6399847084db1ccc13641b9841a06e43098d7084e71ccc13946378e6618da12ac20d04a91f8610681cc84c306e41068260839708340e5425783721ccc106825684f306e410682788c2b08340dc86148fbf06e410686131ad511fe10681b908fd09c610681b904e109a610681b904d106be10681b9035d18c60058630842b083439981b90429189612e862486030974180462984ba18a2233c25d08cd11be12e846e8cbb140432e46598a02196213dc78f04f509f63c78e8504f91f662808eb08fab140475947d3833608ea3e8c4d11a5634ca3e7ca3314722bc23e2c7ff0ff6064a3e1c9650aed046e08e8b0302351efe1f780cd03150fde56d860516f60fe21f7c3ef07ee2bba3ddc37100720cf2186c30d0626061a192c42b06491ee6640872518fd06ce71f838903651ed64c786b70b611ece7718ee5075e3b2c76747b195b6193441b85848f5f06e41068cf108fd1eb64ab89428f570ce43d4c36d06de2bba3d3c28905c20d9a3d2c95312851926334864903891e8e0cd81ec8f3f1394712479d9a061d2c3dd8ada8f3714043c78eb915c6380c6fc8e0b1c4e38e47258e5d1cde39fc13d8eb31d821db475e8eb106ae39ec7358e591c8e38dc3ccc4e51c411db612e8ed50eda199c314846f0f2f0bfc31383330f1913fe4fc84ff15c91e5622e835c8f2715542b088a50f2328ec517478b904e2b7a317c871077d002e106862f0f2233bc2ae878b00151e4612a800a8abb1d2c66d45019d56123c756420d994614046518ca50aba083456f455d82fe2b6a280cae30c22329212ec50115ca157456e41b98f2206e4307825c8f232b6c12e804103711e3e744843d1d0d1e3679f81dc8f1707340e5454d8a9a148a3c4cae505d6153427041c7838e2b923c3ca09140e064a34cc1f30d311b7e3a686df03151e1622e897307bd1e0e640814b18fd1e06215842480a30144017477f932a29e2017c02f0b911c5656b871f0caa1c543becb710be11dee390872315e11c5638a8ad68ef3153c29147778a862b8a3bac2cf0ee70b9c1614771814e062a394ce371c9a) (q (ReplayFast.packedGroup 6 0x26761ca85d712590d3e2fd838b069d24b649685a89337055409b499980760dc40bf498b85ae21ec01283369313211c769498788f60ca62eb8328930b183c19b46cd88761b324c1cae313ea15e212fcae305ae097a4c0c61908e125fe57182d712fd183e307804115b525fe2df84ca92fb01042fb497b811602a4359497785ae0cfa1eec3dd16360f7a4b6cd510492354a301c1890eca180a4b5c5d70a0509c66218ad918d61ee41384269988609a438d49699a6a351c48147cd8f9a2b821adc5d706b5259e4a981c3128525863ba8e0e929316fc23d834f166e16ca0a3c147027124f645188a9031124ee0c3893581360f52498cae3147615e2496cb5d0b5d24ae3e387c9031109a613481af0f7231b240bc179103517e6417855687eb2b9434282eb102d0cb61968b890bf109761fa892d04b924a617585db0e39249612c8d5b1add2486052818a923b06cc43048f992ae23e248dc177098501ce1da8073077923e635888f884b323c412c447191e211c2131c8f104c518d64788634841f23c4107491783160afc16883ba922325744a545c98ebe0faa1ecc5db012a0f6212ec25d0315033e067804f0b911d6e1de83b905a21d6a487c5b90b7a2302486c5bd0359017e02f80610465242e0cd84ec92130f7c03683d4920f2664441490590ae13fc0c5451d8b5e14742d647c58f8a2b7a3decd030f7a341239bc73715bd240e6ae8d2b0c2d04b6089812d0b1d20c6541880482f305e456f4823904620c45784901887a254c37448ff887a0cda399c73304d523f605184ca91ef156402a835c91e7229427945478a8e2b92289c5610a2628b22a3c5590591150e2a1854715c628f456d48f19afa0a0c6bd41cb839633c467c48eb9c5e0e1c71648e995c61d8443c856b8ad62e4c1df48e785be0f7c06983648e571cac398819291cb265457140c38176030c1dd48e381ae03441dd429395ae061c37c829291b72b6c413872885932b942ea82c8899f2b5c21d803d099d003606d800c91b32b8c3008b850b611f363e68ade918f015422b835c918307e40fa8aee838f2b940e3855905d62d6c27148bf88520b5c02148b799ba11dc56d8d0d1a1e1d2c677826a88a3070c22848b590da22ce0e18602916339ac73684df1ca6187a1fbcadb0ca60fda453c0830561227e02081c4913b078c10543f782120fda103cedf08cd07fe0ff8207057d224e46f89731281210657285d3091e071a41fca8b035518ce3198d3f1a9520ee47d88fd12811f8e5718a85077d1f664568a288fab2b7c54281248f57004400b822305ca113c1ea473398d6310c0d746e387ae1eaa32ecadd07ce0f8c34686e28cb32b8c1988af11516180213ec27d0cb909b613e865884b30964136425584aa34420e5c1cb1a2519763ea865c86af1f54761427586ae39a473e427384e61ccc13a8e008f6b09cc6fe477584e637ea1abc3570fb109ee740827a8ac3158456e42838eea2b7c41f828315ad1dd656d883b15bd0d163e688270bd1011e02383448e3303b442040eb81d61c6239cc0210e711dce3da8ae28e0f258c449411d887a047234cc69915b5014605c805088eb11d43ba46fd90861c842ad46a78f961f3437e468f8d1e2b8233ec7c90d4e159a25fc3150cf90a6e57285d5097d078614d8ae2801b00340f0448786321dca017c04f005d0e3e245838e861f0c3c24387e28da72384383447d88fa0e04167846489131224369425385b2094a3cec79d1a0911de30984769137255c4a34899915a22ac0c44897890e12240c34895879216aa449c6b110f22a5447c4891890a2b9208ec95702391dce2438772911f39fc13d488b80a61722444c5450359047656b80310239195e32b860f066d221656d864d0e51220e3ac82ae91032b944fa888b0bf921fe4b085e490fb2a4c2bb487b8902120c0c3487388ae1092145c957051518ae3158658805f02e4017405780ae2b72434c957128d21863ec8e7b06ad053e0a7872515b104b609681928f67008400f8c8118fe05740a78ad70f722b623c6cae31d6e3af476a86670c4a0bfc3c683330c4e1ecc237485b951e15da1bdce1706f63862420c40110e2180a1bcce1906f2385a41cc557054608e21d6c8a7075920b64d28a26902b255c4a541d995b6076458481d6901f1d940c488ab1281046e08d8ad68e330a6438c47ed81a6062a38dcad718ae1c6a3d2c24f048a2bba39cc2a90e71138627080c709d11d9646e88e103111d8e45588dd12850e3e1c7830585960c143b946cd80620cda1e0c3830bae0f02308c8df12e614d22eec363168a0d82279c8d30f4912c632681c488a3255c4a14437887a257428042119aa21f146a9417f86762cfc19c417b887a255c258417982fe1d8c56d41758132177206dc0b70172061a042cae10afa16642ce80db02f221040428ae30a5610dc308817502ee05ec56f8adb0422209c0928451025e13cc16b84ca8c2316640428ae30a561252279c4f30a122b940c58a03102910de3e58ade86ab10dc5774211950e1d92042c59d0b1a16642be85fb01b605e4420835510720844042450789b6141a042c0850f1108465c9861110b62b84184886114ee234c407873f15ba10ec16c87ed077e1b3456f856d042220b44348ada90c32b74184855510c22b8456f87cb104e17a2430cadb02e614cc01e82891032218443345078a0e) (ReplayFast.packedGroup 6 0x2aa45708d65041e18dc70184e50c76049c0af871b116e270c3e88d7304c61dd47078e25137a18f469f8d331a8e39dc7648e531dd62b8c75b83af01e61f6c6a98d5b1ade09643ab89c71c9a397432186230c56223c32f88471da63b8c237830105fe09bc0ee83330a1e0a1476f8ecf1d7a21845068a9908e21864539861681e72b8c56d8a6d15be20ac41089a10b3a2a1c3e58a7915422a742eb856101e625343e7833103de059c21340f395c62b6c5368adf1342167c2ce803d150e1f2c2eb8561128622b40b381e1085a19bc57187cb0bae150c0798a7d0ace2b7404f81230dce19fc205819314e220d2337c43b0685181e4578aad0cde28ba0b3c7cb15b61d6444c8567013e0f541a3843b1425057e56f87cb105217a2093caa915ca2b8456d816715be2a1c4d087cb15ae1ac441486070ada2b5c3588829060e255c09385f7008210a434083370a86057a557c03b0c6125e66a88d53049225e2556c8af12852aa656d8aa9155a00f42178aaf0a820d0a363c6c7084d2abe5548aad085e2b6c01e85610686150c5728ae3131a28b2556cae115522b6c56f8ad70d6220a41ca85d7155a2b5c2b08ae312762b7c41488ad115624ac2f44aad8a82255c43b841f125904d614e8134955711c43d2861895532b840b38adb007a1584554854108760d0a554cadb007a2b94571898d127628b4457854308760cda540c09d053a1ffa33cca2f128619be2a18a8082cf2b7c56d8ad710521ac44e08957057617dc45688ab128e010408882271256199433785eb02ce060437d8678849b35446a98211049a092426b4a1f9da61db43338ebd1d720ebc50f4aa79aa2354c12682490511017602e81168ecf07d43b3441f883e104453f83371547183c2fb425180ae094254dc87b133d131e2638b5d09812a666f78e0309ca18724ebc9d70bed29ce66e8adb15ba33c43a58a72952f382c53b41659902059463f4a9392a622944a149ad95b600f44d643df86fe06dc1ef4a8d9ae6098a544cedb120a3b72541c943150310f41a14a7f807a27b253ec401145929ee68689c286870d0c19b493b94562e5451348e58a8615044728a2c8447088c49d493586d605223d6c8990f590e6e1cd893494ef38844e34225853a089253ac1a50e550d0e1a18334909b27b4426833694e709ac1cc4007831610541f78077051e001a538c06900fa1fea537c69b114a254c4a143558f520d52536c45d0696251c21e8a1286ab0d54509430386d60c0a534c1950a05142e2858edc94cf0e6469a4a65812a1b9a531c3990c2d29861bf8a5f857e105252ec08b046d296e76783331dbe0a14287425d9cca399c1fd825c925f143c199425d925e097252cce21138e391a3ccc799138d295e1978a78926321e44984a5585be0dac1b2441587be0f6c16f8414949335bc12c4a4587be24243c74a2585ca0f52511c03b06e20cea50fcee308de1e5a50ec2e50585286e4c687909433104c19b4a178eae271a509c33f16120cf230ac61508e1284632f88470e4f1c9c322430d890621ec18689b68a171424285818a941b392472c83891cd51d9e13f81d2897f013c05c84be8ea31d443b382ae8d0f08743434a0b8c5a1992232c465030d00ae018802a941302743ff4a07904e2b7a500c953114a252a4ffca93151a2bc24fec1890d7f1afc33e49fb90f228ec54a83be93df268455188248c3b186c30e486d90da204a4f6c42f066d27ae3ff8ad888d72b7c54a846a93d335441268d5293cf2b843e585e893cb194c38f813c8daf0e5421786d6854b0e5415249e38fee2bc24efc2430dcd276e1f5813c93b32a7c57846af931a1aba47cc55515b921de3e685e882bf2b8c54a887702be23e24ebc11105751d5e7018def09ca1d5a4eac9570bed274e32f884713a525e6126818a82bf057c2bc4831919a20c23ccce031bf2382c3cc457592f215d24e9ced31d7a081e7718ecf040e1e5a079cae301e603dc3af877293072b8c43b8982939b22644dcc9731295269e09789b9057523c61f7818a91d727f45008af09137193c2fb4465852e1192313c627066516de2db85bb15dd1e36464897311351c6e621871a87570eac3c6476d87561db2106c8eb075608323cdc3ab11d61e6a3d7c9a718861eba322c3ab0c891876475861c8373310c4d381b88c7b23ac31e435991d60d62130cc4304c1095e47589a7188623c412b4279988609e230acc43134e18523efcc43134e1f7a23fcc43134e11fa0d7cc43035d0e664d383988017269c0058d271a79085647589a7188623c410a42ff87560bfa199c3ab0665271e4758e36938b269c69249c3934e348a4dec8eb1c7125f632d897d067d196e4b1865b0bed16ce414853d137a04f22d5c5b3166e16aa4bec43d12f927064ab8942937f024409b49bd8c1e26e621e83368bc705dc2f149b78066033a093c82912ae049a06ecae30b6e16cc06e84ca8f2f0eac3148796894305e43008b95094126d651e8a288c9719a432549b38a8628a24d8c19109d926be5a58334858b062c14482c5067926b62a081d08143028435949ab81ae26a6054818a8fbb116427a418d831a05cc2f146318a820cd2268c9a71a4a18c20ffcd4d09a107f60fe81ff036d04be15d8b6d056104ae097812a824f1f7429e85f70222049a343c1770d0d269e68c87cd1a351f4669f8d4b0fa1267e2df838b0b55)))) (q (q (ReplayFast.packedGroup 6 0x392a12ac2551389072e0e589c484c735d413144c79a1e270a262c7cd0bd112864f28ad688e3226c56b444581d21c62218c01f0e71107e41e8696881b120c34340e38bde038a015c0b900550f3e2508ae2825f04bc56b432d865a2b921a5c5430a250d0e37e8ad8847f015c11f42db80ae2b54335422b80ae08aa0a3c07d1355051642383aa806f00dc0a281f7009201aa075c44508e103761ce84ca819f18ac3cd4041898e2b8a003cadf15ba152c2af8b0f15ca0b6c4d0898d15c626942478ae100822a4c067800715b61584075839d068606642a1834b0742038c06e8147008216ec003414795b202f422b814686972b9416d89a115ba2b6c57080411526033c247898d000e2c3c0758b55073a0664571868715c6123c1a5821f06510d2e247873b143a061a075c7c90d7e0f3c0754343927a28aa075c0e701d5012e56c81450095049e6408c7f024e057216dc5610082146a075c0eb0d7e027c56c84570269067e4758edc82cf2b5c4b181c90c9e24aa067c04115c22b94003856115ba2c3c56d88a515be2b5c4b188290d62072429e865b0c9e033c4d1892b0bd1033e4148a1b15c620b4549886d099624ac0cf87170d7e027c56c81670d6a115c067852f026e19b41d0887b02aa1a1c0c5818705870b6c16141578552085a088c2830bd1010656d8ae50222263457185410862010401e834312b210bc4a1404188622b742a5855f161e2b6c0888ae513422b7c4c68ae3091e2b840038ad713822b5c41486b10a820c1c145834b06da16cc4ab81c9083e252c02089730686181c56c840d027216ac0ab85b688632b745878adb02222b9456f898d15c615044d189a515c2001c45784c5007a29fc25c8343069625644568899086224ac0758ad90d2219da262cadb02222b944d08ae1091e26345718adf15ae20a443b84c515be2b5c2a086b1105224e420f899e898b2b5c56f8829098a1f242f44313862626da2f3c7df08e1044656d8111007a179c21783430a86158451645e795b6044401e85e70ac219e22f3cadb007a2b7458788af14da179c56c829d0245179e572800715b625cc4a3843d0bcd04462b08111144d0a2e3388ad682232b7c14581108a17142c76d469792ca21f2336cad9029e26fa145cad715c220a43588ae515b624e42fb80410852179a088cad715c2001c4e0878d05162b7c4b888ad11562b5c4ab8adb1052072429e892b0082044411386650cda207c099860887430e8434b4699846601a411d4697856621ec3434677813e1ffa338c97d0675096669f8968837306e412c41c983922b5a337cae3147621e41df46558b7e0a442d546198ce2213a303c4211431179e2b08a2703ae22bc19b45bb92e628022cccd511aa6103c4f1450f911e13567648ae515c63adc1d78a1089a3197c39344cb927a21b40c4439987321352262c9a50f59111669587de886325cc4a3442d92ae27320d6c8471d7a3b4c7678ee31dbe11bc0d641d78a861504289898d15c507560eb8b0303a907360e689c286ab22dc4e143519c46271a0b2c4710fbe18640b287a486672d5c38342879902055463f424f85fe3af452d874083df320463f8a7502b906b6180828505fe143c137833303b9001e003855915b904862228aee81b32b8c2658b290989001e57280d9000e04840f78adb072a22942b08add14362b8c587828714de093c24789a10359093e2b0851a835b287434b40e38a7e16ec2188281035902ae241887b0e761a6a003cae5049e26945708adb15be03640f781211342123c4c68add0bae02ac57185611456150c00387cd0651001e56d8287089e17bc1ca80e30bd20a0c0034287889e175c1a8839b02cd001e587854b0bae239c56d86990dc20064538800703061052127c0d90ac2146a0b3c31d02ce1cea0c1c1f507dd02ae2f7839501c622bc49e819f0cfa152c587809f14de1fec3d58187043a06543738233015606da090c1ef01b22b9456f8adb15ae258c3588ae11052093c4d183950a7a17dc32a864f073a24ac2b385eb013e048415181330de62b6422985d70816179c361867715ba0a1c428860903061d0c0aa814f03162c3c297424f81b2158428d4245873a146a112c395125907be54980d882eb089456c415f80fe05d2093c0050e55036656d8aa9024e057c06c416790f61a1a0afc42f007a15841a188e481b32b6c093803d15522b944d0856101b222bc51785431505036656f8aa915c21f2c06c85e881e72a0456c40d99bde33743f081cb138a34ac69b8adf15c2359470184e501e639dc56d8127007a34fc72988290e3622dc4e187d11ae6098c3ba8e0f1c4a26f406c843b0685048e5048ad881b337bc66e87e1039613444e28d370c66083c31b8e0309ca18ec31e88b7138634cc6a38ec915ca2b6c775854101b215145718eb7075e2b74539855f0c2e240c6b782590eae271c7268e5d0c86188c315888f0cbe211c7698ee308de0c0417f87410666143c1428edf1d9e3af44308a0d153211c430c8245049e0d52079cadf15522b843e585e915522b944d08adb024e00f42b0860715c22b7c415882115522b944d0857d0b3a166456d8127007a1f2c2eb8a8714f2158453680f30a820cec1a1884d068e2564456871d12120f544a38ad90512027c4b7817d04320cbc2618a3314f903ce6f78cdd0fc2072c26889c51a5634dc3198ae515be) (q (ReplayFast.packedGroup 6 0x372235c5f30ba21c9a193c47b0aae2b7c3e387c90db617ec35342ab919226e20a7c8fd098504b63a482bc82472b7c41385e8817f0d8405f835c823f0bb41ae40ff8546240a023cae3024628f42428ae5091e0aac56c805515c62b7c54a8761104e0efc438811f0f8e1f244958199053a0f2404b80ff15be2b8c54a88e905562b6402a81550a6622644e689eb026e011c56b814f0b6503fe2c287b101fe04b208fcae315be2a542478761090a2b94474849309220aac56c8055104e05542aa846b024a1ac41938ad70a6612e406d836b0ade0a8c08f412d95ae27344f5412395c628f409682ab15b201545718adf0ec2209c25087cd0f920a740918555131a2b9416487d3033621f417086868247163c29b86b90f62048c56b4537853a01542aa8ae505360b243e9819b10fa0b8403480a90a6d1a1e03489c28cff063c4724537831608240f844a195be20ca096cae3147a12841558ad900aa2b8c56f8a950ec205541df8871025a19fc3e387c912560a7429b87b102462b5a33fcadf104e17a229bc89913821a1c4a1412d95c62b7c54a8761077e21c4362842705562b6402a88270aaa17ec424812d024a0a7449581990f622b5c29b89c689432b8c51e82ab15c62b7c54a8761104e0efc43888ef11da11ac49588f103ca2b5a155cae312d21d744118ae3147a234446488d715be209c2eb84c515c62a544b4848515ca23a43b082ab091e05541df842711de1284235841d125606641e4809b0dce19fc53887c50512044c29984b8904728f456f8827090a2b945718761091e2a5421388230aad25a62a88ae3131a2b8c51e896915be209c3ae8ae3152a15443b084270aae208e4f989f110862114411496995be209c3ae8ae3152a1d844688557109e210c4228ae3147a2e3c5718551084e15dc198896f115a06c23aecae315be1d8441385fb12d2123c242849109260aac572842515ae1ac42358a3d0eb925a61ca8adf104e1a9c2f4432782260c9a3aecae3152a1d841df875d10e225a4326892a8727014c0c3431787260c5a4edc09b10f926961b589a48a4f149c1b784b8884b113c1ca8424939b117422b81b0938f10bc1598716938b063c0c549c38d0607c24dfc051030d26f64648964936f209c3b0858e8ebb2b8c3ae89f7084d26ae14f85ce89bb015426e49a585be0d9a4bec29d0a6d0c9e57186b70b62260c19343d78f520f5c19f4971825a16c24b4cad7105e276a474cae3149a23a24b3c44f00aa027414e854902811abe44c86ae8bb317643ee4823856a208a3edcad90cda1f6a485c5db05d6242a27dc18700a60b7227bc201031511a6026836086d313ec27b8aee82ab0c242aa846915b2015422d836915be209c4b387cd12d62cb40c785d711e2027409b8ad7107201d44ab818b02aa14f24b3cadf104e17a2234c46915be209c2f484c50f96261a36dc3ad0362259c38586d488d311a45b08adf05b2209c5718a950ec217a42a887c90f8e17ec2ab8843108a22640d8896f131a2b8c40e89f30db520c612087a888d32b7c16c8469091e11ec5718a950ec228f41df44698aaa2b7c16c855108d22d0429144258df210bc212446995c628f454a87610ad50dde3e58830837b0a7416e411f95b211a404482bd0552062c0de837700ca047a4b2c9730a6924364b985e903621f1c44c40a7853227f2045c08b014e07aa481c19d04151da63b488f98aba29ea478cad900aa0a7409148eb948e2bc2472c201025122de2e583d6916b2b8c3ae89f70b810d8e44c894a819302ec06483628db72b8c36d8a4b15c61b6c54783be828b392475b8a0d1cb22184738888f04da05123c4cae50ba61e222e7c5cf0fb9226e02b80550ac921f62ea819b046521ce2ea890a8fa717543e9484f904e24ac2f448498a6610223b4c4770ed2131a3d5c0230f55055e56c808902ad0fd657285d307e90da605d80c906d1076e0ed8ae489e302ec064835e83b7064427881da82472b6422d8122835b394c506862310c209ec0d6482393e227cc4a3896f12ea0cc441188488f57033420a46cb809a0dc42ee44a195ae20bc36584a10d6d05d656c80550bae05d404e87ab0a91212652585768d53014c354483d889e109241ac7cb104e17a2416ca3b131a28c23ffc8290bd11fde6ad82628fbf123c5134251941609423edc155031511c656b896308e11eb644784df1cdd1e9600d8019003a1b823cdce250a951d6e0f981d88eaf23145174317862e2872238c47103851d4618886d684df380c2728a9683bb09bc0ee4743914a28aa3a0c2151cd51ce6414881e8e571ac456b47278f9a1f2c2d4471b850223c20dccd3f03711c66735827a8e2f02f443947078f6a383a03cc21f00f11bf6140890c8de7152443946c384da19e2287c62b0a1d1a6e2eb8848800f23e400342778bae0874534426784ce09da34bc7f50ad91a1e4808ad68cf309ec26a439b8bae0e6a33bcc810e5631fa327cad712c6193c0e44671835e09aa335ce25099510e6640843918fd001e003855915b9196e72f8e6e8c7b02444f5440f92e6251a15bcd511aa6103c3fb82b6852b0e3c14a81868c6f10ec3ad43f58026003c1fa400d8026005400640ef914203bc45a4635934a1f1c3a842738c6a09ca107c20f04e5181e31a863685ff083c31b426f85fe09ba133c2ff04cd152e4de863c8a2726f472644cb937a) (ReplayFast.packedGroup 6 0x19fc56e46fd8ffe2b8235fc309109110fe21f86fc8b53232c4364391919a27ba1a9c3530b510c7e4068ae080f30e4403c411f88ba047a18ec31d0e5d014618f805081df233c35f40e981d203ba202c4051cc90f7e2148692824304841ef49f7803a006427b49f38046007c27b49e5807a07424f1c2a304651b3e36784890e2525d62068ae2801325d4529800890170a0440549cd8d0607524e3c2bf07b9127e24f8a56937300ec4dc49c595c222b445589c512562b7a4e2cae115ae1ffc56f46c995c6263c54286c88d873adc361484f95c2213a4dfc84f15c126e61b886d092fb0a241b246c39ca6188c0d986c2924307b4016892086cb0d94587836692ef22bc424496995c2213a30cc47b0e11081e5718eb7040d08ae30486190455255607d8908926301f4036823492370b5406c491185b20ed2202ce6707f61012103cebd040d242656c83eb03261af42b1420795ca3b241d7820692072b6c41b872891ef2b6422b80550fdd22de215807f076922a60c586830412077a449c8a90db92156299817e909b23242dd45e395c220a449585e88b3b1674572430b86d60cf419a88af0616150c3f185e2902f0e8c0f6804d138900b60f6802d041520362ab8b8309f11f8e4268a2a8fab0fa41dc478b833a082a3bfca3d007a2b6a3bbc55900aa0d7c47b453588ba113c29a476b87e201ca38ac5d1116d197656f87cb15be1d8441387d480f301fc03c463d8a5625da2f1cae50d0a167617085468b1b397c321862b0cbe18940ee862708de15f67718ed3108e223c2b6c3891cdd0f5600b8011052e175c1ea44f1949e1dda275c3f1150a16aa09ec13d056217c4041843d076913a61b88aae89b321bc409448995ae257438a400d801a2b6c5708adf104e279a232cadd15ca153c0cd82dd053613840f680a910a90556572815503150f1635c8a48814b063c0f680a50d65079e10481e68517020c3c5856c8487020c1da422191a60b54275400d801a2b7a0cbc4b9051505261b582df078a251421e814882af0f9416f878481b701c43b540bb8102046a006cadd0cba16742be800d11a62b843e581570bd1003600680bb0cba16742c685ed0be617ec06d85fb115e25020abc533007a1fcc088c68d0c6d036e57087cb0a6a251c21e8533007a0ce41b7883502221a1c3528095010b0fbc3fd400d96c217ec2f985ed0b3e119426c865d0b1a237c06d8ae50aaa0b6457087cb001a0b6457087cb11260b5c5108a15106a044440b87e2801b2b6400680850bc6065c2448ae309d205e45428221089a055c3bf422195b2015431e400d95b200343d5415794d61804406824306d1036e57087cb100a0b5c57140bb8aaa197426c846508ba02ec4b98ad900aa13c406d8ae10f9602ec1108805081a2b8a06dc0db02ad1eae2a989be82af2b6414e81568f2f063c4e142218b3e197405d8ae512e62b6402a845d0aaa0fd448182208c7b0a7431e40bb88ba197426c859d0b1a167c2f685f30f2e1554184803d0a66117457080bb0f561b2c14188270fe61f9c343868303f20fbc20a479795b211942ce858d0b3e1e5c00680850aa6057a481c00d0aa502ee06680bb0f091eae2aa8ae10f9617ac42d82a30f5623f40c58a7114c923f60f989028cbb2b843e58ad70ffd136626c843d0b3a15f42f68add0aaa0c2432e84d915ba10f4232859d0afa17b42f988fd076a01cc1de807f010a07f40c380530aaa0e8a32ecad712ae25741de8a130d960dbc32e48fd8612240226cc4d915c21f2c56e88d30b3a15f42f685f312121cfc0fe88fc92132b8456b87fe9207063c0f648fd95ba155430682a303da216c0c782be89b32b843e588fd0bf6250c26c88a50a2123f656b87fe8cbb2b7432e82be8133246c571400d81320032477c3b5066e020c55148ed831e106a0afc0db005e057c0c348e980e60352232cb6105961192472c2a30d15119600b8011002a1192402ca85100910c6218824304962bba32ec18f0cb9201646f880490b72b742aa84a082570494095819290b32b742aa805512f9133e14188271052133c56d41e38ac2078c1ae835f96960d7a426cb971451208e16582f114391f9603b806707b512d645287b1128a2b5c04084b48f8b21641db476b80fa21643b547698c262b746788cf90ed11ec645287e48f2f007c00c8093057e0f6a15dcad70d62255c15d476b80fa01c41db476785061f342f4475d8daa06222f1c1970bc51d2617589088e0b24c457146db95b62b5c01e806f0d491ae6134861319f229ec12c46878ece2b6a326c4fd11b1162e771856f88de1e5a2b3c7c90acd14de51e8a28833f067c76d413595b2025c09a41d583aa2b6a27bcd031a0a2b743b584f68a07063c28141eb810e023c0f544eb870e0f9439f44c3857e1cfa250c1f7009a0e8a235c95510b5011e1848046864f17542d6415587960b842754123875a2442023c12302aa2b5c56f87c7064e048c56f87cb0f9a011c2fd899c864f255c382864d125622ac228415591e2048c3e6804708f605542aa832711ae0e5456f88270f8e1f2423585270a5612e4291889906da0dc41b585f30bda162c426855700620a8c14b8195083511ae4a983ad12850c9e09187cd008e11ec0aa8adf104e1f2423586a70bf617b419385270a5612e4486855706da0dc41b582a30bae106c0c78289012a29c411c40dd8532))) (q (ReplayFast.packedGroup 6 0x1cc03e8571047101f603e80710775086e227821a960b070c4a54ad185ca0c641ae489795a22b7225dc4b3097627b236bc3070dad13b62d78b610b590ae634a82b885d3153c44b82e909d91d6e4b682110006291a043cadb010e1d6a581cad1148d2c06365818a948f175c52345cf8abe173a566c09500d208e2523c38314bd262e5688adc814b262c56d4029814a2b72013c029004d180e1ea86948593223430140c795ba2b9414d82c9018e064231cc6391c06383a522c0550aaa0d7212cca4518ae09a41aa8a7304b128960c38297144929163e68adf0df90f5622d809d05ca0f52135c26904d527d652284ec90eb066c56644a98bde17d45774435895212bc0ea43ff81020ffc21a83ba90132b740cd8808902b2b8c43a89f50ebd043656d8073076a1a0c08681d28e6b232440a404f95ba013c523829d013a1cd2579ccf914f527560e187d48ebf1d7c571425984b229246b24943836e1cfa46bc8ad088121062fd82a4862b0c54366402394521f8c42040218042008c579430391ae0e544a1411980460074181406f8232136c03749ab8bea26aa1b4caef05ee27e41b48ae49323275456b456b8ad62b8a317cae3132218ba443c5fb0d2a0a922ffcae50bfa2e5c2ff43f595ca15641fa486b910e21ac3014aff92be2b0257ecac1128e238444c4afb914a2b02565c8af13310f6e51d8aca80d301a403e83da804f009c1ae43dd88920f8c1ee4af987921afa4e3c37f138d2bde178836495eb113c4d24af3889e25f2576c2cb0dd12bae4ab8ae98d621bba097c3eb025d007e04a801e95cf06c44ab88ad0386251a360c8a50d82251256ac8a514352b4e51e8a2c905b22944164303857e0b44181455b8ab6158c04f89e2956b22bc184893a9043208455a469d85ca1a72568c18f03e62a02565c77f0a862b2a0c8c19b005a1f4c43e80690321262e01d81f703a52076571898d147a1d844da8a2d0fb216c444c89cf1256241a2bcce030f6a383c31c879f06b2132c72e86430c56197c737888f108e3b4c771846f0602099c49782851dbe3b3c75e88611cd6262c72c43cf879e20742bc854303a104be414812e959b2b3456e4acf905e207a566c55904152b2e4d78ac4959317541a94a6d858e0b0a4d9c189075a29b23d3c48f0a2a26ca234c2890ab211a43d34ac78ba213d62af84f48c5b18b411f433d86d60cf2562c5430efe0cda561ca270ac2082a3afc57916fa17022f0c75f0ff217824c5cdf713152b064a28b91128526b63b087b6847b25744d6406795ba2a04341806700ea08f2185c2d106152afe4528a3b0fc52af61448aa4837334ac0dc40db847a15cc06d4abb846608ec03486828db31b64558413d8c1e04f2552c2d1142515d6552884514a615d22e4cae3152a260c2e484268f171e2c441489d8ac222724c5c26f1c8d018e16b8b5d1316018c02d83b489570b5c2554a61889e29824bec30712f9248649086b2824f25b4093499b92da135c108412f8d5604ba024cad90092266a541ca43150502860c780a0957310ec01e8680956f07f440b408f8a5615542914087811e021c54046d3867e10f436946b9919a1ae2369c33b0c1e12e42f844a785ae129a18bc2cf062d1a8e35186d2956b210c40f460d85461832559c2d905ae15e2558c8ad03891536242854c955f05e424a4aad8a660c244cc43a795c20e9a36fc5bf0dbd1f5604087d495530b5c2744aa18ec216124b5c19512d52a5e04a87fa951f34fc6a349a393d2268a50ecadf15c2167c2d28add0d7e0d1456d458b9da619842c5433d85a20cf2103ced3040d06f656e804f037926b61d689448eab21ec0c38297059a2872395c1790eaa26b20cbc4b90e56065a4d1c211000625b40c545a9934616a2541c8a50fc52a0656e81ed161e04a2503c7e3115622b44df452595c21f3450385e8846b019c03a823480df01bc29286d094eb1f343e582b8832324840c8818a94df2b6c5718761147a28444b8454d8a661532536c76510191536184854c94d706741574a698aa61022532c3f111b10e161c2818694b714cc01e84da8fb732043ed8c7e94af3b244e88eca949f15842504a4795ba0a74027852e94330e2c2fd84ea94232b8c3b08a3d0d89282e2df8473064d08de04f82368f4f1e9c0c54867808e1afc56d46458852219a287ceb71cbe190c2b6850e8afb391c72f86430c56197c2be86449413019c37349fd826218124f7c861134f0e24735498585460c7a48dcae303160f2c48d490b95b2175c04e829d081604dc3f2818a91fb1f2c41486b491e7176c11144c1808e2b6a066c0cd01ae13020f8c29d00aa07c205dcad7055202ec0c548cf8d4604ba3d1cadd0a9e1e8a466c60f0561232e2eb841490db2b6c0be81f303a9007e00f8019070e0afc3fd478385b20cda33bc0fb01ee1e0c33b8ad8909323cc18d88d30926124437c85a3001a14d43c041eb86122612045c08b03d6130212ac2551a06072c3f08cdd19b62ccc68242278c1e089a114cad7007e08a2232c5d708c90f5e18483d6877f2b8c3fa83bf152a2b7a2d9c5b315ad205e40b8adc8ebb0eb43ae4425860e10923edc7250fb513ee27d8adc885b232421646b9934e2b5a23fc47f0d710f1623f83c48b7723242dd41bd837a2b72250c4a115b920d647e8adc901b264426c47ff8ab2242a397c83515c1149e18485268cff) (q (ReplayFast.packedGroup 6 0x223c2b84a0985ae0d02261c621098639c413d826d0ae127de6b28add15b61d2c0e68a67151e20321dbc3bd0e7e0edc56b8083087a20a42fb43e1857e0dfc1f049f195b614b4436407580ea28224f3c7b309ed233e41488ce80d707dc026806a923b24741ab49c590522ba2047c47b011d08e614482390f51227e03c8277030d1b7e56d852d10da1b7a231cae30b7e10a4231400f801e1a540b8412f825e2b5a3d6cdf908f1130e261813884a723d445e825289cf2b942718b5f09cd1d267298a0c8e6f174c3a4454b816e152a31ec42f1389132e3388a62827f132c05bce031c15012e56c84570095025e56c809700aa0aa405b813e8b9b14ac31e817f087a2a8a282c683102d1346456889e86770dac39b4239812a17341258238839f091c28281ce841b18ac10684d11ca61eb442342d386d60b4c19d436786da11241b349e595c61d845488a4b0ad5097e0bc876115c616fc12f44c78f9a0a8c27c426984d2131c678826a901b34ac4068d3f14c5030e47180c309c5276e02c887c93ab0fc454285ae8ba3172c2e887a8938b00e4368493f927e2b724dbc27d135721841ab499b95b231ac3dc8278929729ec2ae81ae86af0d5c50f83aa803b113c00e82df138d24fe1f483e5156d249e531855d0c25248e1838af4913710ec55e482f8ac2155451643f383ee07cc53043ed8d060fb41f988c08f1f2b6c526878e83cb20bc0f244dd89ba226a486c9b715b522c658689be91471ebc3e841ab8356249c4918192912318740a2486b8bf606c23c7c65113350bbe4bf814f0f1d071e28586610c4a0774313846f1dc63b4c764847305dd01860e38ae480bb018402e41af835e131c678867090cb185c3d786330fa22242431cb0315b91e2e4c9878a84c31ef413044cb9c4e132a289ce270a25152e713854a8f6b389428946398f6a18e2411c7b51c211dd63ba863884c73574131480d9aba292212ac2551a71002e12a800a8397072c69b47af839634e230bc1cb0015184e3d7861688ef1ebc69a426984d211da23fc2690c2506be0d7847685d303bc48640b990d6062200ac01505d1013e05c804e8323064456e41b988fe06e23c4c0151045021e0438adc8ed30e1c4ea408f8612023a3aac2f10ea91d764328adc8ea31e2456e4085860e0212022c045130d1cf62af89aa8d3b28ec562401f91be007a2d4ca9110c5164e2c98ae087a30f4456b411985be046211ec8a30b5103b64b987651295039e0738c5704d21da46b280e718ae09a430981cb01d9054e3b289648247228446e880c81cf1c5c6f780e71aca03b4678825481db1a7445840e78ea207344148769035e31ac09180e7074e155c3e3870d0e2208f449f875d02a603b439e41238ed206bc63583a70f9220a42ab87c70e22048a3a8cc6d035e1da2076c5fb0ea1039e07380ed109d269e34183a293372b6c4138aa085f7253c17d47e5839a33c412a87e4841f33c412a81cd0d3a359410787e51519086e183821a9163083c3f28a8c91232a341074887914a28a23f2cd390fa11ef60d786128ef312143bc47179aca0bfc38b8cf104a9071e0cd81c68f4327a44fb87bd13351cde16984b88e2f002c3198d2b1a6d1a760058d390c650e061c0869c8e132264518409395b2024c3f28136806b00d40c5462f8b4a276c342461b850617a22f3c1950251169e46081d48b3f25745604593904e279a2c5cad908ae04d22c3c40d0e7513d6184808e89831c24260446395c60b5c1c588e885430a8423184f48a1b24f439e413595b2015409a44d7946e1432143c7b3050e135c0f4453b87ca214a261c6211161006e571801b02fa01040a38a5c80df01bc0be81d088070a0c0bc87a113c90f0615184f886ab0e0c26143519ca606ca01fc03f007a161215ecae3152a18ba093c9810bce1cdc09341399c7e18844d34045801a0f0201ac035008a04e2009c017001e004c1e4888683eb13b400684850b6906b61a88e030c3505963cc89f0810b10bc38b402f8f9a2b8456f80850b4a00bc2a88adc810b2b6c41385e8805f167c2d2802f12ee2b72017c9c515c62b7c3e6880511222b5c45780850c0600bc56e4085938a2b8c4488adf0f9a20142c3859f15ae110c10e821f0b4e164c2d288af15ba0214457869c810b061c02981650a762b743e6869103ae173c29782bd041617740fa822f010a0a220b2cd2b1a7e224462b826908062b8456f88ab115a213c3e6859f114a29cc30b8add0e9633c463589c515c60ebc75b8e771c06184c0e5800b1a6e18cc6b28def05fe139431d825906aa1f44546858b0a96285c28988051ca63974321862b0c46223c42386610b0e2b5c221803d19ba3bac02985e90d221fcc2e781f902ca2a640d688751d9127c654c81ac938b224456b88af114a2ae2444c29f0b9d110e2218281111122465708adf105221da404cadd00aa156440445478ab2086a201c40315b622bc4e285a50b4e2b7418e889085cf2b94173854691231a7434a4403915622b44278ade835327c40d443fd88060ff446042f595ae1aac17a478980aa0c8a3bec8910f110f463be83d093cb279456d4b0f80f20f22586cadb149a19442c24b0b94a228d4518458b9c06162a3e2c5a10b021f12584c5610a9e24ea0efcadb147a077a583c48515911e7e70184e50c75162e3da8e0f0f3d15c6423858a840f3b2432f82068777) (ReplayFast.packedGroup 6 0x15c3e387c902762b6422b831300c600044958101144e0b940f1414d8ede0a2209dc19511322b0a085c6fd01ea02fc3e587c90f8e1f34151882900ae2b8c00d842d0265035607a80bf15ca1bf43e382a31052015c26b813b01aa2b4c29b8a3d0ec22a540b7810112560a644468871057a272409989cb10861c2c380810b122503565718541060e0a8c4148057085204f416b85bf0dee094c06a830d15b104ee3e587c90f8e1f3400d88990a6d042e48a8919021504ce2068541060e20a456c83130742018c24082cd08be0b0c1298a23032e0d1c0c5818f0415018e56c85490b16061a00dc42907160c1c571801b1626150409e86931536018c0ad40f5817e1bf457287c90f8e2b6c07a848f131a0e745cb81011456150c521830708c610b407e81010262060439a40f595b61bf43e487c70a1a03d2098c829026208ac0998aea8263255c55b410b892e27fc39687c281eb2b6c57286fd09ae02fc183882900ae0e2c21480f507ee22143948ad30a6e28f411f892b0c1e05bc09d8151029a2434339833d02620e5c11586f70e161c0410083bd05ae042c16d865682171b44574828881eb2b6c37e80bf060e1f243e3882915c603d40858199020203f45138a7902de10b45718ad907f2120424187e910f5042e37e87c90f8e24ac216800115c616fc16b842915b60a8c02b8ad908ae042c56d88ab14f1042e32b825301aa120c2a482b081eb2b8c16b80bf08521bf41c58adb060e2b944148aa101060ecc05f838b15c610a4550808305ae0c1c414841f0dee03d419b810b0d71107e00082a300ae09da1d9c92b033204043f18a790766118c031810b10f6056c35c43bd84021d8445a875f0f821adc0d188a88403069410087c085b7150c1a5841f092e244c54f85dd15e20dcc43f42b194c2085a129cad908ae23dc33680bd0b6505de2e885ac82b71bdc2c540f595b62b942a18a06817f2b9437e87c90f8e055444c87e31582150c21e8957017e03d4247898d073a12544bf8ae3033205dc25684af05220ac207ac0bf0dfa05542728e031aca287c3de8cf119f2252c4518a8d1bde25843e387c911322b044ab8e3f0cd621943cf879b087a39dc7648ae51dd61f2c78a82a300ae289c2b0820b031e056c29b83af19ba19c44fb8a171c8e163475b82d7155216fc1c180f482b70a8c02b87c70f9222645138561041606540c780ff15c60b5c55485bf02b6066414882bf0779056e3e387c911322b0457287cd00ae203c495870b111a0b2456c82db0ce611b4129800502b6062c2ff80910bbe01d423042b189d20ef207ac2bf077902fe37e87c70f92226457287e30f961f3456d8a3d15c602fc2478328817f27f437e8ae50f8e1f2444c87e315b628f475c8cf1143e336c338815509ca380c6b287bd19f2252c4518a8d1bde258456089571c7e19ac432879f0f36254421e854315fe39dc7648eeb0f963c5469f8829144e05bc07a819901fa02fc421819f15ea2c5205fcae30b7e0fe42ca887b1542199404185f1017e0ac207ac7c70f922264513816f15ca1f8c56d8a3d1d7233c450f8cdb0ce213947018d650f7a33e44a588a3151a37bc4b0866b10ca1e7c3cd8ac11cee3b2477587cb1e2a34fc407892b0e160b2416d86730cea11b442882530c1203d407d879d06fa299c58a49fd90521bf43e387c911321f2c57287e315b628f457185bf15450fe61fc8495045605e44fe4b158b1a351c72387a1142d2c4e57185bf0a820b5c214875715d20c1c0a7828905de00ec1a040d981ae0362588c8c503912c0e18d8408922329dc28947ed951606aa2d5c75f07e224422cbc90f0b5516264ae85888b0f162c2c34589914a03b20edca3b080228a205fc133045500d656c8561113a02fc1b0818f00690556452859e81a7076c0aa404388520b5c5748757117e1fb4509401b88522b8c5aa875715422ba416b854108c60f7c50980430b2e162443d80d300b2006c0c548a7914e05ea57acd2b1a65098e69f8d47157a098a09ec38b08520b5c2df8ab9027a1a02574c2d70b7e01ca557ca170af916d62eb85b48de710a418386f289d32b8c2a085bf05ae13a403982ee8ccb10ec03f8aa08be3041c33285f1010605ea302c70714b90fe6084810307f218142a18aae8f4324943d0880c958b37dc09f430d89021034386830d0fd315242c541b595c612540da87e887f3042408183f886232b8c23d852b0622118a524ca671491199608386648b2304240818590943f31b43868c6a8a7b10bc29e48cd807a23324e2ce031bf21e642a58e0b0a2639743218623143d018657285db00c11d160cd85590415114e56c809d0a5e0124485431789020c5a13bcad908a609dc2a48744840f211c103422781fa089a09fc823027d247e4b189c48bcb247c2f2485d8cbe21723fbcd3f1a8e1fdc13187a1157b34ac531457d9c7e15f2530c957105229840e44ab7820e040c4e249b7807a183c4c842278206089a425cac1128a1174385884a93570d444db40998906026245cca171cde0d4444789aa8ccb040c158462d8c5a19923abc2d70b7e0ef2128c8b90ead089e12882268eef0bac22d87769327264c4414aa390ee0d6a550c2d70b7e0ed253cc52b09e228a2539c8d314f100d63f7803494c3052c5754a5d89ca19aa42ec85d0add29266a3880c94633b2c3da8e5d071219047378a1f8c56))))) (q (q (q (ReplayFast.packedGroup 6 0x22942ba8ac112b6253c585831f01fe210c06786c115e217f4545883b0e260c4e3fe883e818b2b5c215838b03ea2b9402b85550636031456b838b0aaa10ac0fa8ae500ae053418940c5907a0c4c06080c5131e090c56d88270ec21cbc1a7889504b622c2189c31b089e20f40098ad10df10be649581890d221e2a0fac1f5114a28ec2ea834714510b0e0fb8a47089214d448782f906b507d61898b07150a12140cd85d500ae07d402b861115b20a7443a41f5808a1df41c187ff131a07d44fc85bd0b7223643b08adb05d615641ee82c286fb209c4d64347891e26541a9433395b6209c3b08125059d04ae46c86c502550c4e02b83070a8d0c3602b856104150b6e2ac8242859f2b8c56d8a3d0ec228444b842c390ea0e8c0fc86a0857b2b6c66d874f099503a62eb8001038603a4176849b04460ccc4ba42b18386280214cc4f3109225da06ec64f01ba20a42eb816d044a1f2c40f40dd914a037213bc4a1138d04be76d8edd025e0df2131c42b0df20c6c41e425387322032097ca03140a04ba121c5d707e60e8a11fcad908ae0a7411f41418122050211fc587006906b60d68e46847b1f343e5899e81972314065422b9142237426c422780ae07ec1d1420180f21eaa0f1c24b0dcd071e69f8a48835711dc2ae8a66832f0c1c1b8863c83030c741d0417f8f7a228c079874b15b6336c23b87f682df0b643af416d8f9a17aa0b3c90f1182172c2d7415b8d6226da06ec0dd08a1054625f8b0e829b1f2c402414b8ffa06aa09ec797031504ce05f831e82170e0c00b84810f1103ce533826281bb1f1c39c40d5863617ec30c40cf82da276205fc01b0612155437e87cb0f9a0a8c02b85d70bba1b2c1c184ed06d60db41b785b90b7a02ac20d8aef031e062c04a89de815717cc2ec40639a8e1e8200dc01b0546015c43a401b8dfa006c3e387c9017e1f34414805700c6037437b870b02961f1c3e4893d15ca1f8c5218adb147602aa031c6fd1aca287c3de8cf119f2252c4518a8d00362b943e387c9127a1f8c5218adb0e9633743388d3f14ce351c4068e030e0e219431c8a3b1d721f2c05f83830bae394c7758f150f9a0a8c02b8e770f62042c4ae845d0e1638fc42580f315b20e241ac83e518aa140c31f87db01d6033a00dc6fd01aa02fc3e487c70f9a20a406e86f70e16052c06a8ae50036263450f8cf102662b6c66e8671027a018a0a5c89915d6255c07e8b04827b27dc50b4133947a281a06acae50036263437e8a1f19e21ef467c894b1aca21944518a8d1bde1dd476480bf1ca63bac3e58f151a7e1f243e38e77113214dc7018adb19ba139408589610e9619c471f879b0cd6299c1c48e5d1a8e18fc737880d111e285c4d5401b817e035409e86fd0f962b8c3e685d7044a17d42f78395054620a402b801b060e113c06e86b114aa2b3437b88cd026610f429e413d9cee3ae457186fd143e33c43de8cf91296359443288a3151a37bc3ba80bf1ca63bac3e58f151a7e380c27289610f36042c1c4863f0c5603d2099c54113720ce40c5813186da0dbc476410b8dfa1f1c3e4889915ce11444ab870b01fa23c40e440f589ca3b245728e531c7e19ac72e8e6f111e211c1ab8ed310c2199c1a8856f142e3b8c76d8edd140614244d189251a8e34ac69940dd95b225ac0ba40d59d7237bc37e8d65143e1ef46788cf91296228c5468e0312c2139466d867115b634fc05f82a30f9a1f2c06a83950bae113c5668057060e295427b8a671a8e1e8450b87b510ca1dd43cd8e531cba190c311826d15c63bac78a87c90f8e20a4194831708520b5c13b86f701ba03d43e487c7113103d63d3865715d5037657182d70b7e394c27287b51cba188c1838eb906a209ec42388990f4e22fc0e340d58dfa1f2c05f8e7719e2287c66d867115b63ae43de8cf91296359443288a3151a37bc3ba8e531dd63c5469f8e0309ca25843cd80d50dfa1f1c3e488990d622b9c22889570e1623c40f240d5871218fc31584e51d922b947298e3f15ea19ac6a38e5d0f4222e205fc6fd017e066c3e487c70f961f34151805711320354584820a81ab2b8c1c18a0a8197230c21482d7048617da05fcae50dfa1f243e382a300ae02fc06a80cb01ba08f40b380fd123e1bdc56c8457017a04c2065c6fd01aa2b943e387c9127a1f8c3e58a3b15c61f3409986fd01aa2b943e387c9127a1f8c07a80bf14762b8c20682a300ae032c37b895d02161f1c2c440cb881a2b6409e873b0196161a09ecad908ae158420688c7006a0b942a441338a36123c19441318296085a085c19901fa16fc1c587cd10520f44377842b01060ed416781870df2182a055c38b15c6230c4628b1307a2199405540d581ea02fc57286fd0f961f243e387cd054620a402b80d5131a2b8c00d842d0265035637e8a1f19e202fc07a87c90f8e035466e867113ee285c0858063085a02fc07a80d519ba1bf46788a1f0ce227dc50b810b00c60a8c02b8227026205bc51381011256000413b413b830e065455d812880c72b941d78e030dfa359450f87bd19e233e44a588a3151a37bc4b084e50f6a21943cf879b060e1d2c7648eeb0f963c5469f87c90f8e1f34151882900ae38fc1c584291c8e397c321813b00c61ee437b813d1d6e130c54c889901d61f8c5138c550a86158401e831d0d3a082c0bf82cb031e061c37c814c80c7) (q (ReplayFast.packedGroup 6 0x534320831f0546287c0758a991c92397c3a28ec91e2a0ebc0038e770419040605a810f0212000c10880df035237bc7018c5708fe34146788cf914f61ebc08181f519ba099c53381ff15ae0214079896109ca2b6c69f89f7142e1ed46fb8e0b01ce18ec3cd8d65131a041c64080571ca604042eb8e5d1d92190c311821b18d603ac54c874904f609f4127842f072a0c1c41e80c102561f2c78a899d09a9093e0738e030c761e6c4c683af1cee083478a87cb11a60024412868f063e2a7438584988353294451981a884371c3418f42078422021410340df816a042408181f515b62b5c083808500ae2b942ac88090e8a0e8c0fc82a315ca066c2ea855905d6086c05984e30ad206c404f88af0dce0d9c06f86a10a8a10fa108c8f115ad083610683751d6d081e10c8701063d04ae227830711ce0c7401e831f054604ec56682e512fa0d74050861b06960742080c08500ae1564175821b016606c408088ab1256066c1058690816711741af8794800f175c217831d060e0a941ca844f107a2954060813b15f20b9405983a1000e0d72064c92b0eb20aba05acad711e22b5c001812b06ea3adc3a580e709ca380c31d843b010a37bc62b847f00ae032472983830712175c6b28cf119f229ec0ec8ae51d920ebc69f88a3151a25843cd863f016a07bc775815f074231ac66e82070bae0d1c1c1803d0876015c18e8307089e20f419e80c108760c7c151813b07020b94059835d07b620ba103c26b1cee071c3158a170cbe1ed472e820702c9057e1c1807912d60f54178815e840f3594695812683df0d4c43340b5810201d404a83e914e202d20ecc0570e8a0a8c18f412b83b2236a064c0c90e1a0c7a064c00309ca2b5c0738e030c7637bc6b28c5708fe1d2c6788cf914f61ebc02b808501922b9416183a119ba09ac53381ff151a25843cd8eeb06ee3c544c683751d6e232426f843b152a31ac1ad8d2b13ee0ec450b800707b61ed44c18641042234fc0938a991c92397c2b6850f04da39dc26a892304f607bc3a040c980ae1d14151831e810b315c23f8085020604240fa8cdd04d21ebc682826714ce07fc56d81071902139409583af1c7e2b5c00180e71bde015c70183750c763adc6b28359151a258433580c90256053478a8e3f010a13940018def1c06315c23f8103021207d466e82690f5e34141338a6703fe2b5c56d8d65151a258433580e70c760d641ba8eb7020e32041d7805719e2081c775824f0e8a0a8c18f424f9d92093c12189f71cee2aba127ce0309ca37bc63583c51a7e285c0758e470c3a0a12064ce53071239743208e6f019209b467881111dd63b2432f8d3f038e285c2bc83511cee09ec121884718d63b4c0758ee30c3a11bc30f830104ea093a142ce5f0c86130a103ccf11c7e37bc7018c5708fe337413487af14ce07fc56b8adb1aca2a344b0866b01ce18ec1ac83751d6e10ec0b386bf06a605441fd89e918d6190469f81c701d6285c30e8e471a5604e472f856d04ae09ec1368275040d099e62b8cf104d507d651e837c810b021456d8761104e000c0fa412798ae09ac56b8a63024d08a637c838483eb2b6c51e858503b303f43168228810b2b5c04288f081cb12fc57c4085810a0e0c2eb89d50712394c0fa8ec915ae000c01e874b02560ebc21d8e3f01ce37bc62b847f00ae380c27283750c763adc1ac863f01923bac6b283a119e233740e6826b0f5e299c0ff8a8d12c219ac72e8e6f04da197c1aa8d3f038e285c2bc83511cee09ec1f986d7060e20f44238c6b1da63b8c237830104ce24bc1428edf1d9e3af413a861f153203ac63f867701ca074c0ec854302f21dca1aacf150d8627dc50b40c98d7e124c0648583072d021662b8ad719e204ac1aa83a119ba09ac775874b08fe33e453d8d65029a3c540fa8ec9075e38fc00180e71bde380c272863b06b234fc4518a8d12c219ac1ba8eb7038e285c1c183891c8e15f43208d2b1cbe130c73b8a63153202146358126874328f45034375807a10ec16b8ab9169618c21aacad7025607d4001805705850d4e28f851914b6269a161c533131a00f421d85550612023c1d1851103e6141c16c81a30d6e1d7c507832d01fe0c7a121c38b010907d656b8057022204ac0a6819b00ae2b24269820b05460c7a0b3c4850d7d04ae57280570e8a0a8c18f411187060bac2ac874507ba0a7c1d1890f0221000e00181f515ca2afa001c00315ae04ac56b8003109a23c2095c04715b6155402b812b04860a62095c04715b6015c1cb40c5897a169a001c00315b6209c52687610b222c340fa8ae50706175c02289d50ad621bc495812b091e0312095c5d7149a0d4c32e86c8818b2754095400395ae03140b3800300ae15544788669074607cc523844908b2243c16181a10191059e06281f515ae015c35f849302ce160c064416795ca0d6c2de85550bae0e0c4ea80450a3e1c4c1d1885b0bba068c0f98683148e0dd40b340c98aaa175c1c183a310b607cc34683550ff6025404d86830aa603221cbc35b0b7a15541c183a310b607cc523844902cf11640b340c5818a07d45728ad700ae15541cb83a1091e1244249822b04022b643348398874307d4572814d0bae0d4a1ccc96511c20be21cbcad70aaa03140fa8057072e123c23d84910926080418d8ad8872f07d4572814d0bae0d4a18dc97315ca) (ReplayFast.packedGroup 6 0x2b656d831d007a02b206ec04901d2113c183818300922b5c13b80dd15c6263441482bb12ae1ac44eb86ad0d6e17242a18021152a113c4c8860f0e4a175c56d81e10f9a01a4341806b0fea069407041e195ae20a42eb8adb07e61a5a0c1cae50aa20fd4245822a81d32b5c41482bb04ee2b9c37d831e81c307841f54069812a01a437340a595b61f9c05281d31196062c0fc818281bb0c1c56b86b1009220a44c8860f0576255c00e80e1060e113c56b86b1009220a44c8860f05762b6c32782b108e21bec37a867d01ba0e740c48423111603a2070c0ad0332222c0e18423133a1f340b686fb06560d8a056c30715b61504169840d0e7a113c2eb875503b2026c10f86830ff61b9c11281d3015a03842f784110f521b42185c3ed08290c0622e844f036101264788ad710522b6404e829d08b6015456d82bb0cda01241c182fb95b202742eb840b12161a0c0c785030f9a200a166c4a3093a2732161c623016e397215fce53071218fa05bc0b70a250ace2df855905d6174c239891b079626c201bc371006d0a9656d874b19ba0a920c6c48d031908866fb8e0b1ca607d42898e5d09ca22420b0ceb715c6320463f87b302c20882152c1c704b219c43818c6a8543260463584ca85273374678867113ed09de3e386fc84df3b24261410d85ae2b6c2a0803d0a7610ec086425d94821f8a127cad70d62255c0f2845084431cc4544825d10b904e604a83e90ff5007600e8adb104e1f2c2f4401d803a1f2c37e411f894215841a58a270a362b2a00fc44f0ab20bac13b401d84de2b5c08f8ae306ea007c215837f0f9623c430d860d049e2a0c3a687a51316007200fcad711e209bc004813913421f2c30d811f15c60dd42a08887150604ac4368a3f146a127c2eb85bf003e0884370411f8f96183413789a10bae1cbc56b8abf007a10ec30d898b050a02d404d8095023d0a16250834b014909be3e5860d0aa22b943a280530c5d099e29f8539096e12cc4a14229863a0c5c2068695045101ae144806b031508c601e8541059a27b20e8c307089e08c44be81d105be0d2c580424f9342146c52887cb150e29cc46981391402221c4b78a3f065d08c62278695043a0b940ec897c80430b7c010422b85d615641ae839b0725086e4cc84aa842b176c175837f0e3908464728834841b3b242b8420780561d520facdf904dd007600e818a83b302545388a25043e1b9a0e8c1d102f2028433783c282cb2b5c21782cb052501be56d8ad7085e00f4183806e82731f2c410412b92de0bea06fc0df04621fea08fc30b031504266958614810b0ff431b402f91f209a2001c0030f9a00bc56d88270bd100be0178003043e2b5c042831d15f1021601785550006087410f8b37010a26343e68ad700ae042442d83a301be07cc05a88050456047c1cc83830cd20e3434887450635047e56c829d00a20a844f58291079211342cb4109821200bc0018ad700ae1afc21d85a10b021f541a9410f9182243c3418081080e0ee2084c02f0006021402b8555043e2cdc56b8af901ca066456c885b0746037c0f980b5119225cc077894111560be2017c02f147602144c688a51451037e116822f041500be001821d15ae039c6f78eeb18ae11fc69581cb1aca02141d7874b0f9a04241d08cdd04b20734678826b1bee1f4454687751046152c0178e3f06ea2b1475b80df063a090c159869518d60e3c7648a171c8e397c321810f100a3c542618a991a7e049a087c38f043a0d542d2878881bf2b5c01783751d6e37bc0018d6518ae11fc69581cb0f9a042404283a1039a1f4454682591c7e2b146fb882301ce1dd42a58cf119ba3bac1d7874b00ae39dc08788051e2a285c7238e5f0ada143c321826d111e20244238c6b075634fc430812701bd043e73b83751d6e37bc71f80e71dd6394c08883891d9215e206fca99027100be6f78003010a04241d082591bee359462b847f1a56072c3e681cd0fa22a344118ad701ce1dd42a58cf119ba087410f82f109ca00f47758b37075e1d2c02b8e03142e382c3da802f100a137c78a86410d2213e469f8745143e1bdc0938c811532392472f8e6f01be0c7421782b30d2a043c75b826d09aa09ec19e82cb1cd61eec4bc821481bf137c27287b51c92397c76486411cee0832017c003010a04241d082591bde37dc6b28c5708fe34ac0e581cd0fa22a3441184e515ae087410f82f1142e1ed407387750a9633c466e8eeb166e1d2c02b8e531cba190c31180df063a1b5c22785470eaa31ac5128eb7045a08bc1368d3f061a049c49d8a99005e1d2478a867881bf000c04281090742096456b8a171bde37dc6b28c5708fe34ac0e581cd0fa22a3441184e50f6a394c72e862301ce1dd42a5864319e2337477583af0e9639dc4478d3f04fa0dd475b81d9108e3b2433081650436037a087c5410dd629fa084c8f115ad041e4ad85a882071aec34f85668203151421f40df98d6049a05ac383057e1fea042cae50006015c3a284c6800f20ac51c846a8007000c77580b5042202144338493092215541848ad701be19a402b8207084a0be446888ab088a047c0d84003816a042400180df1bde380c62b847f1a0a33c467c8a7b0f5e040c0fa8cdd04ce299c0ff8ad7010a03cc4b084e515b634fc4fb8a170f6a37dc70580e70c761e6c6b281071902015c08084df1192))) (q (ReplayFast.packedGroup 6 0x31ac3ba867106b2071c31f8ac51cba39bc136801f1d92197c2b78ee31da6211c13d8a170365007e22782eb003e0e3c34a818d11e504360598ae3157d02ce04e80490706175c09c8adb00c20dd42df853b0d0602cc4c68ad50f26293c40b818b051e0a7c133886c8167359466e87e1039a02744518a8d15b6007402482291a7e083c73b8cf1071238fc3a58f151dd6394c75c80b3013a01242df8383021902ce62b826b038e18e41ac863f0c5633743f081cd0f5e2b6c3a58cf104d6299c0ff8a8d0706175c09c85bf0a761a0c1148e770712394c0598adb190231fc0ae816310da262c29c853f053e10e40db81ce816702cc72e8e6f111e04c476d844b0a1610d425087a50e7e157c405410b92de253c4a240b3881a0e0c71f874b027e37e433280eb040e31aa027c5d700aa0a741ea804f00f2180c09d409d9aca00740248383071238fc66e87e115b61d2c7758e5315ae3154134809d15ca3b2c030855107ea24a45718eb709162b6463582710f72071c0bf8d3f10ca18e41ac863f070615646b285d702723c5405984a1151102ce1c1892918d60bac1c485d70e96394c67880eb1bf204fc72e8e6f04da197c2b78ee31da6211c4478e77089e088c02982da813b359404e80b300920e247298e3f1aca33743f08c5504d22b5c04e88a3151a219456d874b19e209ac0e3863906b218fc69f87b9003a0e0c2eb8eeb091204bc094810b009204a456b88290b7e0e0c45280cb0fc5042e73b87b105fa380c0ab870714ba3974737888f04fa0e0c2eb81390d061034678874b1e2a394c098898d0f260e8c40b805500a603746358a0b01d63b243cc891c816701241c48e5319ba1f8462a826911462a3456d874b19e209ac0e38e3f1bde2b1472e8e6f1bee1394432863906b218fc69f8ad70f7200741c18f151dd602cc1c48e530fc2315413488a3151a1d2c678826b038e38fc6f78ac51cba39bc432863906b218fc1c185d702723c540a2810b05ae15042df840d060e10a4253821b07be0cfc1f383e3031e1a540c3836f054e267414784a8828b39dc447827d028a3154134874b04d6071c50b4145836621841ab81451d9102ce5718eb7075e09b40b080b31ced058675b8e53111e211c1d5866110c215bc0d98ee314ee3b4c23c8ec901d624a463540b39d6e0e2471f8e53142e06cc13d88470756198413a856f0c3e3b8c0598a98828b156423987ff09420f2a059c0b31da504c675c820d0ab21284159412995c62afa04ecc550092007478a8eeb15b231b40948e7702622b5c4ae8ad707062b64099889308b6015456d869b0d1a175c04e840b053a04e4229881707a2233c2b0839d04a104c66b28cdd0fc2185c13487af0c6637bc17f8adb070624a476483891c7e1d2c7298cf1052619c453381ff151a18e456283591cba18fc737888f04fa0d5c4308a17036504a656d838315b2116c34d868d053a01540ba819502510416183844f00420d944be8371026103a672982c281bb175c10f822d144902de4c58087150102ce76480eb042a31aa043c1f7061501261c18d6519ba1f8402481cd11462a341078cf11a7e00742eb8adb0e963c547758e5301ba02cc06e8d6519ba1f840e688a3151a083c6788d3f003a175c56d874b1e2a3bac72980871cee380c3cf80e908b60c0463588af114a19c46f781c709ca258450b8df70f3602dc15f8e5d0c46223c13e8105075e051456d88a506e9051675b8145108e2a64330856f1dc63b4c76485590d96070c4b689811a56298a082c37515c503a604380e9157e13941078d6519ba1f840e688a3151a1e7c7018def12c21e6c1d78e7701ba00742eb8adb1e2a3bac082837515b5041675b8183033e04e408240b395ca3b2c030855107ea1564175819b12520a945718eb7091e122c2738c6b0c722a540598ae3114a1e443828301149e1cdc48240b39bde13946fb88230a960afc0e28e770c56380c50b8221016e28c472e8edd02c213fc42b80eb0272315c0c58277009a02cc57341c5889e0c7411141c38272226c0c5410585120c7c151806b05be0e6c57b406b85122b6c01e898d03161a0c0358817050a15840eb8105156a0ce20cfccdd0fc207344518a8d1c0637bc4b08cf11a7e2b6c3a58e5312da262c14e8c6b0ce2071c50b8df7057e02dc72e8145153226046958a6283071f844518a8d1c0637bc4b08cf10bae1d2c7298195043a25ac6358671038e285c6fb82bf016e18ac72e8623111e211c330856f1dc63b4c764855905d612340c684a113e903a656d8ae31d72021c06e81830a8234ac074837483072b6c549837481d334fc02481cd1a66351c46a88d1063e210c422820f1aca33743f088a3151a1e7c7018e7719e22b6c3a5801d1e2a3bac72988a503621f8c4b786fb0e161c4451f8a35118a067c2cc8c6b123e0714492812703860e7449582450e0e27142f48ec90806278415740e19c163ae45718f151ca629dc05b8e5d1cde223c423876d1d7a2184506861d157a2602056cadb0a820cec436803d00d60a2437081050da1021e0708adb089e175c04387cd0f8e1f240348899063e24ec15180210ac21412043c0dd01c202b42178adb007a2a544c6831d089e175c07480dd01c202b42178adb007a2a544c6831d089e175c10e8069010d03a60ec80878c361a4404381d0815b00740568abe81c3037456d822915c5) (q (ReplayFast.packedGroup 6 0x153c56d8533090a174c2908adb007a1a1c36582eb0ffe04e41ee82650d06062c05181d4801f121400b800f043a05e45328326802702ac66e87e1003a2b6c013801f1a56072c073804f01c22b9403483891c7e3adc764874b1aca394c44480df002631ac73b8cf1039a34fc33887d1038e2a3431c83590c7e18ac0594013803e00742eb8383089e0c74009809304c6037405b40e18a6210fa06fc5d70706171c1ea868d010d02de2488840809f33743f0801d15b6009c00f8d2b0396039c05585fb1cee17b42f983891c7e2b940348eb71d921d2c6b28e5319e2073402787d118d62a3433889f70c720d6431f862b1a7e02ce6958cf119ba19c453189f71aca1f840e581cd0fa22a34571898d1cee0e2471f83af1d6e3c547298e03016618146f78e5d147639bc40a888f13a621840d981f51302049c17e875a810f155404382008167380c1c48e531c7e359466e87e10c2e34ac0e5863305fe1dd41ac863f0c5633c433889f714c637dc5628e0b1cba39bc44789d310c206cc53b879906f20dec5554087832a07c2013c01f00d22b8c54a8ae50156007456d8309131a021c43384910926001c21285d710b602dc0138a15115622b418f892b0546210c422861b1316206c0bc856b0b620b64198890112de251c1c381c2804f139400f80e715b6021c00e8867092612442128d6519ba1f840e68ae500d2228c546879f1c062b8c4c6885b016e37bc4b0879b1112175c73b8d3f19e20c242aa803d0a661a1c1d78eb71d920c040a4897901660c0c2d0857f052e10f433d844300a6222c01387a903de0f340f140b39c0637bc4b085d70612155456d874b19ba3c547298d2b1a66351c05940b791120c2456d8555007a14cc3438ae310f2229451d89fb12a60efc1808179060607cc0fc89a510361c6c465408780d22b8c5728adb131a139400e83090aaa007c01e85330d0e039c54a83af1d6e3b2466e87e11aca17ec2f985ed1c061b2c0e6863b1146175c54680b70bae2b8c56d8879147622944a983bf06020c0c0f981f9010d02de6f789610f3602dc50a88ab115a0c7c49582a30c36262c40d81790ad60b6425c82390b36070a05bcd6519ba1f840e688a3151a34fc2aa83090d9639dc56d8533029225e41c18e031bde25842eb81cd19e2155418486cb15b61d2c66e8f151aca394c6958d33151e02ce4928a171bee0afc074862b111e274c43081c3141a063c0f98a9903e20a82043c8cb07de021a052c21f043a175c06e8a250b9e08b411780b680d300740348383003e16fc29d8adb0aaa11f42eb80630272014c34183a280d3007c56d803d003a27c41ba855515b60c24365808f0bda17cc2eb852d12a622941818301134a02940c5876700d102ae478801e800704cc00140a180f210ec1568aed030d018e34a8044805f11fc67c802f04f206ac031409386fe113c42d898b14bd01865718a9513061adc363401f803e007457284850aa1013e2eb83830aaa0a742e380ab127d008e35a8053127e082c11787fa803f007400f83830aaa2b5c1d38593063e1f3415189870bae2b8c27681390ec228f44c683f10b6227e418481190d9600a40c5401f95ae008c00f87cb0df9007e56d801f070600742aa8ad71052261c23e89490f9a1a542f985ed0d6a014c49f80df0eb9007e00e885b0bae155456b88290706007c18f8877054614744c583f10d9e0c242998863089e052409c818a804722ac45680228093061c1e4817302e1008e49586fc803f175c56c805508b60a7404982fa803b0074572801f00c215440cd8ae3091e28f43ec8023004322ac427401d803a007c0108d6519e2209c5418a07074217a42a18ae3063e1f1c3e488990092008400f831f05462a0c1d08ae3140e150c29285d7089e0e54183819700d20cec0c580a112f60b5c0204049809e149405f838308821144332832905ae120c024404f98ae0e0c00f847f19f200bc4788845146e29042a1801d1506039c6f7847f11462a343ba8e7709ca3ae457185251dd6394c1c4837506520b5c66d8e03090609ac4b0879b0c7e18ac05985d702720e2469f896f02ae166427b81c7009d02ce0d88665009102764188288809f37dc070404990f60bc4366402199e2315423f8cf9005e2b5c00e8d65003e209c78a8eeb1ca62a0c37e82771bde21dc3e48d3f1146219444c8a8d07061f8c3ba8a3d15c63ae40108e77049e38fc1c48a0b06b218fc701862b12c203d2010c01d04ee007c37e87c911320e0c41388770bae1f8c51e8ae3125a150c2fc80bf0546113c39e83070bde104403484410bc60084082839d05da289c2b086cb0316063c050897b046601041e382d911661d5a00fcd6519ba1f840e687af15b61d2c678801d00920e0c00f8ae5125231ac3388a6703fe2a342eb83f505d602742a8848b038a083c73b8559016638fc78a8eeb0942013c2478ae314762294514404f9bde04443ba805306b21a1404d819f0169007e0e68cf1013a359456d874b19ba013c0598eb7003e39dc02483891ca638fc04e810d01ce37bc6b28cdd0fc207344518a8d0eea0d6431f862b003a3c547758ac51cba39bc44788470756218450b81b2809f09640e3815f0e65007e024809d021a10ec0738adb007a37bc0598ae3075e3adc0e68cf11aca00741c48e3f19ba1f843a58f151dd6394c2278307063a0cf4451804f151a) (ReplayFast.packedGroup 6 0x14dc7018adb19ba07343f284e50e9618ec034800312761f8c004829d113a06540158ac1087a01241ed406995b231ac4b98671036203cc71f896106ea0d643358eb70b1a391c50b89f6809301e43f8403f8782031a001c00315ca12142a8402d90ea064402986948007000c1848555005a00f418f82a305ba014c018402d80060c242aa8adb104e1d8421d831f147a0d14151802c806310ec1c7833d0d2a0642016c03f067a0642001c003006200b42f985ed0091018e4b980ef113221aa024c29d00aa12fc01e83090aaa10ec288833d10aa0284165836f06da065404389c3118202042038430805b00c4001807901c9000e0048031131a14cc01e80030be617b45b0831f0546262c0248283104e20a43f9868703f214cc01e830908760dd4288885510320b641b685d10f520204487824b080e04541b482350ebe0674507832c800700240188ad90aea25cc299803d0006023c18f802d0546210c343898b00c60a0c5c1882b10521fcc40d81fb02f21afc248808f06122634299803d0876144442a810110320b641b985d1010206a408a8659046a01d403b8185033a1a542c087c5110606643b4849880c700240a68031020214cc01e8003011e00b4343830910aa17442aa84c5063e0a8c1c184ed0b721f743d4404995b200240a68533007a0c242aa82e9098a10ec1ba833d10aa0db41c1810f0746015c01686870ba21ea42dc85ac805b002456c857512e60c244c68827147a0c7c2f488430f8e1f242888afd11321abc40782d914a219240164031809200c2027c5ab0b61012625f8adb008e10ec3b088270612054451e803f0b1e0cf41098049131a2b6c4138761147a163c14e80550aaa216404483a305220824275818b03460b3a024c30908760cf403c829d00aa12fc2aa885901120e8c148818704120b2c21d818b0a4a02441dd403195b200244b98adb08761d844138309131a28f43948575007e163c08982130062145c2ab85e903d6210c3e387c905b22bf4384880f02d603f4016403195b60c243b08827147a00fc109843b0012000c1848adb067a209c51e87610226163c56c8575131a25cc2aa831f0bd20a8c42187c70f922bf4384816b070600b416c83370a0214541b684eb0e4e29bc38a81a3040a205a016cad90ec2279432c875f02d21adc35e85628053026457140278baa066c34a887d018e064434280590185008e2148aa4803f1564250401d80a61d1200bc0ef04ee10b200acad712ae0722009cae510122b62008c98d06650026008872f00120074009816715b5004e008800d00390026008872f001200443e583830bae007c21d8adb007a00742998555061204e440c82110d49002600887cb0026007400f80150d1e005c54285d715ca263c1c18139061210ec56d803d0a66041c0048a3b0046009c095833111b22acc3fa834106d61a0a00ac01d0612155400887cb0bae005400f8adb007a14cc006888910ce160c2d184a1088600a414187f303f210ec0164029943a0c2456d8533007a1a1c35a898b087600a2016cadb0fce1a1c37486a50f7e2a5a014c23906710056008801d15b614cc00a801e802f2b8c00880170039009e1c1801f08560c7422783070022175c09c801d0aaa0034070873d107a030405284a101260f242da8a47051e148c2dc80490a520b94090402395b614b44f88555027212840c58a5f0a76116422485c30b8a031200bcadb0a5a003423d840d008a087c5344015801a21245818298802723c400f4011804e0044009801d090a0e0c53a88270bd1004602780310706007401384850026007c2f985ed00220c3c21d8069002a005c3e6832707e2008c151831e80472b8c00e825f0706066c24285d30a9e209c3e9887d0d32119404f8921131a00b43d182dd00520b8c1f280af00ae245c43987850aca020c27e82651086211420e85b1034e200452588ea802f004c41385e8802b14ac16b831500c5004600e8383004e12142e9854f0026005c00880230aa10046009801715c61d84413801d0bda17cc0188383004e066c24285d30a9e007c35a802d0f4607f404d857b0e7e027416380b1002200541ec8770813b087c10e84fb0039026e5718191018e0c9c171898d07e2193443940178026209c00b801c809f23c400f4031803a011c0094027803e0e0c2eb804f0026009c571876115ca007405187cd0d4e27542d7848f092616f42dc8031003e013c051802715ca004c04d87cd0bae1b9c1c185af0b7216f421d801d0aaa0c2444487fb00460f8c1d487bb07ae090405a403187920ab40cc80311256096c21d83830bae2b8c4448139147a0cf42b582d90a4e1eec280818b06da02740c786a10d65028e00988270bd1013e00f801d009e0f54034404f803a004c5728027008e013c00f843b19e2039c7648d6518d634fc00e8d2b0f7a33e44a58d331a8e228c5468383071238fc2eb85fb1cee2b8c1d78eb71e2a394c2aa80231bde1dd41ac863f0c5637bc272801d061215541c48e3f1ca6380c36589610cd63974737888f13a621840d98a17124a145c49a897880d312fc44f404f8026209c2f44027803a004c292804480472b8c5268761104e1f343e387c909da0eb41f8856b10de24ac36a878f0ca2089c3db4017870615542f685f30bae11f402280630f9a008a009c01d15b6004c2a68013003a17cc1c1801f0bda)))) (q (q (ReplayFast.packedGroup 6 0xcc432c80cf107e0f3c3eb861a806b2b6414e845700aa00d2037c307007a10bc0c080e30a820cdc183803d085e0ce418e8231097601bc252869504fe05da042c98d147628a203bc40d04621be202ec009001e00440018d6518ae11fc009898d075e1d2c7758e3f11e20c740a68f15136a33c466e81cd041e09ac3d78a6703fe2a3455f8def06ea13943ba8eb706b201dc05e842318d601747648d3f038e2b146fb807908f229dc7238e5f0c862a642614077800610ac008800f00260c7455f803d060e0cf44c689b5010a150c1ed899906721b6c165827f05021a542e88065031601dc49d40858012003c00880031aca315c23f8013131a26d40e687af0e9633c466e826b14ce07fc546842b11e22afc6f78e3f13ee2b14695820f0eea0d6401e8307067a0dd475b814d1e2a0ebc7758a2f142e293c72389791cbe190c04285ef0bea105c0438561002626340018307002200f41ba8009063a0e2c215838f0baa066c4e886950ebe0b643f58a1306da01241d18a8106920a8c35084dd00ca08dc123897c810f3b242618a99130234fc53140858ac2004469583751d6e000c1838cf1001e0e2c2158e3f1aca004c4c683af0e963bac12181010f0231ac22384551a7e012409383a315320d342618a1314ae05ba03cccdd1a56049a03bc561063e0a8c41a405d87160e3c37282b8809f2b6414e80bd00aa115c10b842b007a0c1c027833d13160aa2027cad9053a00d450d402d931a28cc5288a2e80270024016804f002e004a016cae50022003c0018009007a0c1c009801f009e213418e804d0d2a066c2ea842f0ab20c7c1518745005a000c0048011007a004c18f82a3009e03bc572819b085e22ac45688991256068430d805c805b01dc247859d005a0a6a03bcae50ab228a42a184db067200b41a484e280d30a8c34c406580ea1bb408d80650dcd017e1ac8640809f000c215838b00220c74572804d0ab2009c151831e809b2b9424582e68093043c4878084807f15045044011801e2b6c51e8011131a1f8c3ec88ab137d00465728559001e2b6c51e890d0baa066c00887cd0f8e1f2444c89b5091e0a6c2ce831f05461a643e980a9031601340f34011904e17a2007c0030bf6003c248800309260e2c131400f90ce1afc001838b0d4e000c50c8adb001e1d84008838b085e08f41458aa0801f000c50c838b15b61d84413842f15ca153c2ea8a75053628f41458113024a2a843c3804f060a1aa434a8346800700fc001800900922b644b288e100be003c151831e80bf28ec452893b14522afc0ed8561091e2b940cc829b0b3a0b9c0cd85d5003e1a54016805785460c7a016c699135208ea007c003114a003c0348009007e000c0248ad912ca238446e8973020e042c4c6857516160c7c42180cf0d822bc401680570aaa00fc004800300922b640078069131a2c2c0858611063e210c08380cf12e615d43608af100ee06740f6896511ba2384016805314762b044de838700f2021c5788a8b0d82263451d81a10eb2017c2d882d908f616fc32a873f0be617b41fe408783122ac445d805f0ebe05e423d852d0b7e0b5426680d70e7d01e6001800900922b644de803f063e216c2aa883500d226342ba884312e61b0451d8ac1087a25941c3818b010222f4550875e80ef25942ff807711f60c4a016ca8b0aaa002417c802d0c9603dc0a5407792ca238446e89730bfe220447d883f0ff2064c32580c9101d00b64c6855500120c8c17c80ff03f6192c44085e10325003e001800900ee00240248ad900061844034898d137a25941c3843d001e00b418c8475090e28ec41682d913a21d7a03bc8a51581003e242855505c221cc4fc84ef11c60344007807f090e13ea034cae503361df2016c555005901260018077007e0a74001800900f2216c4c5805110b21d442a987ab07920a44536818b05520204452859f158215544a9843d0092148c2f985ed00d2043a03bc80915ca2afa034c44d07fe02c45224049837e06ec08a403f95b6209c3b08003114a2c34526803f15b6209c0018761161a00240248123125617a201fca830e86076c4da85610f92123c43b803e80bf26343608af115162722024cadb0006209c3b08b0d0012012456c81530f8e17a2024cae5037a216403c8082800701a445588ad1256012456c80770006001c004878d1192103c0778401014e1d6421e894d0d2200f430d81a1120e067402e80090aea2a5447a83750c02217c2f4405d95ca17543a280530106017c02e89db022d020e572868505ce061a001c049000601a445588ad125601dc01e869118d622bc0048e771c7e10ec19e80830ab20e3c016408395ca3b241d7814d1e2a020c41485e881070dd475b8e031bde1c5c272863b06b21d2c3de8cf119f2252c3d787d10d223bac62b85e9104e337433880f312c219ac2c68e47142e06e444b815c80ef01a445588ad12562b6c41385e88093000c0348077115622b449588af005700ac04084cf0bd100ae01e843b067a01e44048ae5131a00ac02a829d0d06179c024818707b61eec1628a2d031e227203bc06915b6209c45588ad125617a2034ccf1000600247758def0e2e39dc034800312761584004880915b225cc5608383036210f403b87e307b60b441c7831f054600b203bc38f03360c7c151820b00a6009a034cae51d920ebc0a6898d1e2a) (q (ReplayFast.packedGroup 6 0x3bac237400f94c6279c493400795ca066c2ea829b09c226a2001c00315c6003c003804715b614b4004801112e62324184847b01aa1304426894700c625042f685f3015a2564480867b0f8e13e430d8a21007a0dbc1b682a310361cac15786870dc616dc257819d0ba2092c49882f680232b64007800700062b8c004829d0022011c02a89f115b614b4028801912a622945604019861200f4056833b0286024404b81370d1213241464011801e001c0018ae3008e035456d400f8012001c0018ae311e221340088007001223c44b9800f036222ac456892b106500461ba8ada801f003c0018ae3000e0024478884d06e9003e003800911e2213407789731192000c5718adb032e0c1c0088391068a00643e3889906c61f8c278833b006a000c5718007001223c4426830715b6004407780190f8e22643f184f106760d141c88197031e175c007844f0e7a0f4c1b2831f06da0dbc151841b0bde267201ac18b0bae01d418f882700d206541ca8095133a20e421180710c1604743aa401995b600d2008c00315c6001c00488f1109a065c57284730336004401c8adb11e2000c5718007001221340cb8ae508e600440cd801880232b942ea801080731f342ea8069063d006610185db068a01a2007c9e3063d001e0018ae3000e11ec01c8adb00062b8c00485bf11e225cc00783750706006401c8adb00062b8c1c1800f0102001c24184810df20c74192887b00da087c03d401987d212d2007c00911e2000c57185bf000e123c01c8adb06ea22941c1800f0e7e00642df831d116e21ea00cc96515822374408807f0a82012443d886d0332014c0c5815312560334348817914d62b0a007c00f15b5001e01c8adb00062b8c0048375008a229406a8383000e2b0400c843d0dbd001e022803915b6000c57189f10b7e0e0c003885b03150116004803915b6000c5718375114a021c560804511861f8a043c03900062b6c1148ae2800f2b8c16a8006808b000c5718ae508e6154201cc72f0072000c57188330f9a0112042c55d15e501e602581dc80730e0c0018ae300f22a0c21d875715d2199401c8543140d01e61a28ae50706282a01ccae305ae10ec2df807905de00e41b8833480f30b5c241887b05e21b32018c1af0aba00c203bc66300d60c8476440679d7a019a037ce6b04e901ae423866080cf211c76a40658c2e18ca005c00b0c65017678a8624809f3c54314404b9e2a189a013c02715c9012642d811e803f007c56e40378592062201ac05d15c100b63a28adc805717e4570401b84ee2b82009c1e515ad0046572855901a5003e16a82cc800f036442940038012000c007801100262634003801b04ee005c56c80bd08ae015414e89eb013e086444c8a27047e00d200dc007003622ac456892b0df9006e0078013131a26d40088003071610ac0038307003603e42118419157e040401e831f14520a8c2a18ac7067201240e9401b89ca38fc004800f0022000c003802b1aca004c4c689b519ba1f840e687af0fa22a341838abf1bde380c4b0866b01ce1dd41ac874b19e210ac01e833d005a105c01b8c6b0ce2071c50b8e471cbe190c69f83751d6e053478a8829075e3bac49d85571452006c2a1804b001225cc40483430aea263413b85d5033620a44ee89d10bd213142ab87c90ab60a8c44c871f0e461f4c34c8a2908d21f3c0d282490fd9012e4cc8ec912f2130c54c89811a56298a024c36d009100de02a8037053a262c1548141031500b6001830708560e2c41e402b80060044007804f0025001e00880090006001c18e802d085e00f401580ef00960f6c45588ad113224ac0d0861b02c9012e004802d005603bc001800f0026001c4528391115e00444c688ab115a0e8444c892b14fa1d6448389cf084e01dc037402b8022003c00388a5115e2b6445588ad125600aa018c26114f500b60088003063a001c4578013085600b42a18a3b147a1dfc1ed84db06720b2c34a80310df20c7c0ca86870546262c033806b01021a6408a82810ba100c60168a3b000628f42a1842b000e22bc36d861b0f8e1f2444c402d9c060024009802d029a3c52016c0651bde1394007801100063594016801319e2012c05e8c6b1a7e021403c861d18ae11fc3a58cf914f61ebc3e88a8d1c7e337413581c7158a039c3ba83591bee382c53b8e471cbe190c1ba8eb7075e3bac13780650022000c18e8007115e156401882a3063d01e63a58078810b003c5038012806300f40184065914a001a025c0110e96315c23f800f002633c467c8a7b005a000c2158e3f063a001c45780091aca0ebc775804b1bde0dd4073803d09ca3adc19e8d2b03961f446998a8d0eea0d6469f814d115622b41d08f151c0624ac66e896104d619ac1298a171c8e397c3218065085600f419e829d00aa00dc29780ba80cb31ac0938a9909863b242ac85d5071e007c34a803100ca0a8c0c5868b031a0a5202ec8270bd1012e4528006805b000c2158007115e004456c80bd053a0154452804b007a0cf429780ba800f002400780110006004c4c6802d00ba2a540038085017a104c2108ad90b7601dc2ba82ab129a00f40434085801e004c4c689b5001201741c8801100060214037893b006b000c007801100260c1c01e842f000e2a540168009131a294c01a82ab129a021e514831f07b6210c16c82b5092e) (ReplayFast.packedGroup 6 0x1450a873480132b7c56e800915c1002e005801180320952002c00515bd003e14480230d06205a002c07115c22b5c00e8adb00621f1c3e4889915ba00143b281330961001600a84e518aa11fc00e8cdb04d2228c01e800715c22b6c5418def0c0e2b5c0388e030c7600c43e387c911321f8c51b8aff12820adc678826b15ba003c57187cb007231b456c824f1c7e39dc69f8eb91aca2a340168753158a026452c862b008a223c0088049153226046958004807325cc4078add0266235a018cad715c220a42f4402981e2255200ac071000e2b5c5708829003a2b6c43b8a83001e2b8c18380290f961f1c3e488990fc609742a18a3705ae16fc1c58429117e014c5058935002a019c1db8ae911de118c0c58951126624dc24787df034a2b742b08a5300ae04cc258892b111a00c40038ad70e3e1c841f5877b074a0e7c54f89130bfa175c219403181162b62014cad715c220a42f4401d801e2b8c2a0807115c22b5c00e808500721f1c3e488991582255c21e82d70b7e00a456e803100660a44035817b00b604cc2688063101d00e656b86fc806b1a4c148801e80630b5c2a08034803f0b5c0188a12803b001c56b8ae1105221dc0078ae30a82007c3e387c911321f8c18382d70b7e0e2c214807900761a4c340801d0c1e05f40a78015076e010443d8aa1028e016456e80570581007e56b86fc803b150456b8829003e056c19b400f95ae0074007403195d20a22007c00f0a82001c4c68ae115ae01c455f80390f8e1f2444c87e315ba26ec099803709a200c4560843d05ae00d201ccad70df900d64d7868080632b8456b800715ba01c40078541131a025c18380310f8e1f2444c87e313760b5c2148037066e04cc268403195ae20a42f4401f8716010a007cad7003a2b7400f8e0318aa33c400c847f114613943d780651d6e001c4c683af15c201c40a68ad70e96202476480310f8e1f2444c89b519ba09ac07982730c7600d473b8085158237bc4ab89611c7e003c3a989f6806b001c570801f15ba263401887c70f92226404b8457060e1f3414e805512761f8c2b0889d0a860d840c7819513320a2404885d700da01d44b3403195c22b5c41485e8803f2b7456b8ae11052007c003898d00e22b642ba8973006a01740388ad715b200d43c68e3f1cee13947018c5519e2006423f88a30f5e019456e803918d61ee401882730c762b84003898d012e37bc4b089731d6e0ebc0a6874b00c21f343e387c911322bf440789b519ba015c49d81b90ea6003c764819b0baa0c3436c855a80c32b8456b88290bd1017656d807f09ae2b4c4da8a3d0ec222ac089892b0d462b3c407881d017e210c31a8993151624244e78af10ef617044a881590bc900d62728e0318aa33c400c847f11461ebc0328add007231ac56b8ad90f7200c4139863b15c201c4003898d012e37bc4b08eb7029a20a418384290102158404187cd0f8e1f2444c842d136a38fc56d8cdd0cd61d2c0dc875301322964022826d00ba1f6402b8543133224d401a80870322262c764840500c1017656b8ae100e2001c4c68ad9012e37bc7018add19e200e46358c550f7200c44b084e5003211fc45187af00ca09cc31d80830f921f1c2168e3f0cd622644da8adb0e9634fc66e81b90ea6026475b8a59008a09b40408a510aea20a400f83af029a03b44a885991aca01dc54c862100f60174695806e80c31c6403040879a7e33c431081091531020e56b8ae1105217a2040c93b15ae22b445585e280f32b5c4148081019500f6695803c80ef34fc56d8cdd0e9603aa038cae100122b72033c06715ad01ae571887b05e223a2002ccf118aa336c135800515b9019e45383d080bb01ac033805c80c711744b9813480a72b5c214805280c32b8c75b83af00d6262402ec05d0126012e02581dc80a70c1c32b404d885210f457e402f8f5a06b2016cd3f18aa006456b81c700e200ba013cae3131a0182010c76103bd0046033807700ba0774025809300220c847648746800f001c0318adc801f244452c8099008a01e2003c02715be2b5c0108adf15ae2b84007800680432b8c5708829098a2b941c18a0a803f2a44043400795be001c151831e800f2b9456b8adf003a007c56e85590336175411d8699005a001c02982a70d09007656d807f0042265c4df400f9052087410f800f0039008656d807f004226d2013cadf15ba009c0048ae0804f2b7c56e804d15ca15640418ad915ae237c4b9864515c2005c47e8383005a014c01340979476025a04acedf012902661c4805e80f318ac4478078812f22945144079931201ac027809300f1006623f801915b900467728010812b3b94233404f9dc6013a049cee300210176775805c8113299c0ff4027804e2b7200bc01715c100c6018817e810f257c51c8576810b257457d408395ca1ddc56e408195ae258c588406f84ae0e24037407f95b620dc442403180622b7201acad7154e25e412682d10e3e1b4a007c2a302d9001601a8005001d01ee1c4871880e327cc3a78286803b2b74572801d010501b622782e507c101a602a866d100d018e572819b0ef901462dc85cb09d9012631089ee808b0e2432d403f95b225cc387403599b6315456b82bd006900f60e5806480770dc401d803e807331544cd8ad6806b07a43094025804a0a42001c00315c1006604282688023))) (q (ReplayFast.packedGroup 5 0x2006cad700161aac41486ff00262b64000c969000200e2005c02115ae20a4002830900122b7400785fb0016232415d801710d22b6422e805700d1002e71f8c5519e2002c0028d6515ae2b7400485fb02aa37bc17f8aad1cee006c5b085f30bda003400c80110e96155429988290612001c2ab86fd10ee015c05f87d10f92262c5468899080a1dd4560843d126a06440c58ec90f66005456b800911322b044a8843d15fe02fc414887702aa00142998309000e25cc2ba83831086203c00f805109a2235c5718855066e2634378836d05b223043af87f51466196200acad918da21643a88279006a06d40e38eb7075e2634562805f0c56197c00a80050a6600240038ad7096207043c18036802b01dc0178045111e26240168a990091003e010800515ba2b5c4148009000e1afc04784910926003c35889571192275c0138015142a2b6401c89c0801f0024002802110b62b7456b80571316101462a8cf100221d2c00c800f19ba09ac0448e3f000e023c571814d075e3adc35f849309220c24299877902663b246b286fd0036083c54687c9038e226431c80311bde2b1402f803315c62b5c00d86fd0f92226401888290aae21dc00284930922123c01085330612002400389730706013449a818b004a0b6401b81991562061c323808d0d6e1d7c507832d033a036c4f1403395b231b401c8e77158218ac21e865f126a062c3d98077005e01144478989005a2a6402440318012001c56b86dd1365009643b833700fa01cc0198573030e023441c400f95ba2b5c02b800504be023c57186bf0926124424783090a6604cc0048007074e00ac00d87c9006212c44d9803705b200940038009000a2b7435f848f006e0b643b2808f15c626cc3578a53131628f42aa8ad7061225cc42180ed101e19141c186f1001e1dac2d8402595b200e43a88ac1038223fa010cad7000a00ec2fd800915b6006c0188ac1087a093c01582a3074e1f243e681550a2e0034184800715ba02fc258880f00420e7401b845d15b20b64403885900aa0cdc04887ef004a0eea01dcadb000a00ec0238adc80772b7456b8adb00ae20a443b80050aaa0e9c015801b0b261f2405f88990962008456c80550076001c0048899073a2b6c56b882911b628f405c8653025a064a01dcae308f613d2010c0090eca001c1ce889915ae2b6c002825f05e620a44b980ed0aea210c4a0895f12a20d3c18882cf00421abc545816b15e100e61c586f28053002456b80f7005100c645688ab137d00b65718eb7075e00b2001c00315b900b63a3804f012a012a011c00506122b5c0d186ab0512173200ec43d1269005656b800912e6) (q (ReplayFast.packedGroup 3 0x142998309081212442498039000f00140008ad700120554556800b15ba003c02a85550a6600340d1830900362264560829d003a04f2000cadb15ae20a400582f5002201fc004800d034600141848add001e261400085fb0036004c403400195ae2b6c002825f000e263403f890303be183c56e8ad70016003c4c28055001200340d18005000e006c015896911321d9405f881310b219fc00082d9051210dc3b14011800a2b8c23d801080271174407400f81f603c407b8ad7001200fc05f800e80230014571852b05ae16fc0a78022801f002456b8ad912e62422006c8e1020500060058ad7001a24cc49c80290962) (ReplayFast.packedGroup 0 0x2b7c0018ae1000a00042fd80068003002c56e800f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404400040000000008000000a0a0000490040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404400040000000008000000a0a0000490040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404400040000000008000000a0a0000490040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 55, 58, 77, 79, 85, 87, 115, 154, 170, 174, 182, 206, 219, 235, 250] 0x40008000800400000404400040000000008000000a0a0000490040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
    exact (j16.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)
