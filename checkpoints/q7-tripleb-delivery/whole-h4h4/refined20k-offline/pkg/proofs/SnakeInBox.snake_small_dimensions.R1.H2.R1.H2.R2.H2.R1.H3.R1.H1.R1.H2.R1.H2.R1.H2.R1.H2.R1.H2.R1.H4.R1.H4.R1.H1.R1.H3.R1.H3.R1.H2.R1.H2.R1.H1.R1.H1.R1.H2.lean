import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ae31c61847)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12689c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x13e2744d893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xf61ac2582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5d03a)) (.fork (leaf 0x1822844f89d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23a473869)) (.fork (leaf 0x15623c45883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e88c)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1be3446784f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb155b2b4)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be3646b857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a22c448889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd159b244)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3446688d)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1dc33857) (leaf 0x114621440))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1ea3945a8a5)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15222414809)) (.fork (leaf 0x14227448821) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023fc778df)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1de39c638a7)) (.fork (leaf 0x20220430841) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce12423843) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd85a9248)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10aa13) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21dc33857) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x10716d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c48821) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19a2b44888d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19e31c4784f)) (.fork (leaf 0x1d21c434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021f43a86d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f23646b899)) (.fork (leaf 0xf61dc39833) (leaf 0x106e06262))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a453889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x16a2744a893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd4da2246)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c31847) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023846f8a1)) (.fork (leaf 0x1021e43a869) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ea35469855)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0x10ca17) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11518f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcd593242)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac3184b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19224444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb215c2a853)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1111c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1762744d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ea1d42a835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2102202402803004)) (.fork (leaf 0x1c22844f899) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x15a2744688b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x104a07) (leaf 0x138840))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61d439863) (leaf 0x105603262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x7a0d416825)) (.fork (leaf 0x1101a7) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0x128820))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1422744a88d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61b43582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023fc78881)) (.fork (leaf 0x17e27c4781f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbc5712e0)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x133836))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12581a)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c821) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xee1cc33857) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844e899) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc758730c)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x17e2844f81f) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1d239c53867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb615429843) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61dc39833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x107145) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x16a2744c895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd65a5348)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcf597242)) (leaf 0x10f1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61ac3184b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x4e01c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1d239c728a9)) (.fork (leaf 0x11e23445883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc05792f0)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10de14426))) (.fork (.fork (leaf 0x101147) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1722844c889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 29 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d42a835) (leaf 0x110619268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622b454831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234466851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x73066)) (.fork (leaf 0x14227c4e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15a2444688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc357f23c)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de3446784f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x112a23)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb255d2b8)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x131832))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1a625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c336)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3746688d)) (.fork (leaf 0xe619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6789f)) (.fork (leaf 0xee19c2b837) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x17a2ec568ab)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2782f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e821) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61b435863) (leaf 0xf15db256))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1de39c53867)) (.fork (leaf 0x14622c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xba56d236)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xe618c29833) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xde19c27847)) (.fork (leaf 0x1d62b45588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd95ab248)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e821) (leaf 0x12781e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17627c4d893) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1dc39867) (leaf 0x13583a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f821) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b4758ab)) (.fork (leaf 0x19a2744680d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1be2844f88f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0xee1cc31833) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xde1ac1782b)) (.fork (leaf 0x1d22a452889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1121ef)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd5da4246)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1be344678c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2744a88d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1be35c678c7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021c436869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xce595242)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e234467891)) (.fork (leaf 0xf61bc3582b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19226444809) (leaf 0x13b846))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbf57723a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2b45288d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0xf21dc39857) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfa1b43582d) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f891) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19a2b44688b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21a433849) (leaf 0x12a824))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x2023e4748b9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de3a473867)) (.fork (leaf 0x1021f43d875) (leaf 0x11de34270))) (.fork (.fork (leaf 0x104151) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61d439833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x123896)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422744681d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x116a2b)) (.fork (leaf 0x106a0b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ea2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x10813f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11018f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121812)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61b43584b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x13224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbd5732e4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1622b45582d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdb5af24a)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ba344668c5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ee1dc39867) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1be36c4f89b)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12222408809)) (.fork (leaf 0x1822844e891) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x10f18d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc8589310)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xde1b435863) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2023fc7b8df)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x20220438861) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023c4778e9)) (.fork (leaf 0x16e2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x124898)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021c428831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x10210418821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da394668ad)) (.fork (leaf 0x16228448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122894)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x5702e)) (.fork (leaf 0x14227c4e899) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1e23a473869)) (.fork (leaf 0x15623445883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc157b2f4)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xf21d439835) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa212423809) (leaf 0xf61cc35863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xdd5b3364)) (leaf 0x19e31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2d857) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23746689d)) (.fork (leaf 0x1ea1d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1de3446788f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc3585b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb1d5c2b6)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1be35c63857)) (.fork (leaf 0xf61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x9611421803) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x340580a012223846010) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd1d9c244)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3346288d)) (.fork (leaf 0xd619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x19222424809)) (.fork (leaf 0x1822844e821) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac3184b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x13e25c4781f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1de39c63867)) (.fork (leaf 0x12622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe15c27847)) (.fork (leaf 0x1762b45582b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd8daa248)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21dc2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762d459893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc35867) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f821) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10e1e9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc658523e)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x110a1f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3a473867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x107607262))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622a452889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x10d1ef)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd55a3246)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c31827) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021e42c839) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x108a0f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234467891)) (.fork (leaf 0x1d61bc35863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x85)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11d88a)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1151c7)) (.fork (leaf 0xbe15c2781f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62744d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1151d1)) (.fork (leaf 0xe21b43582d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x108139) (leaf 0x610a212422843084)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a472869)) (.fork (leaf 0x19a2744688b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc4581300)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be33c6384f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10c17b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x11a804)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439853) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x15a29416825)) (.fork (leaf 0x15229c52889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x123816)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 39 1 4 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0x1288a0))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2844e88d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xde13c1780f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10d18f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x12c828))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023fc70881)) (.fork (leaf 0x1be27c4781f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x18628c41803) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xbcd722e2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61cc29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12589a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x10218428821) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec4f89b)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b635469853)) (.fork (leaf 0xfe1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x18620c21803)) (.fork (leaf 0x1422744c821) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x10e18d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc7d8830e)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a433829) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1be2844f81f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x2022043c871) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61cc31833) (leaf 0x10960b414))) (.fork (.fork (leaf 0x109145) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1161ef)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x124818)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a233c6384f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13783e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee15c1b817)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x122814)) (leaf 0x1141bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c72869)) (.fork (leaf 0x13623445883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf21d439855) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc33863)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0xbe16c2781f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4e89b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d42a835) (leaf 0x110619430))) (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622b448831) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a233448851)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x79072)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2444688b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f2fc)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1141f7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x102a03) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb2d5e2ba)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c1081f)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1a625c49883) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd259d338)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422744d895) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e635c698c3)) (.fork (leaf 0x1de1bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13a2340e80d)) (.fork (leaf 0x15629451883) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61b43584b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023fc7e881)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee39c63867)) (.fork (leaf 0x18622c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xbbd702de)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xd9dac248)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d234464889)) (.fork (leaf 0x1021842c851) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1dc39857) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762d459833) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12620c09803)) (.fork (leaf 0x1822844e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2b44680d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21e434867) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d239c63867)) (.fork (leaf 0x1021fc3b83f) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1e61dc39863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x103145) (leaf 0x1622b41882d)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1131ef)) (.fork (leaf 0x16a25449815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xd5da4346)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de344678c7)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x13a2544681d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1de39c678c7)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021c436851) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16224447889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xced96242)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x87)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728c9)) (.fork (leaf 0x1922a444809) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbfd782ee)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10de14266))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d232463889)) (.fork (leaf 0xfe17c2b81f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc39837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x1c22844f891) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744888d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a433829) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4d897) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021f43d86d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61dc39853) (leaf 0x106605262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c17827)) (.fork (leaf 0x1722a453889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xd45a1246)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x103163) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021e43b839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1a2334648c5)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0x10b13f) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11218f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x121892)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344678c9)) (.fork (leaf 0x1d61b43582b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023c460881)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c2884f)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdbdb024a)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17627c4d81b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1be36c6789f)) (.fork (leaf 0xee1cc2b837) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1da394568a5)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3382f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844e891) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x20220438841) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc29833) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd7da8248)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be3446788f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xba16c0e81b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3946686d)) (.fork (leaf 0x1a228448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd0d9a244)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5b036)) (.fork (leaf 0x14227c4e891) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13623c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11e80c)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfa1d439855) (leaf 0x134838))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x12681c)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc6af43fb85ee35721f9c2f71ab50a961528c7687db0a9463a43eb854a31ca1eec2a518e10f4e1528c6e85670acc63443c78566319a1e2c2b318c90f0e1598c62877f0acc63042b5856a312a1ddc2b518910ee615a8c46876f0ad46224397856a310a1cac00b18750e3e1658be486f30b2c5f1435d85962f821acc2cb17bd0d3615d8bc285870b0c5d9434b85862ec2162c2c517490b361628ba2856f2e5416682b7170d0cae1668b82865329dc403432394ee1b1a186ca730d750c2e53b85a8861329cc2cc42d594e20b520b1ca7102c502be53a80ae80b729d402d43079146245c471430586ce0982181ca83093a0c06177832c85ff1a343478a9285fb1f9c4bb893e85f71f9c4bb881a814b029413042f99aea35dc178c80505e22a0a17bcd5700023562179c75b0eba1d7c3b0826710fe220c54941d183a229f20beca7502f605f2163c9c714fa015c54142c1811a021215ecbbb01322ef215cc5eb14fd0ad661f826d18810ace62e8c5f02f729f40bd8a7f0d8a2a12153cc4d1596313a152cc6b04e231b20dccc2b18522b14600410982123052005c00b184a3054152800b05920b2c61281b917aa2f945fb800b05960aec61281b9184e30346078c0117e62f8c1798bd2854b2fa45618bea837330545e58ab91799002e17b81b905962f9c1648bd9058e2f241618bb905660a9c15a82b9057a0a940058f171e2a2d22005c00b16ad0a961528b64857b0af45b742b985722df215ac2b517190a9e1538b9c85670b045d541b985960b2415d82c3058a2fec5fe8beb17ca2f545eb8bcd178a2ecc5d282f9056e0acc5c28b8717022dd40dc8b7285f32e5432e8b9085ef0b2c16482bb1822304c60082df17ee2f945eb82f397862eec5588bbc85bf30045f48ac117d50b361668b7104d22dca166c2b316e90b2e5ed826f17b90b2615d82c7178d0aee16482cb05760adc1598b9717322e445c28b8717022dd40db8b7285970b145d342c985862ed2163c2c7058a0b045d442c785862eda162cb9f00062e82161cbad04d62eba160c2a705762e6a153c2b5054e2e2a15ac2b9056a2dea15cc2bd05722db215ec2bd05823c547898b468583002c5aa42bd854a2d8a15dc2a7056e2e22153c2b5054e2de215ac2b9056a2daa15cc2b905763c4c7888b448577002c5a942b9854a2d8215bc2a705662dda153c2b5054e2da215ac2b5056e3c447878b42856f002c5a842b5854a2d7a159c2a716ce0acc15a8f0d1e162cfa15ac00b16990ace1528b5a854f0a9c1598f0f1e1a2d02159c00b169d0a9e5ae82a594ea2d62005ca71169500260048b0500150a860048b03001509de0048b01001509d60048aff001509ce0048af90015001e0048ae1001500160028aa3000d09c60028aa1000d09be0028a9f000d000e0028a9d000d00060008a9b000509b60008a99000509ae0008a97000509a60008a950005099e53b8a73151d099653a8a711519098e5398a77151509865388a751511097e0058a6f001109760058a6d0011096e530800a84b3296c005425794ae002a12aca550015094e524800a84a3277c005424f93ba002a126c9330015092e498800a849324bc0054247902e001a122c815000d090e409800684832044003423f901e001a118c7d9000508be3eb8002845b1f4c005422b8fa2002a114c6d7000d089e36a8006844b1b4400342238d9e001a110c6cd000d087e354800284371a9c00142198bf2001a10bc5f7000d08562f88006842717bc003420d8b8e000a105c5bd000d08162dd8006840716e400342018b6e001a0ffc5b5000d07f62d980068397160400141bb8afa000a0dcc57b000506de2bc8002836b001c2bb80048367001c2ba80048363001c2b98004835f001c2b88004835b001c2b780048357001c2b68004832b000c2b580008327000c2b480008323000c2b38000831f000c2b28000831b000c2b18000831700242ad800a8313155c00441878aaa00220c2c54f0011060e299800882f314bc0044177897600220bac4b9001105c625b800882df12d4004416b883600220b4c4190011057620b800882a70c340024151861600120a7c30900090536183800482970c140024149860600120a3c3010009051617f800482630bf4002412f85f60012094c2cd00010436165800081d30b1c00040e7858a000206bc2c3000103561608000818b0aec00440c3856a0022060c195000902fe0c98004817b064400240bb831e001205cc18d000902de0c58004816b062400240b3830e0012056c185000902ae0c180048153054c00040a582a20002051c14d0001027e0a48000813b051c0004083828a0002040c0c5000901fe061800480fb0304002407b817e001203cc0bb000901de05c800480eb02dc0024071816a0012037c0b3000901b6041800080d70204000406980fa0002033c07b0001019603c800080c701c4002406180de001202fc06d000901160358004808701a4002404180ce001201cc065000900de031800480630184002402f80be0012016c031000100ae0178000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1fc1d1469787522adc1d141c391ca2c7447541c194f6070456481c2818f09bc06344f589ea2a1a276c4ed150d13de27b8a86887f10fc54246938eaa29fa347c75114fd1a363a98a7e8d071d3c53f467180021f6a13ac27513c519a64b88a848ccf25ac542427784ee293a32fc005103519764b48a848aa7216c54142a18542154a32dc78f150119663c58a808bff09bc2ff443b923a10ea191c17b064502be15c80ae859f000416745c38006170a21bc4371505195e4318a828ca72174541415584da0552327c26b010900ce134803283af075c53e444188822a12224c4491509111e2238a84888b1114542419784e2065a25fc275097d074e0e98a7c838f071c53d464d838229ea039c00300e506f60de8a7a8c97070c53d41c5838a29ea324c26d0d550afe00382be865f0cbc54146478542296219bc33715050cb61968a828c8b27ec543464380122992320c9f5150d18f63c88a808c6b27f4543462793ee2a1a277c4ef150d165e13585c88ab31e3454043b98f122a02162c0090ab100fe01f859714f5033e1dc80cf186630d46158c29037204ac60a8c19180a0b141aecbe90c422faa067c35d182a18d431380cf058a301c5f683590b6e0af41a582cd0bda0cac5bf8aa7170118d61ae8c150c4e300460282c5019f2fa40678bea837f06fc53d462f86220c5c130462b869e11341c4433195060cb419882e300c209922f6c5ed17250d761ae8c1c8b8b171476e46298b8a3b6a313c35d183d0af615e8bbe8b6f16dc5e7460f934a26ac25a460d9d6e272475c460b99fe1d8c68046099c2a232470b4603906220bc4de8a7b007d180618988e48bfb34f42218d3a8bf7371c4368dc88bf30ae42fbc74d14fd17d607e85f3957a03ea253c61d0f1112862538a83139e128454245f185de112204ec09d010607422f7c9af133507660ec8a7c8baf281c5018a928b33175c2e883f101f91226252819d0911160e2c688288a271b74372826288871f2454043958bd219ba1bcc513150d0d3601d81be86670ccc54142df8dce1ba413142cb88862a12164c4ab0b310aee134858282c3058435c8a7a856b26b441842b3815204a413042a79132225413142a587620eb454841099b8e0d246e440dd91ce2ce4471400b854e17bc15282b30586316c15a8379069a002c15d82c9059630ec6148c3d17d20b7c0848be918522eec06e410997862f5c0848beb1856193c5e6410997ca2f4c5f18bf9181a0424610434d869a2fcc1ca81b918110de61ca81b906f23034611800b187917be2df8c84854f326464b85ef190e0a9c64445ef8586315c1e383ed077716fc64142c3877617bc1ae8c2305860de460745ef98720d7460e8c15186e30ac5638c2886bb0b0c6058c0905be0b1615b8bee85870adc1a68bf4856f0d742f785f105860b142f682b68be30af45e045ef8b6e2f422f6c5ed171e169c5c845ed950629f45c88059171d17ae6a480071a9517666c180051b09172e724840d1c95171e75789bf1d59171676c85031dad170677c82a11df50e3e78080091e050de61a68bf9071e16dc1648bd4869b0de42e082bd069917062db8bd28b7f31e454086eb18f50be66bb82f9150a0bd46ba45bd82da077c0ec45bb94fa078c02581d48b7333fc1438d008b6f2f2c15c8bcc8b6b164c2d9c8fb105116ae1748311059d16a628189e709ed1696437887304cd166e496880a86c724fc5998940860b0d8c18244f389e62a1a0a2c39f028a0e922ccc2ef087d140e5068503150d164633982130cfe099a2c4c7a9052e29ea2c2ca7b033a160653d815f03be071212bc24d045a095c549457f885610a4130457d89161234548457b9506103419b457990fa221c13342138ce6084c3374577812e03f22bace8d12f63a3a2b9c9ad133515c611b8aad047515be2248acf088515b6488891d152515ae456862311c5115645684548ad3146c4b8456791562392117c22f11c9159645688e48ac71dac3b28a928aab12742aa456195021f0c390878e8abf1dbc549455d86622a0a2adccb51995155e48f88ec8aab0bbc19c4551961a19e2117c22f105112d651184b48a9f29f40ed8acf03a915364b58b3712dd151e11f82668a831b6c29ac6af0d5514ce76082751d85121647d84848a6338541da8e1689e30d4c278452f944628bc23d452b9bd637f2139ce5504e6395a28fcee30a3d14a657984f48a4b1d5c53f4523950218443c744bb89763bb228fc4bb1dd514764ba897315251036495840d1505146e5158a1f1525144e27b8adb09d910e64b68a84886b29f421c843503ad14463ae87568a1f28ac3e38a648a1318042e444d79506129419944c18a0213ca0c0c4b3030112f653e84a503a912ee77382771dd112e647d86071246239a25bc8fb090912d65178a9283b7076c53e448794fe1d5c596874e890b181c23fc91f11cd11ee4338869152511e61788a8488e7216c54144718fd6282449d446d95021b843c84463888a2b9c223445d9146245c47544559156098a19ac3351505114e13b8534889f13c4543444d87660ebc13241d583aa29f221dc009139a28ac532443790ba2cdc430443390d62194133437186de0dc413044318a3a1d4a20ec125024e099220dc88f1126098a20cc4ed082f0db41b58260882b217c541436186c20d7c13044139e123c6217bc2f71ac5100e17b8d6087ff) (ReplayFast.packedGroup 6 0xc3c130481f8b42194a40dcd650fda359a3b0ce3d07f238fa3adc75b0ec120464088a8490332c2c417481794fe1d743d94815985630a4409c13502760992408c2ed0add12a625482c48fe71fcc46347618ec22a4a407ce0d1c45021e043864e901b01543a5480b8fce20b2404c5131335201e7428e96900b3adc2568eb890031aac2e584bb0c520eec28f83ec8ff31fe43f086708ffb1d7c13347f199ba33ca3f4c43304ce1f9c15a42279276089c4a145878b0e0aea3f2c229044a1a4a3eec9ad0fb71fac102c829040a20c23ecc9ad0fa11f5e28084ee8fab164c4de88288fa717942cb47d18eae1dea3b2c76514fd1f3e40f881d12851f3606880d304c11f264e189a513411efe06880d30e591ed628c85270c811ece36086928f63272c32147af887e0e7c0bd82b9090d1eb615c80a70cdd1e9e4e18799934e26823b5c03d027603fa37fc4330ed61bfa09fc13f027a2a423c9c3b9164a196a3c8c209040e1c0a3c7c405019a0fa22a6c54d15091b6e36f86db04c51e362c682ba8f1700ec2bb478782b61e160b981548e8303443a0478384e211323c0c215043219d23bfc6db0a69144653f86c10a211df613384330fea195a3bdc94312821f9c35a8266848b2504122893a8ef323bc47c851c8eef1f8433847758f3a1b843ca47658bbe1d7c3b1c52516461a323acc1e903de11323abc97712f2099a3aaca0b0c4d173e3f085ce8ea7140428186268ea31b844d789a28e9f1f8c2e74577852615da3a6ca85146629fa3a5c03b01a6066c0194749950e1404279872314fd1d1e5438501041213ca3a2c7c314fd1d06149808b01f91cfe3df87970cb51cf60ef81e308991ce60cf83b8853f0a7c32d472d884e10941304729837a2b440df4725838e1c6e0ef81e304c915be2b78a84852f0a5c2b045ef8dc217ba38cc6150b2d1c0e18c831b04c11c06584803f11fa025c07e46ff88f61d9421946fd8ff219c237dc5311c451b260828aaf01fd1af609a809302011abe7368e828d5339b473f43fb9cc639041fd46a79c3638b2352cdf11c151a8e6f88e048d4337346f1469f9b4236da2f5cda11b7917662f585d88bfb341468d45b18b6233ba2f6ccd919dd171e66c8cf487a70f4c6654397872e329a2e2cc8d194d0fce1cb8ca087873234650434b85f21aa46e742f985f217f46dc42f985f20d2c1e183f31ad90be617c8da2869717141a586a71a6517162e086a51a3917062df86a31a0d16fe2d886a119e116c62d8869f19b516c61e985ed19990f4e1e985bf196d0f4e1cb83d319450b06135801306c20b021cbc3bf072e323a2a0c26d0e5215022d6c92d0b6115264ec86bc8a5b291440444b394a61b22208ca530b590ac65288992855f0ac415742db88220b6a248c4b309210b6625982d8816314b4058417f8a9205fa0a1c549028501762a4805c856f0adc35742cd856e306416685c718610efe15b83bf0b82306a299c5330b891aae35585c48df33a2c74e46f59d123a72377ce8b1d351bb67448e9a8dd739a473c46e59cd239da371ce3908051b767088e288db3384c71346d79c22389a36acdeb1bfd1b4e6e18dd88da337146ec46cf9b86376a366cdc51bb51b2e1f58dac85ef349c17b46c79a520bda362ccfb1a211afe67e8d128d77334c672400b8016330a35cc00b19811abe60c83be856f1abc15b8bf08d5f2fb4603438f9de20e3a1f6ceef071d0f1e7788ef487773bbc77a40cf819e32aa195c0cf1951002e067800b19590b0e1958c90819f1abc1dd83ed078e033c1618c588d5f0cac64a46ad8656324a1c7cef3071d12ee77284ba8b8b3b4c2e246299d9e18a2299ceab0a651aae75485328b6f3a9c2db45cb9d4a16da201ce4708050ffe72283fe84e7390c13985cb1c9d09ce1398e5a8d5336d42fec2f91b3d0fae6b983ea87bb35c41ee43c59ade0f122eccd6b07850be61f985fd0bb235a417c8d788bb317646c345fd9b22364a17bcd3905ed0ede69b83b686b334d41ac45eb9a620d2a1f9c6a707e617ac69785fd1a7d17ae2f58d4c8d4f3464352cd030d4733b4350ccd70d3f33242f6ccb30b7f327c1e9c39719150efe61782cc872f171c2df83d3077e314461683968b7f16fc63e45c7982e17065f68c02857b2e0415e441396fe0af21c7c413071e170477f438f871e3c1a209c4130b8e170477e45c7871e3c12299c5331d7e171c75a45338a663b222dbc5b71d7a171c75945b78a663b1a201c4030b96394a201c2731cbd0ffe1ff85cb1ca10ffe1398e5c87f70fec2e58e4c87f709cc72c43eb87d60fec17c8d8087f717646c743eb9b22366a1eec3dd07d60be46bf43eb8bb236321eecd911b310f161e283dd05f235f21eec5d91b150f166c88d9687870f0c1e282f91af50f162ec8d88878736446ca42f785ee0f0c2fe8d46878717ac6aa43b788060edc2fe8d44876f17ac6a9435987fe0d642fe8d4286b317ac6a8434b87f60d2c2fe8d40869717ac6a7432b86560fac0678c5507890cae2df8c80859b0b341ee83c3076e314a166c5bf18fd0af61ac85b7057a0d2c166832b0bd9106654385190831173e00087fb0fb5172613585cf0b910216135808b010917c654285190be116ae00085aa8d3b129c540453584da14d2287c26b011a0d54042450984d61422004c0090a1d0aae22182aa85f7001417d469b874a2b9c1d3469980e2))) (q (q (ReplayFast.packedGroup 6 0x128649e8b1f128511d63908a3313fd03160b9843e806f2a0430e803708ea025c2a18a810a6e14f426284dd09c60314540826d1416128453e84a5092e127c5418a85054a001c4008455123e168c32988e700121e8a062c96f010608d411b80c50f5229f24b7c15502b629ec4e587930f8629fa3e9c7ff0ce11ea624b82a48f471de43e745cf94fa012c15181da88e3282c4ff4157826e0a3c07d403782ae025c2a184c509ba138c01b446994fa075c55481d883f7056c149823483ef1844051c8fb11c902761a28a90806f00dc0d28a7c806f11a4051815503ee055454081fb0f3a1ea405c8161089a26bc01b89ed13e624ec23887ed11ca23f44d340378f26110c4ee8037013907ee54086e10cb21c8453f41f782b629ea056c1f703f60a92051ca81015a028c3ce85ce815b020c54082350b12173c53d829281472a0438a80a301060ebc53d80ad0f46196c2218a7d0e36059c32589e303a9173e54086e10cb21c8453f44698c3a2a02056c0a3010625bc0e280ad089905d614d823482af025c1368543150214dc29e84c509ba134c271846908ce117c0ab8a7b139205540ba89cb13c218743c9417595020a940ba89bf02c211c44ef87d30c4a188c2e7826293bf27743c989ed12761fb44d388fd13bd278e017844c93c327743ac8a7c93bf27cc47249dd888607624e5c72114fd05c6021802f03ad05760ae817115212576540844312ba1e4a4e4ca81010627240ab8a7b15021e744e549c9846a162430e89c893b32a044f984550dbe19624e4c56114fd173e3bb82a502de05c417a84490b9e27224ebc6250c4622de45b8262939f23f4479837e82af055c4df848b02b605540bd815b15020a941468235139e2a140b98a7c82af055c0aa844d02ce29f23a6c1730e99273e53f8a0b0e2a000c3e88a331259272e4e5856114fd272e30e8a80939315ec30e88e282af055c22649c3946227fa4dbc79d0f461932291c523088607523e9c62508a9185e30b87d2936728cc32046778ce62c4433b49b191f6239a05cc235017208e22d3c15304c9016602c85a7150513d654384f5085626c42bf44f5950e140427a84f7040e0d824d8c3610e8d26a61f883f911d522fe0dc83bf117e30521bec37d15e20dfa4d3c353100b14041bf4801923e187447143cb91fa10341e588ea8ec329f40b681df03ad18363068e870df2253c40042c3900a327453e8a7b191221741618ca519711b8e30688008d5b1d8437143fb9cc21d841fd42738ec209ca2ecc8050d59170640d85d8878b206c1e242bd900a0af42e08d2087bb206c1ee46cb90361b2a195c8050655267e40282c2872f0af44028396819f201406742f9900a206c15e82f88b63201415e85b08b7f201415e85be86970af4402881b0696378a1f9c2bd100a0fca4c9c2bd100a170468d43bf900a0af41df41b9900a0af40dc46bb80161aea355c60d0d5514ce30685328b6f18342db45cb8c1a172a375ce610dd51b9673086e487ff1d841ff44038ec238ec201498f9cc239924c1ce611ccd242e48586469303049c01e810492ff185c45688e292fb0984182897185da0e7a4b7c1bf008607124b6c40d123e246c541896b85de0e7a23cca8504ce1d5c3fa843885eb0bd423c410382062a94080489d913a227c1314969829609924b3ccff050a34024b1ca870e4228d4320495d8e4229fa4abcc2b0d0a30a24a8cded0a620b323c4ca810e422a042b087c3164a1e224a7ce971d3215d473e8e80928b3a3447f8e8e87a70af44028c9d07a524e648b88ec926f23cc47249359b7636746d249339ba6367434f4931897618a428f8910925f1a0c59385f6856f1f0c38f82b6901326d4404492d8ebe177c347492b92f6116c542492388020d3c1cf491d8c42181c3644919881a247c196490d894a12c435cc9ad1341002e40286b91232326c48a890d00152466195800a922b21746434805989a0584627460d8c1a2a144028a7c92233bdc1c7490d8586033a484c6170bc6165a482ca8505de127421f490393e21972024c049006a00ca164c2c9150924066d98dba91ff263c4c6826691e30fd41fb8a9091bb23f41f881c291a30ae42f483a2919b103448d83a8895b12b424f89a091930b9c1d78696917f30ac0958c28917b015448f8a8291770fc41f446b58d6a22de3f0893a91670bbc20083a88c37185c30d82628fdf23cc3f7405380a622be01d8032915319d40ff866e848f099c3bd87e7048e20c2453ca350a4e0ea233ec67d0bbe19e22c8c2670b4216420e7c67d0bbe19d2023c035008e00ca0e6c1cf039a111a284c5e30a11226e4db882a848320ac120882891230bac167488b85a626b449d46898ff6098a343c6890d0e2a4a405c4331016099a444c43304ce1f9c4184819903220c219fc33f04c907ce65781f31961221e0bd869290e733fc3b68d00882732741e142cd9bea382470f42b78bc617da0dcc2b703720b3215ec413007e0af2437cda51b751c1665787051961218e08080fd0d32010413248619d1a263c747485f8202010407e485d995e079c65843c19c2a0f0470b42cb950a0b2c572844690b739bc74048578ee2099a425ccd519b9212617785190751211e13a8a92907b33fc3b88d0084471a3411185f6907726d44cd42278fd626b4113483985da10fa41bc7df0ce1208e2568a7c8fdf1fbc1024821862a) (ReplayFast.packedGroup 6 0x2a1439682ef0189192637386489623058449d4b0f824e2bba585c06115dd1a6e1d980a10d352c1e1ac8d091a3d0f4631088fd07a22392582c35104c12c0e1a98abc96030e7c57883a0957b113446483a50142099203dc37f00f60e1a1accabd06b1170655e85c0876f2af41db46c7957a1b1a17bcabd05ed0be655e82f886972af41a543df87b20f7c1cf4aff8c0e23ec4764af9938e268227dc4fb09fe2a9a57bca8505de17c405a843e95e713fc1504aef807a1b22122c40d119a01dc521406d927a0914114826680cf019c036839e95db1b0c0bd89f514f901de1d48077073d2b9e28c85270c892b96302879f0f292b8e48f861d11e6239a4fdc20906da029c042484b9a1a27ec305884a95c327a449582648e0f32bc3838cb090ef371c43b8dc895bf39ac73747a992561ea256ec8f311d52b666e38dc902120cfa3d4c9e90f512b5605a8448959b278c4714acb9b8e15e46e44ac7950612ac02b832c958b1b0c3244ac38c460b7a560c3570c812af6696829b1a55033e0678c9d1949208e6ef83571bb912c6258882315772a0c4e38a849573140c5048382956f1a2c3488266956b29ec01f8293038d2ace01781c68e0320b4380883092df0fc44b74ab18bd222a2557c8f311fa27840a5837e85c30b841674aad950e0d843eb41a38346014a160c667058124f649e8b311281186630a861904c52aa65418057080e0cb2553c1e503c22a42551cc890b8a29ec65c8cbb10ba326c1e148f7854e23da51dca3b0c851c3e519870f141627fa550c7df054e19c254fc2df0f8618143ca47c19c3e38843048e010d451a063e086810cf12a7604b823495373a4c2db423b84762acc11e42d9912e2a5a06dc1eb03e21132058c2d905a902be05780b101b52a6667f82811a012a5e5048884952b1f0c1dc4a13942609da35fc6bf19ee33a2547ca0b1275260e479889711d922165438627165a18d240dcc1506ba06e23c1cdc7110a3722375c7d10eae140c5908a1d127e0bf43f682670f060e1a372c51d1526284c49e440388061baa1e2c4030dc90d661ac83c486570cac65e40cf819e32fa375c9830dd50fae4c18e7484e709cc70d8e3287bb0f7440d83eb1b5d2a361ee8daa931f0f746d4427384e6263a1ffce3707fd12c62588a7c8efb1df454147178e2e1b843ce865894cf0054533492d925a29fa029c0cb00a5039e07380d506e60ea2169c2d3135a20c239fc73f15012a2e38985d50e311e1e0cc8786858300341604a6b862229aa530c05114c1185e4528616951322ac3bb478588461e122e6c70d0b9a17742cb42b7856e29fa3c9c7931501176e38985db0b9a1c623a7c8950e9d17162ec85c494f30d3c459492f925e29fa210c4210846098253bc7150c4d29d6167826094e72a1c2bf84ee94e315fc1674a6f94122a1a536c41f150929ae210889094d338d41ff4a678e5a2242532c6b10c91298e20383e88d5b1ab43724a618196066c457405980b229f2037c06f00ea08e216ac7ed05a91d464e38750922339ac3578e990a6612ec488851f0c5216dc7498e950aea39f43544a5f9c3e29764c78e3104e5296e3d28a5094b3261c747460191e618020faccaf03ea32c203ec07b010208e203cc07900fa08e252bc71f0e3a098a52ac021003e20524a7ce6b1cde3a1c37c86ab0976244428f8629129e172a529c91f11c5191e50b86468b132a042c48a518ab22cac32c43479b8e0d1c6e448559b6621546d84a4f8fc619c21a1cdc91b8e0d0c526c5fb15051a9e6e38aef1b910d1e436834715050fee35383fa94972a043de879b0cb5292648f866e948f26fc4d04a4595020ee458b863c9487053c1324a3794fe33a43058a3199e634224f7ca85093e111457389ee917f300445f46138d1e2c4434945bd8b7a29f2051c613014528b64758b1911c528ae505894294430d6c50fc50109f1051e21f8147088d283e1f880d30f15283645088a504c527f645285e70b2d27ee6878ce919e527e6451891b11c5277e541833315c6157249bc897126d2766439883d04cd23de47b88e49393011403080fa9207199c36447a3814e193a333c0c901960982178ce351d0a0ffc0d0c9831ce505d61778696806f00dc2a184c509c227ec0ba89df141a056c53d417593f6199c01b826d0a86131426e84d309c613844fe817504da115454089f90f4629ec0d0815513ee2724542817b114627ac54088e7081a0ea4178890304b6244c39f8a070a3905d604b817503f6276453d4a0d82c226f449d89eb13ee2392503c7a11376191a501c2b9074527f64fd84e1098a150c01b89f711c927ee30e8a8093f327cc4fb861d11c927de04b89e093eb2a1424f843e93df2a1424f844693d311644bd8a8493c7189431182628f0b06943c249e191fa23cc1c149df8fda1fac4ee46679502187433343a3874a2b8c1d149dd870e2abc1c0474d82920d041324667806e150c26284e10cce27ac3a68a090ccd1d3647288fd012e0e0a333c0370a86134c27184e1098a137433380370a86131427089f3012e24dc4b783828ccf199c53d874d112e24da3d1c191031a1e8c540474d812e0e043f684a08ccf2a040d0815b02aa05ec3a688a313e22724542866705e20e8c15c8a7f13971f0c2fb49c982e629f23a6c15513fe1d3453e496f91fa239246ac8d504ed1ea647f800304c91e8e3ce86db0cb1)) (q (ReplayFast.packedGroup 6 0x2c4c29248078eee098a2c8c3c5100d0fb6504847487770eec1f64479950a164423c480787fe201a260c3530981106628c8b59083128de51b8b78956f30ac55b8c2897af1f5c57d8bd697bf2bec277416b82d62a425eec1b907852f6e6df8bd99baa2d8a5ebc35b09812f562808097047104fe615813f18512f4e6ce8bbc97a3383c7114a7594c229d2480c901173907e665781f919612ef62f58b9d16ce17ec6d9869e96c3335467485c08f6328f43d8459f99fe34042dc859e962b28d44ff489187d60f4a1b7c36f11212a86009800f16291d1630f87230e890b06009801505811b1e0ca8aa087bb1b1c1ee42f785ee0f72365c6c70d9512ee17b86ca878f12ec1e343bb89760eea36acb610da92d965b08dfa96c72d846fc432b86562d92067c0cf16c90ede69283b6948332ec5b145278a4e2a145208a7e8c570fc431542459236091254aca9515012e8e5de8a8096d31b845b444a7894e2a025bacb75150d13c62788a86911f2e8c54046fd911e1bf216cc2d9150d1ede14d87b697432e8454045d5913217524fdc0c913f5118e2318a848eff1c74361877e80b7016402d416382c2058a194c2f506510c2e02c830a861b058418641538102054a5e7c1a107a52f3601e812703c6012c0394bcb8412022c11a4bb7985630a45db8814978f05845e349cb94fe17a44e542dd85ba0b3a5e4c29b0cb1264e3e188a88113026c04441998336066413045c1932617021acc16104690af615e8358978f26b43f5893a978b072c1314bc3922e28b25e0c91b1435201e73d8a851cd615d440346e38dda1b8a3efc7df04c5171e2ad85c6954b2c3c226464b838a2a9432542c385862d8a551caa316c52d9e6e98b66977f26b44d04ba18c0a1f0c5d142f994fa327442e82f88c1b2e841d442cd9c4636ec5348dd108060b34306470d88161c3254ac7090c322a525dec61117452a2e2f18a8a95bf287456f4837906e0b7a5ddc765102e099a5dcc27115b117f62fe85c08f4702343d14bb7800a2ada5dac1c702c224ea23cc1b5035e06cc23c42cd96ce0b3452e406580ca03f2253c7c3094d2db60f08b6c94cb0fac74245fd970a17f2385c70b14c92ece286844e972f322453d8a7d193a21745cb4bb19b762e725d7c7c30c3e0ee25d6c4b10d712eae47988e4971b10145c64911950e1464488481b9036014a5d4c281032d2e9e01e81c6974b348c1db4ae19d1a2b847474ba38e121e7c32d49718a32098420b8970974301dc0318a42973f32e45b14a97952e2a1a386c36d171913c628084f08bab17543864a67882e299c1304b9d9ba22d9a2e4c5dd0b912e6e47989e311c92e6617f8756972f0f0c2ad462b812e18aa5cac207041209825c9c07501020e8a5c8c15f038d2e3e01f8828885b04a4216470d8e1a24225c6c0a7073d2e2e38f8508971329a44034237846e2b2411c4b878ab6337a5c2c55b0bd92e0e6e88b671be924ce4998b6697031fac58c4b7f8d8200144ec4b5799be2d5a5bec35919be347c5abcce9146e33cc5ab4b7b9c12297a5bccd1f06b10226044864e8b4f0ea403b85a696ef29ec0f1804503812dd628684fd09e5201e37681a10dc7201c371458f8b1e20aa5b9c9c70d712dc67468b5d1d1d2dbe30e891f14352db6148864c94cb1b0c53242bb8c32098c2d182ba96d728743ec46298c5209825b4c7230771286e47988ec942b286c50a8a928bcb179454546a18d3e1a823efc7df0fa52cfe49285e90ce91646591859095bf1f743ec46fd8fc61bf24a7c3ff04e60f0637681a1129d0ef61e082651c2a0ef470b4a9b935a268a499cdb31b4e36ec4994927924e190a2c8c1af036615320e7c1cf0b21253e7428e6f0ba73a5c7408a9b126114262e985088d8333fc1428d008a9b2a143ab86690a9a1fd4360826692230d941bc47d7950e0d6c3eb475984de099a32bc40d00ed10565418415161a195a314c4170b55147e314851e8c1b1d641f58adf0c19208e3ac891087a71d644a7435d967e0d741e946e38eb21b8a350c8230d410af61ae8b3f05791b5641186d48a57208c295439786ba0e5a2d8c35d167e16c22dfc35d167e16fa1f9c35d07e5264e1ae8b3f132506e61ae81b88ab72cfc2ad46bb967e1aea005cb3f0016334c67344bb8eb212ea28fc7590a3d2d9e4118de696cb2cfc6684b63967e333a5b0c8231bd12d7e16f89a28aa3154433a47fd8eba1ff21a5c6110f290be659f882306ba0be435086a7069524c63ac853312611d163a283b896bb2b8413788fe96b7140c04b837c96b32a1c1bc8207082d2d5e6858cd50bd92b061a98ac0805f00bc19c4b558c7620a25a9c9af0dc2266a5a8c9bf0c992d3e3588a8e969b247c473459f84fa2a422c3c59f0b0d2d2e2f1852494ef2a1c5058a76969326b44cd415382a6030413247758f861c243ba4b478062017c2a74b45817e02ec0e34b43827e19e2353cdb10d4e36ca3acca7f0eb22a1476f8a411dc11d6676f85271dc1036e3ac80db05490a16142828104c92d060cf8a7c967f3314663872395021c8c53f487d9b8e21f46e44b3783423a1259ac44d07012cce2fe85c0965f1a8c1fd4389889a0d4c1c44b1799ba28c245fc611162d0efe1ae83bf117d2c9e4798b25854e070a58fc98f1b7d2c764508670963326b44a149578e221c4c13143bf92ae0efa58bc7a50ab1231e2f488c6962b) (ReplayFast.packedGroup 6 0x187447388fd012e0dfa14bc1610d6e071213bc017002200543148a82815b2a0405684e1098a134c2a18afd01aa025c14b8a0b05a203543f68a810e2a187439f891f1002239c4f888f911de27841d983b514fa067438d888b137209dc3e387790dca12845158161137e192a13bca0b137223bc47c8a810e2a196c21d877904ee1b9214bc2970c3a0ecc4f088cd11cd0a5e16880d701aa1fb4540829714fa2a0c28d841711c627c4445451b95021c5439f819d135a1c6c50589b9125a2a3c35886b7125e23e447787790a361f1c49080090cb6252c3978692925f2394414845503762f245c78bb4925b282c58c42778e5e09da445ca0b15021c544fa856f02f629fc49685610f861ea4349874d8e5e24f2291ca810e2a1e7c29144bd95021e5c3de865a852f282c00089e30d62222a143ca7f0f8624ba056c09710f2138426284d309c62a042a185370a7a2bf414b80d501ae0b4414387ed01590a1e1438a82852f0dfc47e8c55002e004400a8629150502b6540861d123e200447389eb13c20a4c1d980b9046a0994588803d015a26fc4de864d033a29f2143ca81050e1c8453f4287950218744fc823717262a0430e823714fe0a5c3e180b904ca29f40ce871b009e129425e84d71232075c06183450e9a238c0bd8a9113e20a1a62bc293007a17d262ac91f0c3a239a43cc5431502187449b40b5816a169a300c9ad10510bce300887905e516ae21485aa8267024c1fa813301f5314e03f80710749314604989e08827176453e8c9d194a104a627ccdd14fe33e44254c4d803e0064050844d0749312e3f689ad10510d461a882ed0d2d031e1d980a1024a031a624ca8305de100456380a71041311e2008c4585de01da621c5a70add2db65b68a7a98833a5c498c5cb1261298e1f88a62987f26bc4cd4c3d94f6078c01e8bb4850f0a1c34945c199d61702325c64b14f530ee3b386fe97eb36745fa4aeb95060cbc5758334983f107c35c44bf868a12fa5ccc7fb0eed2d5e54384550c4d1dd638487750e7229ea0f9c00d06c2023c32741ed995e32c453e81f303d926ce543872113652ce605580b708d123d639086408c8f0d5c1a781c28baf11344ee42778bae09da2adc8f50c8d0af61df85d9194a2e7c1e1855b16ae335415e8ce8949f1c8c3c9487b949e098a38eca99176d18063ad887b05e516362c6861d0c02226444a86db14fe129c3f589bd0e3a2ce2182c401009e015418285a68677167c19d809c867f0d2419f47df91e6070a20dc41b0fbd0226044826096d3053c19c4089972a199c04441318aba04c4196428388860a0a019c0cb00651eb630e87748a1f1eb428743ed912e0fb2556c52b0dad1dbe3b782668faf2e5455642c585520b122c6c58d05b229fa2c6c7d70a862bf42c6861d175507760ce871b03b92a5e0d18260813b33fc68085b90d8209f41a0809c845308a458987e48faf1f5c54b8a87112e307a54bc7d70c3a2a5c20f8a8517322eaa54bc61d175616363f5858c8faf2a5c20083650fae10a421587cd11752a5e16c8a7e8faf2a5c53f8c3b0c3a1f0c5cc83ed16d21f5a54bca87112e2a5c53f4c3b86ca10044de88f30fd6129454285f115ee0bbc28c8c3b0b4e013c6184c3b911a2f025ccc7eb173130e65f88bd892eb19cc109897488af013c1a2833883db07b4132413982720992228c45708a22a4261bc0bb046503c607880b8986b246c30e88e284ef09dc5494c13834e304a40cc32d067221b440c4c33816a02fc234428382f6074213fc28304fe09923c3c2070f0d104e2098915173d2bde542851915ed2cae341868f165629fa618c32d067221b44184a5994b23a32617c0d5065902161048084985b024408246b38d6625e449f4c2791521e0447f4149825e05241994c258a2e2a42611ca850a3224125ccc9bd16721dfc53f4b399672160c1534417923e103425284168b1b187406e89bd16721294206891f105216345938a7f0efe105e5428417060525d64b989751731308602c80570cdd2a8610382090c5d105e5428055009e247c28c82ef15422bdc2bd84170489307e30e8baa946333745188b78882717142098a40872b1f0c1ca4c1d950a14645504c1b825e052419c4c19825e05241974c1781aa0982609c1a504c107be20083e883d307a40f7826496bf1c543ce863c963726b45af48778c3a2d3231ec659163618f2438c79f0c221962367cdb115061b4c3678dc71b9221dc6df8871131e2764608cd09076d2ece2f683bf172d2c8e4838b548cd30efc5d08c0089fb13f45d944398cd22c8c21c4bdb931e2f6a607c279032d30364d689a09817225444c82df133130263428106980f181444747638ec629fa1a6c19b069930162f4868c980701f4132477d950629fc384877c97ff375436a4bfd9666182c5b04bfb96c216c43058b328bff177c2ff4bf98fd620a25fbc7eb10652fd65418db10bf61a825f9c0050ff92fc656c826f159508c6118855286df0c3c1b74bef93b2000c36043c78bbe14921c7c3c7071d2fb63cf834a978318745e0420b841609d25f5c5e30cdd1df648f87c30eca1df22abc61d0aad1df654184330efa168421b49b9937225cc4a14a63819a298a5f4ca8d1b7d2ee601e81c095e72ee4565429d853a2bca5f3c57f0c512f9615c8b0097c7147454989b9127d014e02989fb04c12f864908a3a9627)))) (q (q (ReplayFast.packedGroup 6 0x5ec2fb40e381c603941bf4a2b8b42170a096c27b025927361ad8a62801327340044911950e107c2a1891093af01643b04929883a28ac132400992520022496c92d10611b0e2868c248607275c18141b1836606c455b464f907a29fa2fcc64f14fe1b0c3e185f886570cac65780cf133e32246438ad71961123e4df848e81b32a0430f80d8861300fc18448d391a629ea1bac37706e91dd63e18774953f1c8454f42bb85be0aea20cc419150d2c264518b1495d7097461d41f3841207ca114c31316910896112822895c72d7c54044fd89fa2a1a438c87115010a761fb829c95ab1f1c5f049d197ae2a1a260c4c1150d14a625889d089db2a1c29484ec8c8b2a1c3228b3d0c4d20964128a80810f032404340c78126031a13bc8ad04ed294653f8b130d2516ae1b585aa91272944540480d862a203231ec63d1501068e18b81a286df10941b745e591261792363c1910d8d2b4e455867095a3007400c81ec864f008c00f81ec864b29f4193832505c61c6c0eb479993821e6250bc2a716dd25f615c897c866f00fc07e4129938e2a6a052c9c7163500b6094802d014900e619b803906591ca63948a7a8b53149c2d445919cd6164247ac8f5150d28465088a1715252ace3ab893e8d632e543584a9d9152099a2c8ce010df625442c8433595060cd4555833686eb1fb41ba835912752a5e02180fa8ba739ac2e94a8f843e2f12538c7ed06fd174e73785d293eb1c5450586448ba72a1473d85750ba5275e1898a828a77013c0ea42a18a760a824dcc3f1011a26e4081838300fe25a24dcc3f1011a0dfa142c28502be08ca4b1c4330b1e1fa2170c2d105c124b6584882c91a71c6c1328ab303a9232e13385790b1d222e280835b06fd21e64468bc09077301c540412d854604b415f40dd8c3a247c06e48258ab22ca41dc47d385061f3e56881d28f3b02543c2c3b3070504ae337812b0cf51c9e206840111c51bce541804f13922baa372ca871146258a35bca7104c11ac64d98a7e8a371f0c4e68be086072a0c200830289c729fc3ad87090ec5134e370883a897f22945e144958a0614043224481950610342bd8aab066911c6206840511cd117e56a843e88771b8453d4331982600cc13042db9196234c549428f8fc21f4a13bc727121109b64b381ec83770a3c13e823882cb1c54238416382c60b5416d816482d3217c22640ad8b1a2a0a01bca81006e29ec30e878914fd017e0bd82b6806f2a0430e84e3098a00dc2a18a81015a07dc02d81610526025c05c8bd509c214dc29e893711c623944b7840d13ee2abc1bf8081030609943f689c9007a200407d8157150600c40b4805f0afa2a445758495097e0bbc1988a85090225ec0e089bd127d02b64f989f5115a2a0445582de813729f40ce849f119216ec0e6405d9772099202dc293153900de05684e1098a138c54085430a6e14f404d87ed03762a0c372803709162b4c4df845f1416016c1368a7c80b7187448f8ae31002239c47e8a8f0d6e05843588a7d0f0a11541348261011a2abc1c182d5054a0b5c148805d187a016c3b0844c84db00dc5058467137e1b9449680ad09c2138c5408a610a3609b43c2827702c2275a01bca810c3a00da0e6ca7d0e3609940b68468806f06ec541809b15021c5427084c509a6150c57e873f123e29f440089f113d6239c379879d0f9e00ec01e80370766314201bc1bb13d622b43728a7d093e067404d87ed015a138426284d315022bf401b8261011a2abc38d82650c961d842de80bb087607323e7ca81115a067438a873f0fda26dc39e89e10876024c445812f0e351bce540854305821962372ca8503762a0c04d87ed15021c542a1861d0e7e247c471856b11ce27ac21dca83087623bc47c88ab123e26e43bc86e512861f3c3588825086e11540e582ba88771f1c21d46b795022d7c37986b7151d0b0640086e70dd2115213bc27709c2131426984e30a860b0443c8261074a00dc206809311ce037447e8382925b06ec5418a810a8624b2515c093020524b64518800837729f40dd88ab115a28aa0ddc1bb0a8624b2515ca810e2a29fc16f84a6925b2a0430e88e28abb18bc54b41bb9236103404d87ed15021c5427084c509a614dc29e8afd0c3a1cfc48f8921122606ec5e488f905361e7462a855d125a024c01b492d91f2138404d89131242247c540861d081a1fb438a84c50a6e14f457e855d011a18bc515892c837712940ce87ed15021c5430e873f1242244c5e4829b0f42310c540879d053606743f681bb007a078c3268a0b105d3156252819d1885157647d88fd094a06744f080db089a00f402789c90c9a119c2ae4c4383be2bdc28e8a0b127a250c4df8296905f26fc61e41bb905e1fb4540871504ca29fc2538a7f0f861e84490840d0e2a01dc1778a85146611341d282b9050e1a3410f873305e611d40dd8454905f052c09788cc837706ec4174bc98ac229fa515c73f0a3a105a04dc09b11fa138426288f3012e0dfa4fcc4550e1d026e04d88ab15021c5445682df13e903de07b80f90c9927d62538a7e8137150c4fa88e4810f026c04349f58c3a2a0213bc0a1014e09da497c08d020521e627182c1076609da3d1c08d04c118a654281df03c61c6c1738c428583029c160451b8cce29843d1826084ef00dc13040ad95fa150c26284e110f202b413b8a81123e) (q (ReplayFast.packedGroup 6 0x18c431f879b0f5608241038a7b103609841758d1516f233a41498cd500a201ec53e82c300ae12ac66e876119e6342467f8d0110e620f44b382110ee60d340a484ab00ae0bac09081c90672192c19f889a8293234c2a785bb03ce32340a487c30b42170c42085a510ea19ec54987430c8505260a4835314e90d3653e84ab00ae0bac63681d70242078c0f38ac7067232344368a2a82472a0c640863f0c762d341a68a7f14f608241038873107a048c5308a7c8247048c130434d9a1233cc1618cdc86972a043028c810c7e2d32133cd1516f20efc6008a810c0a33a453f8a7b05261c8c640863f0c7629f41618cdd19e6342467f8873107a0844219812311360d345ca4123935a048a120ca7f028a0efc600872304822a043028c8084b70efc25c8c00848305141df8c010f3e2a020cdc519054a1a5a0bfc7230cb505f6434886715d6157c37f414595462e5c55d410d91f621cc41e810c81530c6418d8b9480a329fc540805105862aec5cb83bf180218143e18b950e4634544478c8116f233543d5879b0c7e18c431d8cdd19d233cc6848a451a0233fc3b9883d10e618143e18001132a0b7c2f180a8824720ac41484330fda0dbc54140a9848220ac133887f1106080c549825b0cf50146054805114f902a653d872314fa0b0c55d8a81172e0efc60087c30c0a02a44e3895f12ca2a0c2fb880d0cca26c2054c72314f601ec1618a8115762e5c1df8c0101521464065803b0c0a1f0c6748353024611c431f865a824729ec30287c30e460a7c1618a7d0246046c68a8ba1028a2de466a8725162d048e53e854f0c5204940508122821b10cc2c78888815329f4540817d14fa298454087c30e462a0c4928605001e09a400680a90e0626b45eb810d133505f6302880d123626c2086c6e7141902a64738bc3097e18fc45082df069501ee05484e5098e2fac08682c315022aec5cb81b9182a0efc60084d50e4623ec53d8a7d14c200ec302819b08fa01ec53e8a6108fa23ec3028051033609a44d6899b0dce05f447d8605123e239c50b83cd012e0dfa0beca83101a26c451c817512da1cf4301407b950a01ec53d8a7d14c211f43028269101a26c4336829f02fa23dc373892682fb29ec53e8a61007601440cd89dd0e7a071c216890d085e2ce40be81d680f72a0c48f88e717ae271c1e68a4718160b1c03d417d82fe05f2301c11b0a9d0b1e011801d0bad0ace3f38977128503ce598860280f729ec03d837f0e3603cc326410d89aa139427484db04120acc5ca810d06f10ace40b82b30e5a0b0c5428a7f15021c8c55d8b9703720efc60a8c010c0a320431f89ad18f2268425882c708e20cb2646ccd519ba345453f8ce919e62de45bf8d0899170bd40bb47fb8ff62df2392ca7b19fe259c1088724990b04bc0a583a8990732945cf4beb81d22a045f583bf18021814644899f14f62e5468a8a7f19d200ec5bc87c314fa327442e819b194a2e7c53d82930fda1c8c41d865b19aa18ec31f8cdd19e6342467f8211037e26fc4144beb95462e5c55d4b7d8c322fac1314add854e2b72577cd1517492aee68a8b7c92f70a944ee44538f8a1d6a1c3ca8504ca11341738387029a15ba171c2e705c62aea228ca9108a625ec2288a84825704ac0804291854a1134148813715dd320654087c30cb5307654284ab1839262667b8d0c930b26144c48a9298ff28a451e825697632a0c6d885fb17610e9603a8081074900a6014832c8a130634153850896b728245ad4a9f85be2d22289c7070a2506060c0817c8ba31e7c54f85d104ed242e3d5890a971722645c54c7d8a4e2eea15ecc9d14fa29ec64482bc98f71d5c0bb4c79938e268263bca09170131d62048a90934726b44d14a1f8a32287a639c161127d13b6543851909d931c63ab82670fce2c622c3c5870fb12b1e54182eb158d31b66368a7c98df1f9c4964a9d8bd21f0c5f0891b04322a72111ca7f0f8617a41114c6d895607425e3c13b01f50b7616882dc847b08e411e8503178d31ae5418db315b21b4a590c059096207424a1c943164224fa51cc8e716762392493c9ad13351c2e373870a8f8f28e43e389c5124d19163228a86857b217415e4c69936a301a633c45503ed14ee53e81e30a75319653f87211395318e53f876d0f6531863738b2498bf0ba42404c5d94d22974448c4031121316e13f8c5b04fe09e424b4c5b892e09ec132478581261e12598cb311055316647c875a907320e45424c559d0a1bbc62045d39d0a174a628ca810c3a1e4a142c3af050a1132621c68b0d22202a61dc0cd0c3e238a612c92507292e6e542849d083e17c2555c2a71735205e5ca842906f1085634982150bed084e30e891f042510f673d843d1cf91df653f877d0f86205a0edca7d03b22aac0ed4c078dc2266a5f0c5e912361f0c30e86748eb32a0437084a68a271c143ac81ec887322ac4568513133505de21c8a8482d705dc0b54bdf82da09925ebc91f15fd2cd605c8b34979314641a988c88c8b282c3224bc587e224a25e0c31b14c1288628189eb09ed128e20f8a20892f125c2518a9082d305a41c14bb99506102c1778ac696df39ec4a68e7c903f2a0c435881e96bf23cc5fc4b3d94ba2ca62988e1e8f1b150c18989cc8dbf1b7c3c64b15876a27da589ca8717be13ca075cc0101d52b5e4718a2d11d6188447e8928956f) (ReplayFast.packedGroup 6 0x2ea60f1804f00e52bd64458cd5189d26566d289948fff2a1c5ca89d0874f098c50687ff0eed0e861d08af5074d2b1613182df158918e604c863903e52e8e00185a697331e843cb852e960b23ec49c45eb9b4e17aa558c1fd10591e1e5418195032211545cc442b88561e1a222ca8508822bec222435586aa2c1251dc7c3156103060608c368fa7271451d43ef8a060fba3aac755150d06a60d48a7c8d1f1a343e9868e972f3a344c58e8e95b314646224a4d95b229325b2cbff16ca1b52443ca7d0b76078c221888708d12de65ee8b848a27144c5c24b6797b227d45b2c6a71b750cce1998ae9065d2d8e1498a7b09a62a02017c045005d2906206840111d50a0e34682831655058e132803d02c515de1f88576898f2a0c00b80151042131a422c8451061010638d826500820702345c72308860ee21dfc3bf1482327409141d183a229f233ac68b0ce92ce607e81070c0a1a142a844f38a06282c2794b31973e24540dc4b29922623bc476435d970a24541ae4b1785d20cd2581c9ad18612bae541862f17712b8e3c98a7a8e1b1464177870c92d714644b54acf812617d2563c51908160bbc5804abb86a614645ca874295471fb42c14a8d92363082278ca870a3213c253ac8fd18ad29b65d285c294b7048c5c24a47881a245c1174a458fd623cc4184a1f943e29f2515c0db143f07640ea816d0096113227fc917114a238a0cdca8706a6066c27f84f6943333a45c245938b2623ec4154a07881a101447146bb950218742b041dd893e0772032c06b00c906e60dc8a41193a2f7224dc6bb093523de2e285ed0d7e222c47b4397918e0e5a4facdd716c527a66eb8b648dab375c36a4241951a09024d8ca8d1b81263e4c78240932b263c6e043b79a160eda4c9cd0b16f10cae1958ce080170cac00540cf819e33822f6c0cf19c51716067800a86bb0d742f643bf877e17122ecc3bf0bb106e60dc85c491a7234c53e4991959e2a0c180817310411dce00a87728947150c2514155834a05524b6c9f5150d24be30889b08ce72864503415982b22a0208ec0590886047433946978d2e29f238fc4430572046c33c444f889e2a1a38cc5e30e3e1c62112c22514fd21ce48d8a0d11d9212e47982a70aad19a65068c34851f228414744139a2a32741958a7f19d221cc33482f70826212a481c8ef11cd126e35f849a91ef2e9417b449b89360bda425c84b1749231e0dc85d8911729fc674860b1311220e0928093020d212e6718cf7109521fe20e810690771f0c41d4875865633540058ce10d7d21ce6748a7f00161b1435f860b19aa3382216c42d08c520f615c89708b7f271c35c40f18b7e03c234acc2b0d2a30a240dc8fb0c2228e20f9c3f90201004e00981f28fa729f4221817b0fa501ee03d8a828b83025c28081fb840e07ea078cbfd0b8103b620e80ed01e1205e4e282f28a13016c149815f04ca107428447c18a2e2a9a3d9c82d10561fb44e7442b8d4a1f020bec43302fa1eca0b3c619132505663708ae282ab05640b3842b02a91f3e48d88ea8f63008400f841d1205175e1a985d68f5738044a847879bda1a9459447738f9a24ba3b2ca7f0e121f0c3b2476d9d1a3a3c4c689e90a2629ec42e8a7c8e871404383c44f006e107c27c469f973a2d9c353869e8dff025c05c46d195a21c1c5bf46cd89560c02336ca810dc219b232fca3f118d141e4b9827487df282c58942a18fce0ed432f42958a0e0a541f782a08d2f0674011801f0036127c0e6466d9502184452d45b394da308a2cac5950b651086542842112090b8e62f8a8284a7113413282e3075106be0d781ab035a094c4a3824f0f522642332c76d14fd190e1a98a1e8c0712c424f899883a31f3c0e845d3883e266a2e1c2411b3a263a2d2c1a118a9163e7428c408ad339ec37685d286032a0c20083008abf049c284c03d020d139651a8c04898f2a0c2038ac6897f2a0c1748311065912e61a48a828937313c5d24493935a1f84414447d98f62a12229c54311d1113e2798afd089d10be3ad84530f6110b6249849b1521109e48f897e878716c4674436f82c20bf21a6c79b0f562a4a015ca850a3a15a2014c02b00510d2e2d3844885a310341e58a2d0205099e213878684b7077c0af8ba884831b3436886a71b7d08c641089cc845f1464581405180a230540dc8aa3172e2aea0dfca83123e20041188b7c828b34346748cf68153244c271407b80ae1294196405180a230041df8aa3172e2aea028c07b14fa29fc53d814500f62a0c53f8051150a1c8c1a580a916e505165308b9515062a0439180010f86181432d84a706960b7c31f863b0dce142404b83f11896222a03dc14519d20b0c66a8cdd19e634545bc8d0919fe084453d829315b629fc54087c30c0a29f4391865b094e01ec373863f0c76090453d8001172a00ec40681bf137e08ba120c2df0a12079c1208353058d09063f6860083cf29ec14986c1007a1c920a4c2d1058d051653f8a810f862e8a028c05114fd048e1df83c280a3014403dca7b0e462d04253405194f605141df8c0104823354103820915021814028807b1042096c4d88a7d06a6246c02b8bc90d3614644b6871b0c0501ee53f83bf18021c8c5418267069501461208d1516f2051453f8a81077e30043028ce919aa1c8c0918145077e30041208a7f0e462a043028c810c76))) (q (q (ReplayFast.packedGroup 6 0x46435d40658a6218f47008e0d1c46263c29586d9150a2a0c25587611b663b3473583c50576042403282cd07e238aa032ca85150612ac6d981e3007a04240eb8065059a264471542bb950a0bbc73e844d119a22cc46888a91c562dc45c44119950a0bbc1a98519095626b439184e9141611543d787310e5e242445b409f811a1c8c25389ad150a12b430e8059011a1b9c2d185a10f8626b454287231902046420f809f141a1fe416f83ef0c2e1dec398873b0a4e29440bd8446813f04644cb8a85083e0234391861d19021dd402c87610dce30143e1829f0a320d4c15d809f05de307420088b30be20c4c65085a70aaa0b3c1bb89c8813f0164653808d0c3a06dc3ba8a850ec2168c4888353150a146420f8c050e4618743e1829f0eea1c5c4d68a0b099a11544ff8b990f0a10541c382f5007a30f423780650fda027c184430b8f0a0e1a184c7030d6d0aee16083788233023430e86e702322c342d181b710ba0aec4398be10f4e0c2a15dc08d0e46187464087a10e7e34546748c15193a168c2d08ded180217642e2871719120efc2f686bf1b3a182c0a286cb15de263c29580510c7a369470085311c1a1b6409088590d7104862988e231c023a7c37385fb1bda39f46008db11b762e746fa87ab1c120ffc2018121045e3b344488e6b0d4606845fa86e306122fea117c4550f91048671582c11d9a317208cc5a30b42023430e8775150a01643318119093e12c45df4119980a1c8c30e87c3053e26b43b080ff03a216ec0bd85250ebe1d743fe880b000a00fc56781cc822f153c0f181df1792323408c892881ff301408b810f02422c3c08180ff045e026401f8a0d0c2e1fe415d442f95062a143868c1d15d51046255876117922b1c205841d045e323401e844302220a7c36441dd82da07721e1cecd078631745998bd30f550c2e12685e90f861c8c64087a1085e31fc3464309836225120dbc08d135a23cc3f58b5f10621f6c0db861d0e2e0c242ce84110616285c42186e71535156e3d089ab0ab511e623c87fd0f861c243b2876308fa178c344487b90862662283c9c1134a141a193c327176d214e38a870b13f2072c2534825904a26da426c1cb1335173642c89a08b23380460083bf02462e1c6f68db3146e2fa45ec8e0d0b222e746dd8d9d1b4916b63f588f30b5906be4e38b1a811b06bc3f588f30b5a06bc0468a850eca2daa2d6c20303fa26b4419456b938e21ec4d141af835e07f41018353135a13e441587ed11fa20120d7c08d06a62a144d681ae89db1de4339851c87df28342e641af94fe1d9438487c318f9023653f808d035e0fbc1a985190e850fbe4d689a1109a214c1f78a890ad62a7a1f7c51909810ac6509870b031a27e20d7c4ed06a60fbc28c808d00b22a0c25582ef035e0d4c28c8742835f26b45fe8b531342266c53d81cb033e1d844e889f908aa059451781af02c216bc1d48ad904a61cf401e81c705361aea0d7c9ad1506250445b824f0ad614a420689d313b62b6415885ad035e0c2a2d7c61d0e4d14b622a84f3061606cc2d7852d06521ddc4f185cc93a3146426049538c3a2a0c1a9847511ba238c3938af7119a1bcc22647af88aa27e439387ae89db1c2458484ed15f61302276c709161213b227fc62309fd23fe61a89cb094e2294547487b922e072c3738a0d0ff22b323bdc5e713fa1cc434744f984062ac2046c08d14fd111e22384f391fe1dea166cda50da614ac58f8c2d0dae383416644a38626298a046c08d13a21c24584408d94fe274404687eb18ee1c5428c836509e630dc4a989ad169e225c51784f90a32128a27ccb491342072c11f8a8b10f508fe127823f109a14a4194852d13a9023628c8c9914fe27444d684ad0e2a14641b280590a0213e43838b4917fa067c3b087c30396307c3df83f106ca187422a829f02d2026404682770e5a0b7c4068777109a2a0a64cca7b09462d4a3e4c7c91932155a653c31b0e95326647788db096a05925bcc5a3142d209664c882514f51b363668a828e0b29ec643870516f1329622a88e4902f268440b883094370a9c50d4ca380b205ec0eb4ca187e21f3418981ee8b9b173413146618cc21c2453f40a9924202a263ec7d1056631f427946618c221e7c636865a81531984054469f8d3e37d2598cca51661284e094878705bd0b6e16d8a12874f0e9c4934825833e20921d3c1cb074d327e3f6894299371fb44024c998dc220922c7ce7b150a39ac2ba89f903421bb4766858e97db1c443738bec992f0c4c2444c95973a27a2538c9430a0629c2649c8fb10e532464d6899a9613282c5844c8f97d230b231ecda516cd171e5c385c68bcb067c31e441b8bca106a63dca8318f62a12646c54f03c608ba63dcbb9183a20825b3c9b116cd026e28c809a8b2726f42c94c79950e146420f84f698db1f0c53f4c5f833e21c262ac0d3008d311654285190e5a1122097c12f02960e82475c8fd07e223aa620c8fb135a258a237ca7b007a26b453e81e30e52071c237819f133530de44b89fe985b24d44fa49a98e4631422d2ca690b4910ae2158a5c8a2b245c4d4450b8a2a142c54848919c4a387c13983ff1121308e0928c2c900b025c4024c0b889a0d3c1d54c058c3a0fc447e8b4c97f304140f9803f17f12ff6373899a87ab10341ea88e297d72a0c19784ab14f92f0e47e83cd11c9) (ReplayFast.packedGroup 6 0x1aec30e86e70dd2067c14d87970f4219e43378455049623644ff84b50c1e2684128824f1282058414b81c7007e226a13bca7f0e2a129c35d861d0dce1ba43cb87a108aa282c4ff82f30d7212d4127893d16321cdc3f08277153d0c261178a8505de29fc0368715061210041a783690e2a2a145058ae7045e0c241a788b314f61cf41778401073e12ac02b80cd0236074c50f816d0bca0a6c55243098e2a0c2453f43698f86129c30e86e70dd2292422a82b90f6a0e7a196ca0b16ad08be53f8a8316921ba4373871506121874266873f045d0c2616084a685670d941b4888485632d445da406d8e2a01b4636879f0c0a196a11fc34f080a2af2036c06d10a629fa036c06d0dc20ac2036c23f00da0c2453f423f935a266a036c2b3047e0fc41a78a7b033e1c545428a0b15ce080402c86b9175a1d841d3806d09ba0cb2036ca7b033e01645428bad0ec226b453f87c30dd21b9c38a8a0b15ce168419684c50616078c2378ca302c20aec45b806d16950e9e1a78a830d9a10041778c4707c2094c585832e865b1ba43738b56847f29fc37486e7113a1c545058c37145e2a2c5c086b9047e20da184c29b0d750ace63482b316910bce489890285670acc37386e908aa1c3c53f42b3856622ac45682df16910ace53f8b490e2a187453d80590402067c5428801150612ac3b086e90dce0bbc3da8a0b14ee138426e85f10e4e26b45d1852c856326bc4cd41b59a02199467f41ad8046008452641ab835606b456541b3836606d456542738032006c526421d80ca2a1c10e88ab115a0b7c5a4421d80ca29da101c81507e508060328a7f150e1c543e18a77115622b416f869c814f1b9454381fd150a0bbc2058a0b0e2a29dc45588ad15ce0b7c5808b49014e068c5758173084107fe54387150c8907f65438a3312d905166ce8da482130c2453f40a99c562972049cded0a622cba032ca7f00ca1eb453d408d94fe01943d68a7a80d72a9c27d871b01260f241c1406580ca0874046890d021202a440689ad05660fc41ad83130c3a29fc3e187650e46016420081ef094e1cfc03589970afe2b540a2820303fa16844158301065a1de46454145977616a43ec40a994fe01940468723015228fc14788fe815338ac6ce8c010bb2023453f860b0f5a019416183a300a208744d68765021209cc6f6863d099a36944d885c519d21b142f6814507ba263c5b28c9d0c3a32242ba885d1c020d4c2988e0d0db2388c534840301520d4c4e388510b42200423e841f0a3228843ec40a99b6636ec05484cd0c3a29fc3e187650e4619ac33188e70fa61d8c47782f30eb6141c32d82010e661f62054cc15085e1eac52e83eb0dde02a430e870b141627e40e5858681530e9c1fd86a303fe187453f87c30eca1e0c22380a9056107fe35083ef185630a40ff86550276239c47e86ea856323f44734273943a16b43e84109899a36740468a7f0f5a01446d28c010bb2182c03282c3074626c42e28ce90d8a17b40a283dd131e2d9430e8775043a24343e18765135a1c2c3918e9f16e61ae442687991b6627144fc8dbb02121e644d6884d0c3a29fc3e1870b0ab602a450d41099bda18f408484f904e617a42a7887284e70fc41ad8c010bb229fc30582c3074601446f6863d1d9a36946d98dbb1362171467486c50bda05141ee898f16ca3274644885d1c0214c42238e0d0db2388c5ce82731802176453f860b05860e8c64e87231912217402c8663082214445658d150b2109ce3d58c1507fe0fbc139410994fe1f0c3b286691c0214c470686d91c460ac45ce8dc910fa04245658203177609c428885270829153e47784e284e7100c350827289f329fc3e18c2b0d2a194427144cd91f219ca223cdc90212080c375442f92662e741f78a5515e5105615c809e874f39c47438e711d9a208a158ce9f14fe01647158a690806105451f83a7141a188c15844159d9a1eac52e83eb07a50fbe2d88d1516650f1e30e8c808563179c47188e50d1e243c62c421d94fe01943858a83138e0234391821d06b626b435c8129039616843b284790efa1f4420f85a884e73b346f68e010a621a8c7358273179d08761e38ded011a0194541875100a230042ec8a7f0c1632241df83a30b8a33a436285ed028a0f74120852b138e36c42ba8e2b1b3a1ae42b585fb0562369431e8e011d9a36ec70683530a621b5c7358b9d1c461ab43d58a6914ba06842b4821d18f10f1e5418a7f00ca1c2c5bc43a38bda0514577437795062a143868c7a86132dc44a281e319460aea167ce8d1d1e29644a2898b0d0d0b361bc8a0f084a1ffa0dbc8390331059e0bd82bb09e501960328a7e813f0d4c22683a280cb023439184a702ce2a14032809f00b2072c37383030cd1059e032809f011a1c8c0db84a70e461f0c5418a85083e16cc0bd82bb17360bbc2558af706a6146421789ad03961b9c0b38a85150612ac57b83530a32282c26684550a5a2374001830a82cf31e428184f3000613e422687e1119a23440b342bb8ebe0f1a032c08d0e463a7c2538d9d011a187404f8a85150612ac0db87230f860a7c3ba805903961b9c3b080650cd22a1454184ab0a320bbc60e86cd08020cbc41083e5161601a46054065950a18743ba8a83180217642e2871719120efc2f686bf0c1605143658aef0e461f0c14f80511bda104428c835300ca)) (q (ReplayFast.packedGroup 6 0x187425e851b09da247c25384cd0f86271c385818f135a074423c87e1103a0b7c2f184e3041619ea0d8c06d027a2a1473d8a7b10ba06c20e8c99712862b5427641b19b3a2a1c2a1861d1c560d4c2988ded0aea39ac644899f0b8a3b3468a8e0114fe33a43b2860b0e121f0c5d084bd094e1b141618c01097617b44458ba5131e14ac36b86ad033e369431e8e0d1c4629a41e08a5d12a22ec409089ad132e2e740538ad51b7613b46d98943180a326a0cfcc89146e2e1c64e812282d71984100413d950a1d944798ade82071c243e1829e81c71c24253818f18c1037e67485fc81370d4c34d809a80db31a403640a9985630a40d8869102761baa053c91311de239a036c0e31c5601b409e85311bda29ec53f87091cd6040c054860b19d232244cf885d1d3e380468a883b094e063c60086e7193a104c16181230bda2e1c4458a37174a090429586d71912327460085311bda29ec30e87c3053e1ce454282ef095621747668a871c023674053819f1b4a18f400d801f0046051470681cd01be388c60a8c290785038e0368a8701522a1428c8a7b06a6038c53f883b059904f609e8a7f0e12129c0c786e7054e1f7a0a2ca8502da2d14222413d81522a14081806d150e0d9428c88b314fe29ec30e87c30e120a7c39c84a7031e1b9c39e814481c705ac2988e011bda3454644899f14fe1c2416185ed11162e942098a7b10ba20ec6008c9d02462e1c51b82410a561b5c25386e7031e01b45438353027a38ac30e87c301522a14081829f0e7239ac28c82ef0956182c6748ecd1d3e26b40cf80a708be05b42618445168a24ac64f80e280d70d4c39c851905de12ac53f853b013e113415c83a9119a05d461088a907fa239c0e881d511fa05ec0358bf30a49029e53d861d0f860a7c39c8d9d0d5a327460085311bda39f45428a7b10ba32247008da50c7a38347118c5d14d225440d08bbd1d0a2ccc37c89311d2e21845f88bb7173a16c46dd8c151b66102c07f80a6833f1ab42988ded1cfa38046ce863d033e383400d801f1c462b842d2419f8d5a0d4c2988ded1cfa38046d2863d1c1a388c62e8a6912a2068474286f912623a5c280809710c205a45f88c05120105ae53f813d0baa18744d68bab112a0b7c4cd413d94f6187453f87c30e1202a4542806d150e040c60e87390a320bbc255840106ca22cc29c83cf07ce14fc1f183df101a2b6441d82b907620ebc0cf801b08be1d842de816d039a1cb402c8c210e3e11143b98a490af604f40b5419f85de12ac1488457089905162ea8a1d04c61f8c158803f135a2d7a090c1ab03662b2c5798bbb0a220ecc2938a028153051460a8c8914f62174081806d1d9a2a1c5b98db31a2a267c53f883b18020efc2f6888b174a32740918b87146e2fa447b85c31cd61d947008d9d1b4a2d946dd812113d2383436e86fb078a29fc0c787091d3e380430e84a70d72133439f80a9033e2542054ca7f0e1639ac1ff858f03420a0c05483d2824333a453f8bd302420dda141c36508020bbc28c896512be0e7c15c8286831f063c0c886e91529067e37486e70c3a29fc3e187090baa0a9c50d8b29106e16bc4908799142a2a4c3ad82f509c6289c15c86930742255446a414594fe1c2453d8145033e129a0a2ca7f0e1639ac08180571a2a32244cf883b18020efc2f6888b174a23dc3b2870914f621740368a871d3e380430e84a70dd232740918b87146e09040a28a7b0206015c14141459bda14c420881450a561b5c5b38e0d1c460f142c78a6907fe38ac4a8830906ef2dcc57989008613008400f8019019a2f12141ca1d17021fac4d68a7f0e161c242ad88f3124e1ae448688170fba1ba40cf8949128e2dac15388070bba0a0a179c9ad14890a5e3f082de84ef1c443738870848f1f0c38483c70c3a2092081ca8316e6040a090ca5517f5040e2f78a7f1742040c4d6899a82073a7c0368a7f19d2182c53d8c89048e2a0c2988e01133e30041df85ed1116217464e8123170e33cc6088db11b3a2c7c2e286c507ba1b3c2fd8bff0dae09dc6f68bd91c1a040c60a89ad07e21ba454383650e123b3468a8b071b4a36ec26683c7173a0a6c3cb8df51c1222443518bf517f630ac61486910242140404b83e702d203f4138803f1885040e54380cd080a0fc45428267141e025c4fd8103021625c213bca830dd21b9c50b424b90222e52123c247135a266a123ca8314f621740368e9f096e14c4644899f058617b44458c9d1c5633a453f860b0b8a1b146d88a831d9a38046008123170e33cc60883dd1b3a17ec4c78b1f17fe1b5c1238ded17b238347118c5d12a22e746dd8da51a2a28da123c9ad0dd21b9c1538aab15ba291441a8776845f1f0c5be406d80da1eb453f40a780ae12ac2de8c8c80db1c540368a7f014e1f0c5728bed0dd227e2036c0a7045e29fc036827714f60d3c38a8c5f0c222a141778a0b15ce248c12582b90d021f0c2e8867d0cde19e445588d9122619fc0b2860f0d6a091a13bc0a714fe1c543e18ae517da1ba4633424b8956015c205869b11921c6c29140a7814e29fc38589f90dd2249a053c22f04ee10041848a8505de29ec53f806d0e2a0d3c5058ae714f20e7c39e82b9014e08bc54282ef04ee0d3c200871514162b9c1cf82b914f629e439e8a7f061201b41bb824a814f29ec053824b94161f0c53d8715094e) (ReplayFast.packedGroup 6 0x82e0b28e970776172c0aa41dd9cde0772100c6a91d2907fe1f586ee83fb0fac74341a183421bba0eec1a11d0d075670686dc83a3171436241c98b8a1afa005c00b0d7d06c676586aa831f3b2c299416b9d96147a0b2cecd0d550566766853282ab3b3428f415191c6092447240998132165a08bc117150901060208a7a828f1f5c5434131917e2a02095c25f04ba22043b385630af1048629b8120823f081c0aa410f891a0a52081c6250dbd01ae1cb8b9e80cb043c032810300d626b45fe899b0dd2106a087c0650362040c1f8861d00d61f1c0ff835b021e26b4493828f099a2ff40ac86e905be255c47786170e7e13b45498099144a250c0b587ed0e6a0b6c1c2410f934a27044d0410380d621e408141098a561b62081c10304ee047a081ca7f0f86043c30e806b0bd22a34032877503aa040c095891b150a12ac0d883f103fe1d840848a85095620341ad83f1019a101c1848b0f039a131c1728c1917d605440a78445070a05cc3d1410982ce2f8410e83e307b20f9c098810882570194035812b0e260722095c0650c3a01ac48d81d50362043c1f88a7f020626b40e485cd0c2e02642f487c30c3a059c066812a821f0194541806b02ca29fc30e877503aa040c03585e90f861c24541891703620fc454281ff078e129c0c784bd0f421b9c439810f02ce2f8402c8201049a0f8c1f388af135a067c13589fd0e5a16643988639028e00fc3468a510962310c51e8a290442074423d8846821f29fc38484a70dce01ac541861d031e21cc50683c70f4212f43ba81d5020617a43e1891703620fc406689ad033e2ca44fe85db013216643988639025600fc3468a51021e16844058a3d145205ec11081d108f62a4c5908274839326b45fe81c91335051e53f85e90f861c245428925184a2cfc45489d70ed61af413280050ffa051a0eac06514f61b8461f4065836201ac032854303fd051e528843102f6051a0e8ca7f044a1f144c2406594fe01ac0d8806503a21f0c48d861d02ce223c10041d186262734372406580d629fc0e881fd00ca2a0c4018917138e11ca0e8c1d1150618740358a7f184a2e8410041d183a229fc03586e503620d6c1f8878e83a306c418c831b14fe01ac542870916121ffa032c66100c90726374819e836301ac53f8709186a22940d88c34837f18743e187928363228416f84a6833f28343fc826282ef187448d86e70dd22834471416b94e225020b3c61d072905963088b051142229416f8c9082b31ba4439411f8c0a01ac64986110f3e1ba463685588233247c5be41098ed61af413240ff8dd21b9c5ab40e38fea219417d406d91fa0fc423f406b80d6056403640a794b22e5c17f82ce811b36745418db10bf62f6a036ca7f00d603fc046861d00da29ec0358353014e107c28c8a7f02061aec38a87c30d3a2e84071849f0582063c3738a8308aa0bbc2d78a0b12a60ea408c837b0e0d02360358a7f01fe01ac0368715014e038c0848a7f14162b9c4d68ba10402127c20f808d083e0d3c24f82ef08020c4c57b8b9b0946307418283690d99045e13282e7069504260368a7f00d600dc07fc7150f861a740c786e70659038e035871514fe1f0c505869d08ea22b445582de814f29fc0358715150a1f0c519869d02ca22b445582de80d701ac53f8709014d02a62898b32814f1f0c628409b9d1a3a3c430845b176d0236541891f0c3a29fc3e1870910760f1c25384bd011a265c329881f0aa6219c17a8177087e059c224406b950e0d4c054806b150e01b420f851906f101ae68a8d9d1912267c2e28ce914fe182c36284bb0e122a1c03685431c5602a420f849f14f606747668e010a62038c6f6806b150636c42fd86d30a561b5c30e87c3094e0b0c48f84bd014e196c2f6888b174a2c7c5ec8e0d1c4629a42018e6b02d636945d8895114ba063c373899702ee042403685430c3a11fc47e8709094e040c5d0819d031e1b9c34b80ff0136047c08b4109837e207c73e8109078105ae543805109e101ae0718a87015229ec0368a7f1742150c30e810302d61f0c384865b097a129c1a985370a7a107c28c849f090611ac4d680a702ee241457b8b9b082e05ec03588e70576072447e8247007a027c18582b90a0622a42794177932e26b453f87c3099a1c240e88ad50fc2147458d85e30ec61ccc3a6416b86a6146402b840b17922b1c0ba8c4d0226046c0ee8aa481c72a1c036854311e6038c53f413d881e0b12054c0a9150629fc3e18709150a06c40b5891f0a3610dc435886710d221945dd8a27099a2a4c3cb83c68243123414e40a994fe06c4543806d0c3a05ac26680a91b6604841a9806d150a146c48f87c30c3a05ac2518975138e1c2c0c787fb02ed048623f80a703a902a609e85311c0237b468a8d9d1912267c2e28a7f0c1633a436284bb0e120b0c2f6888b174a263c29586d71742300454383530f862a143b281210aea39ac73d8a7b10ba3b3458f8bd91c1a388c1e2820b027a14c47008ded1a2a3674644899f0b8a29fc3058ce90d8a12ec38482c30bda222c5d2898f0a561b5c7358a8706a61f0c542876502422c7c5ec8e0d1c460f140368a7b10ba06c45d08c010aea39ec76683f1094630544d68c9d0152067c5fd8da517a61a844a886a3129d082e7158a690782297464e895102462e745c38a3710dd07565428a7f0e12))))) (q (q (q (ReplayFast.packedGroup 6 0x26b43e684ad0dce1ba400082ed102220e4131817b0e32178c2438217029a1ea432b8c26829b2e041248b1880f3045c22640319466025c59689f10ea628d41a9803114f60a4c54080271506279c542852714fa019403c8353150227c40fb83f1135a2a041d3802715062cb43028561149618ec31f852f17ee0924419407990020fc450789ad10be12b40a2862b0fda01e458882e7029a2f2c622424b96822d2203cc85f02020994431807905da2e520a2c06501720304274824a822f0a4c542815f018208cc0598279085900c659681be804f28cc5428027095629f2013ca3300ca133453d8293150a28d417789f10a4e05140138031081a2ba41ea8a41079628b4310809706a6140455788628063149c5198a8505de01942668145004e27c408b8a7b007a0a4c04b836d056618841f280a301f62724018832f123e238a159c03d05260db403041179466133453d82d1146a279c29382b304ca01941498a8505de112408b845909d6132c1ac436d91fa0f340e14061820e03f4030803117ae0cba013ca7b05262a1422f815f09ba132427485710e5a00b405e8027038d0d6649e809706b10ace1688a33150a28d429384e704a6307a0a2c9f1150216bc5198a85146a0bbc0a2802f0072133416889e713e22cb42938a7d009e0ce40308097150229ec14982b311fa155a159c0fb020e0acc0fb414594fa2a045198065099a29ec1498a8505de149c0a2836d114e113426ec2090116117c26480b8828b2cb42668a7b0a4e28cc3e1861d0e720a4c54282ef09ba117c0a2803b0e5913762938a33146a0b4454282ef04ca1374273872d114e01545b444dd86a6045a266cb2d037d131e1f88804856729ec1598401150a0bbc06880d30f7e2a045d78b4114fa3074255856f0c5220845338af70fda169c01782b085a328cc5428a3513e2149c2638a7b06a602441778077188e1a64266862105a1133620688e2898f2cb40df41eb83e207aa207cb37081d131664786a717b110be4f187e11639103e207885b085d130e207842f885e130a225ce6b0aea112a231caad08c5130e0aa838e80cb019453e44579b3a108213ac16b098609d214acbd90529112e42d840f085e112a0eace2b0da6323c0ea880f0d5a115a1f0cbdd08f50a561f08b8306d20a52143cacb1b3a10845c18b3310de2e146d9828702450eee700853116f509de04b897b0a0a09da193cc15190e2f74382832686bb18f41dd4327982a2e14193835c83d707ac13241b386a20982054c1ad036611cc05444c39cd6216a25ecb33084112a658386d108f5128e5408b8b05be129a162ca57058a098a246c40d17c9002e195800a876f33a41db447d8e5a190a223c5311c0221bc647844688f7171c23cca19132511d654087bd0f36196a239c1ad04e61b02237c5271466130221cc80f06d2182421c425f94d2097a105ce6b0212082a231c80f0529097e201825e888f0efc5c1844688af1bb4534845684171ab410542958d5a29a414a445b9cd615d40d08457966e0594203844b82aa0e3a223ca691c12100c52f825e884317ac34f420b901e29a41054295966e06840d884070529082e7358575041506ae5c1842106d206aa10ecc95170610841b4821c887337b45c143e18a620f82098ca810dc204c2218c1a905c910be7498410884314c4084441b8b8e0aea0d5c6ad0355082e376820a83571bb40d5421d8d5a29a410e437b94d20dec12f441794fa327420b425f94ca1bd40b2838f02aa097c13a441790ba2d8210ecb370342103c203821c882b0d4c63c43bb877e29a20d5c16514d20eec59b840702a904ae0d581b302550b961728a80849b0aa4290824c844317641108a7c882729f44638b30831f3a640c741599d32056213ace9904e9104674c85b6881f3a5c0ac44079d2e09d21ffce711d010fee73786ae87df369c4d841659d3e05920d8ce9f0361075629581d487d72ffc36c43e18daa1b621efc29b0cb1089600c822487b3295c56242db85b62a021e9c41f187d06fe0df8a8086bb0d7453e4259928e0962199c33315050f3e52b8c8080d701ac53e43c7969226b447d83810dce32921e2ca8910110f0e53e8a8502da30cc231425984b2093c29443c1945629f21dbca7d193a0eda1dfce010a62203a1dbc85d14b5024e7008092874f28144dd890a8257371c6e487830256158c3b78a92872f0bbc01c4385950a0bbc255844082bb015c1a9851905de232434d8175039a0cbc38d83b1143e2ddc0c382a3030a05721c0c6e913350dee3528b3c86ef15e463788ca86d314c45e8434b8cca215a0fcccd51522167c0fc85fc865b29f40f1804f03ad0c663028c80862b2a0430282da8617271c4d0428d89ca29fa096c1e1051a04b2184c2ef0a32112a180ca830956015418a830085ff26d421c42e58e42129a04ac353012a0ecc1c042db8f4a1b8444942cf8e46272a166cbd9185a06b413986c1160d0b1615385c8857728641db421b843624ea0fece7103f90a7e0d086f50aea39f214ec41f0c8501960328a80852b05ac1c7420b966e3a7c1054291829209920e7c91f0c0e073a143cc4118010a0e3e589210fa509de15288f10709088611083be84eb3a7c2e5425f9cd6216a12ec9970cb9093620784a884931fb440242478886076a112c01f00420c2456b4221922a320a10ec155071d01ae0dc891500d5) (q (ReplayFast.packedGroup 6 0x2c0204dc72100ca025c3e1861d005a001c0058495004e02e4138806914f6057c39c82330b02071c55a80b3050200ec3b189bf03b6177c2f18ac10d161ecc2198579013622ac16f409b8d621c9c58b40698e4206fa018c2af0a95002e0058721000e00c439088ad11560b7c2534031950a1464320402d8536196a013c0b70179002e54282ef00ca2a140b684ab0882025c3e18721000e12540b980c0800f149c5198b2d150a009c0188a8305de2a0453e80650956025c01681bf05ca29ec003809d0a0603fa003ca331cd6001c51a8a81004e00c453e8d15193a002c59681bf14f62174644861d0f860b9435d8a2f0a4e01a44f280fe80d338ac16c8db31bda019466a832b150a2ee460a8413189e2e945ee847b191e0efc53485311c02126c2e18aad0d5a2a0c25582ef1cfa189c12a80bb08c606c404d80a7077601a422b805901e22464600863f11d102ee5428a8309560bbc062804d11c50276060815f088202cc11940698cee123433c406786760cf404e404d881a120448c88bd00720d54122400b94fa009c0058b2d150203fc172400b800e28cc0328097146a00c4541800b062e149c54282ef018a0d54317850313ca095c1d7804d0b5e2a02026c1c311f600b404b8b0100ce01a405c88dd10c500b614d86ba8017009c5198a85146a00c454182ef1b662cb4293802d06ae1d5404b8cd514fa32746ce8b6300163054323840b11f62c04089810b03e5002e05d800b163e170c51a8007004e0b642988e011bda2ab46ce8031146629f464e8b2d005a0d5c3aa8cd51c5636cc73e804d14f63224161885d150234540fb8c010246171c23c82cd10de0efc534840303620eec2108b8308e62ccc1db404d89a62a02016c02d000e28cc5428a3500622a0c177852714fa327403284ab19aa025c05d8c150816015c580832f0226042c08d8b6303a62af4022891d020a0f1c540402d805a002c2e1402d9cd628d4003802705b214c47008ded155a38ac0188db3150628cc73e8a850d5a00b4206831d1b8e25fc0328d9d0d722c7c5ec83bf08c629a47468e8f0eda026c0d8898d04b20eec4ed8b830b3621bc19483c50099002e64e806519aa0cac00582f707ba345c6278b53058502ee1958413189e2e9468b8b5314f6322442e815a809b00c4541840b182a32240dc8cd5081a001c0138b2d193a0af45ee8c0108f6181c5168d1711ce279407f87c30c7e1e52016ca7d0a4e28d45198a8500622a0c1778077114e001c01382d9160214c46f68e2b1b66380473e804d005a28cc032809719aa00c45418a850956149c51a82ef00ee229c1d78b2d15c2013c1978349169226b464e8141133e33a468a82b2805b118c0328a8509560bbc6ce8b63163e2f646e38273149a0c7c22f816d070a054c05d80bf0476075c034802c8283321c64486f105fe1d4c3d9404d8a62380455686ad1b66323c1df846314d22b840d88273077624d45c1400794662a1451a803115060bbc0138a2f14462cb42938401009a2a043e1814f06260c3c11486e90dce0d3c4d686b9114e01dc0b983f1075a0ebc04b83e50d76187407f845516b6281459487ed05aa1c0416b8251028612d41a68007045a217c0a08100829f2cb45198a810f8629f403281730a4e28d41a780311506100454282ef095600e419a88a7029e092403b82c9004e1a7407f80970a060302164c3350072290a0b9c29b052611b453d404d8a4e28d4519803106060c145418a8505de0b9c4108a7d0956015c1a7817308820134164802d03ad013654184010b4e18340268332860b28cc0188a85177229f2181c527146600c45428a3515060bbc1738a83150a29f4255816d1552117c220802d18650b9e1b38b8c85a323ec0f942c195060bbc182830283a72a140b684ab00ae0e1405f81d285673a34747876d131a320c5f78a3084db033c627898904da320a13ac023003e07a460741b194ca1bd40d88275071d095e4f28a33150a2ae41e588a684932a146238bdf070908fe1f8837c836700f401d844d036502f605e8232842f187423f41c5890a200430e835700da05a2062ca85093e108c06241a7982a335423d8b0707e606d438e415b97ba106a0a6ca7b007a0a4c54288d3168e056c3e6810680632cb4018811d95021f0c160869c806328cc0a68a7b052628d45428527012e0fc41a78031019a10142af88c90d3608fc34b81d1168226b44cd4031829a29ec5968a810c3a29f43e187390d761a745198027146a2a145178a230a4e069c39e811d02be056c226803d038226fc0e483a711f6292c31d8030823b29f453d873d0526025c1a7891f0c3a071c55a81c5007a26fc22686e90dce03fc25684550a0616f43b085570f660474434825683a329f454281cd135a12b20e4c03d07e2025c1498577141e028c3a083db12fa15420d3c09707e20d3c5968a810f861a740138ab901fd053659681be808f0c6c0d38046819707440e4860b19aa033a051c03d178d00c6297882a804f0d4c54080310c3e009c54189e713e228d45198a85165a149c53e814d146629f454080310c3e009c54189e713e228d45428a23165a149c4fd80cd019630ec503872d0146239449b83d1012e23e440287530d361fb410b8a8513f61cb41498c57028a0e1a10bca7b0bde1e4c55d87bd102215b44c384a0829b1e2440087c314f62afc5d787bf04ce) (ReplayFast.packedGroup 6 0x102c02b82e906722a0439085ab18361fb425f80010a0206cc53e80a5094a0c44205805705d20ce42d58c1b0fda12fc1b58017002a019453f8007006e14044368a81012e08c4390861d00160fb4183841d03de09940178063068a044453d805d033a04842dd8887137e0aa408541b3801616cc20e89af012e21b40bd87b30a8200fc4f18110822b29ec24489bf10da0a4c15a892d105a025c38088fd007e17ca088c33910da164c40c86e111fa0f7c07d40a5814a10c453f40a594fa074c280835303ee052453f8a83006e059c0528519093e09341148219083a076404b8a81038a074c280835303ee052453f8a83006e059c052841f0a32190c1148219083a0bb410381d9012e27ec0d98621022a04441838b00836705a40d983f714f629fc53e8a83006e059c052841f0a32127c12681f705da00045408721043e188c4f186db15da14d20e2c1c50c420c1c1a883c1089a287c1fb8a96838b025c0e241b383e61b2422e81b284530a6c35d421f860e25741e0835083ef29fc5418167150207dc1fc82168433029453e816d093e019404b8501004e11a20fbc0a5157600dc20f8643040e199c0ec8a7f15021c843c581bf14f502965428a8314fe059c3c38a831502109c05241ef8a02028404a83b301aa0e820ecca7f1506059c24241d3912e2a0405f8a7e839f052c0158ae2825f02e41a98b35025e0992009c0d10025072e05c80c483730ed409c4119823229ea0d8c2190aa1059e54080fd005629ec39081be81fb2a040158a7b12221d4454240a990de02a205aca83150a2e6c2d980fd0a320bbc05a414b8c3a2a02087c03f0c0100ae540802b14f903f6541849d072d011e083868501f900ae023802b12222a145438543069e0194149809707e2043c2e0850114fe052c3c7861d0f86059c0d880d307b61f3427a8a730afe000428685170e46129c0dc8a7f05be226448488b50aad06e654184a5192e12fc4df848b09460b7c02c80f101f6178c5a141b180ca0d3c0158a870a86244454280470b8229fc0a583f103de2a0c3a788f30aae2264052416787e22a1c06880850e8e0e641f4414b812e150c1f2879106261c0c2378a8304d6247c3a7861d0f86143c2d1826314ae17e2023c065012e00ac54383f102720eb41d8873d075e0d3c280879d14fe170426385430c3a1f0c0a5815f04ca011c27a851707160e440b383e500261c0a0b3c047007a1fb4543850107e2025c2a188bb01a229cc3918a4f0cb601744df857d02ae23ec5aa414b80ca29fc54385010b820fc42a1829317961c0c3c7814b00ca0a4c28080970466016c1f88139075a0ec439e810f033a145c52781c701fe00f413c844c829713d43a581b100b222f433b404781a6011a08cc71b0526067408c402b805629fa08cc82f00b900ae149809707e204640ec80650396025c1f881190c3a00f400d816703a604e439e834f098e052c280879d0fda1704390800703720a4c0ce87c3037e01740e389bf18e6073c1a781cb03a6131c3f683f10e4206fc04b81390e7a14043ce814b00ba26fc08c803d052606740e38c7302c21aec30e80030eae24ec50289eb0bbe25cc3e18721000e08543b18b2912b2252c4aa822b15aa00aa0e7ca85083e146455d87e51022263416081cf03910766066855e8233072c032809707e2074c09c83ad07621cf42808543021e06e41a78293033a11340af80b90182026c13a800b09d21e445ca89ef092e2a0c3c7800103ae076409486e70dd20164221811883a71c840038641115a22ac16f82e480bb0a4c0ce858500b9072e44b80be83730c6c5e0874b00b222f430e8a7f0cee1aec3188a0e8363034c01d8293012e30245074167836229fc032829303720d5c44688a511be2384450809707e2059c0d881b9111a228446d88a506ae2a1c3c68a8307e2025c26385010706052c3f681cb07e20a4c06680970abe067424f89ad171e220c0e641cb814a2a120b3cbe102ce1f0c0e586310146283c543854309ea149c0e98723059e2a3c25341d3950e140404b8543052629cc05c80d11371072e449865b0396295a0dcc1b1122218740d88a8714fe2a1448d81b903622a1c48d8543101a23b404b835b0a0213d41c989e083732a0c49c88030cbe0d942808b148363246c30e8a7f0dca14044c18065012e0d6c1f8837f0fda1c843e1828d0d7608ac0038c65094e087c0df822311462ca44768aff11f21edc3dc87bb09661524191830d138628043e38be283131d0c39184a714fd02fe5048007017d03fe07f8a7a830729fc0ed817b0c2503fe55380fe82e71cb4184415b8a0a08e40c18382829f052c4024143818a20120a0c9250fe504e62808353070504ce1fe8c7482372a1c31a800714fd01ee541840b00f5044e0328cd5182a104c3f881a71326217419340a999aa02a2085c097052624b441887b311fa27dc01f80fb054a04dc142410587ea04cc09c80fa81ff15f432540f1807e2d7a062c38310be01f44b440bf8e4227fa05ecc01057902a65c180a908ad02ee2ef8674816f0d2c53f40b3920e07ca055c0c302f2062454840a7950e001c47a409d801629f204dc0b3015608ca034c29308760f7a005c09b00ca1c8404b87c30c3a00b4003800b092a009c05c801f00d229ec0af8739046602cc1408763051a076c15c85e30d160c9404e88ab05bd02764d983d509b2))) (q (q (ReplayFast.packedGroup 6 0x252c4ec80b717e20602097c293012e1404032812f02b61ae20c0ce6b00ca335453f8ce90fe2304458f8bd9043a0fac43786ad160e072468b8a69165617841df415b82d6019466a8501012e12c44e38a7d052602e45a982c3189e39ac02d816117aa07dc6d98a830a6217046f68003003209cc02781e30c3a367449389ad05fa1b2c5a080b718d633a429d832d1a021fc40618c11163e2f641f5815b11fa0fc451c8e2b077e1ab453481c91cf610d40d8415b8a0202e41a989a702b61fb4144893f051625340c04225812e14041ad83f10215088e68a8b06840326b44cd41c5804e0992053c055009e0a441304079814e01e453f409d82f60cb203cc09d00f20b7c0e240a7814e29fa0bcc8130c6603ea096c6e1052629ea043c065042205f40bc8ac9033a1fb4096807d010e04744d6853d0afa2a9c4fb8b8f0381032614981e3174d023e10480870192023c280810b0a1105561ff81551cd60804208408581a202120e5c3f1012e04e20c7c207023905660e5837e82ab05540ac818e843f0a6c31f8100829b053413241ab93ea001c0d5404d923e013210ec295000e08720d3c221034d017602e8a7a8437278c162421986322a0210bc439077d032e0658a7e8417313c24d8a6c82cb1bb40b2840702ab05541c741f7993a019443a416b993a019466a832a82ab05ac003815481fb001c07e41f3800e103a0f7c0070895076600384c283ab001c0ea41d7800e097a0e9c007088d0566003815883a3001c1bd4165800e05920e7c00708290736003820a8393001c22d41c585ca2a1a0a3c007028d06ce0038c788363001c278417d800e113a0b3c0071221058e0038b1282a3001c27e414f800e13020a2c0070831050e0038b748283001c5ac411d800e29ca08cc00709e9045644e8a868223001c3a440c5800e0de205fc00709ed02764558a8680f322b45434069800e13ba030ca870e56227c313402f8c3e2a0200fca7f0bbe06c4346400994fe1f0c2f1868c800f2a040038897017e29fa003c009012e14041a98007005e042c54080610bde29ec034801b003e26b44cd8af916820742034c009150226b45fe838108aa0024003850106a6025c017810b083a018454085ef14f60a4c40287ed0d7226b412585bf00f212c4542803d0b2a0734523822480c32a0403280090a020d4c04b8007005e042c4028a8300c20a4c0fd86b9169226b41c08a7d09621b9c02b8069083a102c03c803b007a099404480d7185d01e62fa8107019a319a034c09d14fd0186540800916a629ea02fc0b9180500be1f88a8100122d2447e86e70dd21874652400780be2a0c00388fd07e221dc5404007801201a40328009012e14041a9838300c2017c541891f052607ec01784d914fe2a0417287c30d76047430e86e70dd229f422a83b5135a23b403c8a7f0f861c8400385e91146088c1468141153901e657c863f150a283c0e48145022900be032800905260d4c40287ed0a02025c085838300be2a0c02d80b900fa05840178265007a26b42df893b150a27ac5298bd7018a1d0450783e708f901a653d85ef15010186004835300ca025c280872313e627b446e88050706018453d8293135a0dd2030c5ef150100be03286210c0e00ba02fc35300122a0430e807900be1c8c0348a7f16a629f400382e50f8629ec37386e91682115408a89ad11ba000c01e804f03c6268440281c709621fb40eb8c73022205ec3f28671042a151a02fca8100be1c8453f405f950200245a98a7b00ca14041a980970c3a0184036810b00f20a4c1c1807d04ca20143f68c0d109e2b4c02f4061801229f4032850115022d4c53d805b012e07ec149807906a6046400088ab11ba20141c1810b0fda01f438d81630ce2099417a814308021f344868060828729f40278a8116a629ec149861d11c60544206892116922d040e082b1137e280450289a118e612c4127832f14fe2a4c23a89c882332a040048119031a2a7a08cc00900f2044408aca81012e29fc172844d0dce04e422a88dc822329f45408b5314f6013c0f18b49121a092c16f81d714fe05ec00382b680bf00245a98a7b14fa078c027806505262d244d6890d04960b7c1ba81d713ce017a03cca81013a29fa01bc66710fd00be04b8142805b00ec5ca400b8076071a004ca8114fe1c843e181cf0c3a06fc172800911fa159c2b282de801329ec540835314fe1f0c53e861d0e4200b421880091506002c25280970222140400381390f3a269c085844d0e7a1fb4001804f007a01740e389bf18e600bc10a817b03ad00be3d48757173500265408a7d14fe0024005809702221404390861d036601b41a981390f3a269c4f5810b089a1fb40df8118801300240888115036627ac0368097134e1fb42d1845514fe0b944d6821a8013044408a81b313d600bc540806d14fa019404b89a70fda29fc0b38139075a0ec400387210f86247c0a7802d0862140401b821711f20024542841f053a293c4d68a7b187a048403c400994fe1f0c3908007001205f421b41b394fe2a040b38800829f29fc2ef87810d19045630e8a808223282444b8a7f15021c8400389fe8217053c1c140a592de315a017ca7f005e2a0439081be805f019453d802f014a27ec2e0855c805f02942058a7d00ae129401b8429097e0c442d582e90fda0ce408a8a7f14fa02941b584a50622) (ReplayFast.packedGroup 6 0x140414980b902be009c0008b95007615cc020cb410dc2071a005c18700ca1404149809700fa010400080d5004e02e40af80a3172a2d04370800a81ab01f402080010026061c2808293012e035403e80410026061c03285010526025c715852709a2133c11a8161135a32445df87e1127e2dbc22685191b3a27dc5428493040a15d400a894b16fe1d5c13789c71b6629340fb816b0a6237b40328cd50de2265c1618c4f0d9631ac0c040d581aa1c8c26f8b95007603840ca80130cd1038622685d7027227dc035809f190a0994629891d135a023a06ac18706a6061c00980650fc22efc2808097046e0654226813913ee027c06a80b1163903565c982528163283446188ea813f103430e88e680fb1ba41004041830e01942808293012e010403e80e5013e009c0af89ad0146301c5a081c6813f010447e807d0c3e25bc0c380650a020a4c04b85d70fda01ac29384d10a3208d45428161135a1ae41ec8205127e0054106894b165501ae30f8013030e33a4032850111fa28e42eb844d0a62335407585d9019e239c2068e0112de0d5c0708c291a2a367414985c11c5637b404f83a901ce321417786670d82099473d8c15131201bc634806b174a3224028841704160be431e8421155a39ac1df86ad03a101f6009804111fa01f451c8ac3192101f6020818700fa136c268801311fa295c0c380650a020a4c04b89ad17fa098c4f1896f11ce29f4106840d011e009c060809b04b6266c16587631682091a03ec18706a614c470080411a2a004c47e80650a020a4c04b8cd51c5637b411a8b351cd605843f689ad17fa08144f1816b13422d4c49f8b7116fe239c42a82c316de33a462787f104162e945838aad191e1ab41df807c814726b44cd408f830e0d4c28082930bae1fb46428b8f105209946298c810c761b2203ec2f102c9010653e8187005a0d7c4028a57030e140404b835f01ae03a416e80d5070626b45fe82630bc6061c03285010526025c3e18199050a1d8a016ca57030e019414980970b82129c0df8b4105be09ac13081390e7a113401d8b90802b08dc11a836f0695004e0c3835b14fa019426387ed0a020fc404b8383044a0a4c4d68a8102c6004c5b9899b0d722d4c541880d0392017c53f8723172a1f0c00082df0bc60a143b14013830e29f4032802d02c62a040a289ad17fa0d6c26387ed0a020fc404b8383044a0a4c2e08a8500260054000801101ae03a406a861914fe1f0c02083d70332006400d81ab00fa00f400d80a302f218b4625407d8aa22cfc41e404194fa019429f8539052601f453f8a8514fa0a4c00c801b007a217c0838315026e2d1c02082ab055a1244247849902de311203ec05f09a205fc2b780c104ca01fc083821f171d004e542802d02c6061c0a2853f06b629f4032850107e2025c1c18225098e0a4c2e087cd011e29fc03e802d030e2a041f88a7d00ca025c14985c10f9a023c0b1814506b6131c3f68501070608944d687c3062a004c0c3806507e2025c14985c10f9a23ec0474013971e2ce408382b900fe004c38d8261038e057c22683e318a901f618a8a83101a12ac5ca8237017201f40a680c3055602c415641c9896229f40328003013a032429d8a7f02c2110c49f89470eae177c10a86830e461dc411b41ab950612ac164419980ca140404b805f09a215bc060844c811f14041ad8a0f172a0562016c18706b629f403284c707e21704047802d16e61ae454184b1101a208460b8aa8805b2a045a9818714fa019411283f10526033404b855f06b60514280838300be134426d8163098e00b40c3835b07e20a4c0668097098e1fb44d68883024a0b445c7402d8e360994060815f0ade071c06a802c82c726b45a0899a828b061c1ad8065098e1fb428083f1012e0e0c4d68a81033202dc3918a7f190206ac39185010526025c2e0801101ae03a406a8141028a149c1c58163150906ae5ca8a0f0c7e18ec41441998c3a2a020c3c079150100c615580310a8904be53e84af030e14ea006c079001a2d04493400d876604bc6348c89133e019466a80cf19d214040068af1075e025c2988ded041201445ca8d151b3a072400080c50e5a03a473d823f139e29f464e82c3124e38ac0f3826d0fe2082c5618c11147218f470081cc825f053c1c58393072204ba006cc6915e20ecc1d782931bda00ec0d58011001a066453e41ab9cd615d44d68b730d722a0c6d98a7d02d607dc161805500ca1cf44068cd5038e38ac6278a7f19d205840af87f105fa11345268bef182201e41ee85c302b601446ce81c910de265406281ab086a39ea0e4c2090392072c0cc8a7c839707245ca83931c02146473d806519aa31a4644899f019e01446ce83af1a2a14c46f68b7314fa2a0c161880d03ce0e8c1058e2b0c7a07320e4c38d0716149c03287230a020a4c04b816301ae025c280823f1c560e4c70085191cf6019466a8c691912267c06780511b3a0ebc68a85311bda249c53e8b410586079c1d1820b0c7a07320b1c00116e6249c35c82df096200e41428008816f34541a98501029e058c2938a851cf602dc1a9850102c62a140a783b307160e4c1c8812e816f29fc149809706a614c42808ded0396277409c8e2b0fda15d447e8d9d00ca31a466a8bd500b602e4161816b02c2313c4d68b730d7224fc17e8205150636cc10589790eae)) (q (ReplayFast.packedGroup 6 0x49420280cd00d610140508365009a2a14003887912d501ae5418065133604b40488a7f01662fe44148b2300fa086437e8723074a08f2030c09103f60a4c00380010dfa2a0c4068b9500de0dc40428260809b01e4030804d18d229ea030cb731505013602680650b81013653e804d032a0644000800714fe019414982a70d8e1e640308365101a09845ca808b010a08f415c8bbf0f860a0c30e895b129225843418b2917021da45084061809a06440ca806a809b01346348a7a809b249c53f809d0c2a2d04370804d14fa0a4c0038061135a06340c98a570bc61f0c44c821b0d7203c404c80a5135a001c0b08363128e252c2fb40a58192071c0ef850107e202941c482270fde31c2058ce01077a203a052c8b911621c62030ca6f00c1028e31e8108813b0b7c4d6899a80fb001c3028b230b160f3a035cb27000d016e280805a80ab0bcc003404d800e188c44c8baa806f049c09d8be0805b059c1a98a7b04ce00b4479804d0e46082453f80371502015413080010386129c44c82de806f0bbc5408037154223cc3f589ad095630c2026c51902f900b60168a7b02422a040ce84ab04ce18740d88aa1172a00ec02a87610a3206cc177804d0a7a11ac47381c101b627da01bc8f3013d00b60d88a7b005a057c0b08a6b0fda0c4417082eb135a084401b89f70062113201bc097150229ec1498b8f1062041401b8a7b171e04840ce8519018a14f423581c116da079455383c908a224fa01bc265067e013c43b84d6806329ec00c81e300ba11ac0e7402d94d61fb418882e100ca025c53d8121135a067414980c9046600b4255808102a609940b68308805b0e0c4fb83f5171e1ca40e3846b0916078428580c48027325410b400d9bda14c4084400b99aa1b0406f4007800e29ec5a98a80800f2a040098097001618740168031000e2cec40d80a4800f004c0c38065012e002c30e802d006210346ce8a7d179a012c53f81e302d634541398cd51c5637b47008531006e31a449386b916e60b0c5a084b110aa056c541820b189e16ec234800d15de0d1455682a90546074c73d843d0a32001c53e8a8302ba29ea003c435000e066a01bc00b14fa00b45e68127030e0194149803d012e0d4c00e801b0b822a1401b8187150a1464016806513f6002c53e8bcd06a6170447e806b1b6636c4190817514c20dcc533406b9cfa14c47008d1503ee00b40c3801300ca002c6ce84bb14fa2f346748a7f135a05ac64e861d04e633547158ded0da62ab403582db0586313c3f88ba503a62c1c0da864f06ed01ae73e8a85030e004c032800b1b3a09cc00e8293012e170466a8e2b1bda30044c085d90cce09b42128ba5036200340e9403781f6201401b88fb01ae0b4c4368bb8806324bc53a88e6805b34540c3801300ca002c00e8c9d19aa33a460a88c704da2e940b58413093626b45fe8a7d15a2140404b8ded0702134c4cd89a10cd232245a08e0117ba14c423d8241155a00b40f380311cf639f44af830b150612c45a089ad013a072415b82968063004c7158e010a62061c032800b003a335460a88c704da2e946f68ad108262f7423d8b8516660fbc262880f03ae115c1dd402d9a2a061c009806519aa002c5688c9d182a104c2698c8917ba11ec4d68bfd070219a42988293133639ac01e8a7d03c62d043268e01134212c400e8ce9118e09b45d2816b093629fc2808097046e02dc0ad81851cfa00b429d812f018600c2016c7c3030e004c1498097001600f430e8273000637b45418db1096e247c03681d501f602ec4a2400b94fe2a040058a83002626b45fe802d09fe01f40cf402d830e004c0058a8306a601942808293012e01ac2988e01030e004c0058a83135a07dc0b58c9d16e639f42fd8db11c5637b468a8ce91b3a003425d86d3155a074c5d2802d15e901ae05c844d13ee21da016c98904420434600400d8e4606fc028400b801a00b40058187002601942e083610a02025c226813913ee28e431289ad17fa02c4217400b830e00b400589ad17fa01ac30d80a3016d01ae0058187002601942e0802d06c2140400685d714fa26b422689f7013e21245428c691cf6025c09c83f707ea1fb467485311c0233547158ded11ce032c047806a819732244cf80cb019e3674149899b106208145c7804110822dfc16181611b6626243f886cb1822263c58f893f039a25e461c40a380022e52047c50d0f8100b60068013030e1404149809704d200ec016819506a619a422685d7027227dc3f683f507ee027c4248a8514fa01544d6899b1342081442284b118320994137808f0a1a145c553804102c22aca047c187002600b4005800d0c3a025c2808269032a0d4c334844d027227dc04f89ad00d70444035808e805b00b41348a57094d00b6134800b0026061c0328cd51c5637b437086e702d607dc1618c4f06a6028c53e801315860044134800d030e00b447e8a3911ce1034226884881472a1473d86691c0214c46ce86cb1a2a02dc5d28051131e18f40e6400d8016061c006803b00ca0a4c2808097004e057c02084d3037a26fc4cd400d830e028c03280970a020a4c05c82090136030401385c106c209844938b4105be2b0c53e81db088603540c380650526140404b809b004e057c0608197050202e43918763041a25bc006838281ab2a142558a8505d61112051c065012e) (ReplayFast.packedGroup 6 0x2a0c045802b00ca025c280835307060ec4002879d03da2a040038ce90a62380453f8ded1cd605ac64e8a7d19aa38ac6ce88ef11f223ec60085d9044209b43f88d1504162e945568b1f0d5a0b341df8a69001200ac715808b1a2a2a04003806519d2335464e88fb180208843f88ded1b6600142ec826d174a2c7c16683bf14d239ac2988e0102d6082c55686ad06a614041498a7b190e048c01783bb03ba0a7c0098a7f0e4606fa009c17d0a32008454240098026008c391802500560194540800715062a8410387231c56022c68a8ce919aa327411087f11bda36cc00285d904da2e9458f82cd077e29a473585311c0205ac1058aad0d5a29f4252850106a61e740f68097070629fc293851907160e3426884d5150a39ec014807b028e15d43768b3703de069c00084a707760a0c43782df170604ac0044025804a102c2048c15034e129c0df81a914f6322402e8bb303ce04842458b33027e115c17c83bb01260774023804c804b00ac0328a81000e2a0c550820704121c8c715808b1a2a33a466a8c9d04421fc46f68db3000a17641368ba5163e0b341df8a6903da0d4c53f8e6b14fa02d42ba81a1004e0ba41778b951826199c73d8025034e07cc3ac87250081009e53e802b1502001c54184a500f62c0401480af01b1004e0158e2b011623ec68a8a831502001c0328ce919aa327460082210fe237b46d98d9d000a17641368ba5163e0b341df8a691cd614c4700816b04162ab43568a7d094a14041a9879d012e29fc42f816902b2040457086c104e2026c060802704120684583886f003a004c30e87c311ae02ec5278acb14f62e0c3c583bb02e601d2009ca831502001c032808b0a02025c1a988fb02d2026c2d9815915421c8c138833710be00143ce838314fe29f430e87c30026293c53d805d0f160a144df8b950ec61ecc17185df0af101061dd8bb30979008e0458065012e14041a98383000a2a040038a7d02fa017c1c5838d0de5008673d857503e5007653e8a81000e2a0c2528057081611a425f8c12802700ac540861d11c5001668a8021003a2b840d680230056019404585011bda2a040038e6b03ee05ac66a8e2b01223804298835302920ebc04b810b11fa367425d800514f60b0c6278ba5131e2ab435680130056022c1a985011502025c08588fd10ed004e5418db300822c7c60a8bd900aa02c44378a69170606841dd81f31cf6027c424400581160d4c0158501012e042c47e8a81000a18745a64005811602441a9802b00ca140416387ed012e042c47e89bd03ee367425d8a81000e33a42988e010042007457081ad000a008c53f8ded1cd605ac64e8cd51c5636cc6358aad0d5a1f541028c0113b208844c487f1174a2c1c58f886f1706004c1dd8a6903fe07cc73d86e10a320622048ca810c3a025c048409d950200ac30e88e6813300ac540835718690246015850106a62abc51c405394fa015c5408007094a12fc029408b805626b454087eb11e629f4003808b0b1a29ec0328a7f0386225444c88b105be2c44253872300b5022e0158a8301ba2a02042c6210c22308a040ca4f00a1013673e804c80ff0d1c1a18065029e2f5403586c304f62932037c0650526025c1a9814f17aa04840a18517018601ba02eca7b0e360172020c065012e14044fd804080fb12944fd80570816068c317855d17ce0ba43f68b0280ef345425e406f91e201ba03ace7b03e501c666a87f1095202a2037c2a50271015664e841314f6322402a402b950200ac003405594fa327442e83e0809b1bd40aa404783fa39ac2ba829f07f60762015ca7d008e2a0401580fd015a29ea023ca7d00ca29fc54083f106b603f4280809715061f0c02680d3101a29ec0a586e10cda293c023404d94fe0134391802b0eb229ea026ca7f15021f0c03280970a020d6c1f88543023a00ac0a580d114f604c437080478b120562020c1fb0ab900be66a847b0151001e03c804d135a2a14023802f1506015402389ad000e2d7c01f829302be01bc02081df14f901be03c802f1506011c4d6804d150a26742e984b115ed015653d86e107a626742588af6805f011c0118271135a001c5af803f0fd623cc102804d00aa01e401787e914fa29fc03786e10ae501be53d829302be1c6c03789fb150a146453e816d004600bc149815f0e3601042e98603036e0f0a037c04110f61f0c1094047935a0e0430e89ad000e2d7c01f8bfd009a2a1402a8079005e286c153840d1756247c48d8a83067e0bbc28c8365073e0ae453e84ab183a120453f832f18920f944108bc30f860164045867916c6011a035c5010dfd00be0178a7b0dc23242017c02f135a2ff400388f307022c92017c02f135a0e040038a6f17fa045408d4061824a04d42a8402f809a2a144d68007070200bc038807f00fa2a0c5fe884a805f29f44d68381009a2a14003802f00ea020403e8a8317fa212a017c0650526024453f87c3009a2a14133806b135a0e041b28519000e1fac11e872315b608241198161127e01843918293012229fc0268a8504ce0d9428c801900de00bc06987bf0f9a0504176881107ae01dc5ae891714750186541830105de100456c84ab10421cb421f85e900c21b340bd8ab700b21924462822e80fb0d9428c82ef08020eaa037c0070fd626b45fc8b23043101ae1b2804d150a146400387eb135a)))) (q (q (ReplayFast.packedGroup 6 0x404580c704f62a04003853d0012001400c827f11e2140404a83f507ee0d4c53e8a7b033a07942be80ff038200ec04340019502001c53e8005003a2a04003800114fe2bf40d88723037d0076235805c8003005c5408a850046005c4fd8a8114fa002447e800514fe03bc07a801d054607a415f827904ca00d4130861d013a06fc33580010dbe295a00ec08b00122a04003803f0a7a0fdc47e8353003a062c13b87ed0c01007600480f5007e2a0453f8a850efe005c01580070a7a27ec53e83f507ee23f404b80051522125c0f5801b0002278c00e804b0f861e4c52b80f311ce11c4081883f097d00760048a8100ca001407a8a8513f6025c280826501361d4400e40238ea2007e4fd8a81000e29f454184a500ae102c31784bf0661006e00280650a022a040038a7d1826098423480350136099200bca81000e14f457e800907ea0fdc032809706a600142808a7d001e005c103811f034a170455d815114f6321c00882650036010c07a8235010605c42e7849680372a040038a7d0116019400285c114f60024280820701da0d4c0be8afd02a2005c0078abb023e14f4132804b00362a14540800707160e343a88477090600e200dc9dd0fda006c0048a81000e01942e08a7b137a005c0078abb150a23f43a884b91061006e03981f103d223c2008ce7b150a15d4735802b1c56022c2988e011bda07dc0048d9d14fa345425d8c9d00ca33a466a8005133e09b45d2898f155a1ab437689bd07ea0fdc280826f12ce031c04a827b0fda2a440fa8c830fe22c1c31e83bf14d207cc1dd86b3050d00260458a81000e00140088009012e269c3f6850106a61e7453e801b003e29ec02e8293137e2e3c2fa401b803e00ac715808b1bda367464e8a81000e01946748cd5000a004460085d904da34545d28a7d022618f41df8a691cd614c4700816b0442126c4c78aad0d5a025c280835307060eb41d8879d14f6322402e81210246122c01185190a2e2a1473d81f90aea1bb400d402381162a04003800514fa14041a9879d00ba004c23580be804326a40d8401f94fe2a043e1802b0c3a004400488770dc2293c2c4802280272a042328006802300240458065012e14041a98383075a0ed41d889a70fda1e740028a7f1502001c53e8011150a004c391817d0faa145c53d805d00b626fc2be8161040a20a40dd893f0c5a18dc2ff87568027022c04b8009134e1fb43ea808b1502001c032800514fe1f0c2808353002605f428b852700222a14004809707060eb41d8879d14fa29ec02e819d0e36048411b89bf091615f463180ab03761d8c0c185df12c62a0a009c011150a15d473d8d9d011600ac03280050a020d4c3ce81ed1502001c67485311c0237b473581f7193a29f466a8e2b1a2a12ec00980090116025c4d387ed003e00240458097134e1fb428083530f3a0014540800714fa1f54235805c803f1f54015820700222a1454086110012022c04b89a70fda14041a9879d000e001453e8a7b00ba067438d829300fa26fc5418595056a239c01281290562118441a85a908d205ec12e4013982a231c1368ba5131e2ab435686ed002629ec6448051033a2f7431e81e7170a0efc5998a690037108400f4013837e29fa008c02b01162a04003841f0362081c10487230a02073c3088009012e0d4c1c183ad0762269c3f6879d000a29fc53e87c3037e11fc0bf8a7b00ba2a0c31d8029137e119c17780a7104e0cfc26b400991f639ac0158e2b011614c47008ded1a2a2a04003806519d205ac0088a9913122e940fb83dd19aa327460082210fe22c1c1208aad0d5a14041a9879d00362b840048d9d00262a04003853d15fa14dc045802100ca004428083530e46002404b8383075a0ec453e8027033a0a4c0af81170182026c13a875101fd004e31e81cf077e2a1473d80128053019404b8501052603040af8a81000e29f40ce853d0a6e127c0b685bd088609d462880fe804f29fc0df8a7a802300843918005011614041a9879d14fe0994008803d037e29ea008c005011614041a9879d04ca0084008802701162a0400380050a020d4c3ce82650e4629fc53e87c318a200c2013c08b0a020d4c3ce8a4d150a15d473d8db11a2a0024045802b00ca025c280835307060ed467485311c02001453f8ded1cd607dc64e8cd51c56367447d80e3097630045f786d30bb208841d18aad0fe202343568b07077e1bb44378a691706007e1dd81f280230084391808b012e14041a98383075a2a040038a7d094a013c550801f00220ba447d8157004e29f454080070116025c280835307061e740028a7f0a6e14f415287c318a200a2013c11907160ce41a289c905321b0a00fca81000e00845508a7d009e000c10487230012022c04b850106a60e0c1d683b10f3a001453f8b951826012401986210f86009c53f8a810f861c8c2938519003e2a144e3854c804f00bc29e8026805f00245408007011614041a9879d039e03140128a84805329ec245805c804f05fc628863f14f601740ab857c804b0014540800714fa1d44232805c804300ac540800700ca022c280835302fa146454285751cf6002404b8383076a33a4298800514fe37b473581f702d6327466a8e2b1a2a367447d80e3097630045f7822113121fc45d28b07131e18f405183bf0d5a004e53486ed03e61d4402040099b66) (q (ReplayFast.packedGroup 5 0x460a84130fe2025c0028a7f14fa12a40898b0717ba300468086c1190e03e400180148023003c53f87230eb1003e0158a81000e022c03285010016073c54285751cf607dc6ce8c9d19d233540028001182a231c13686cb08261fc453f87c30c3a14c47008ded1cd629f47158a7b191221740ce8bdd170a0aec4c78aad0d5a1bb400783bf14d207cc1dd80110102079c03b4011950200ac00488fd0002001c04580650a02002c0e78e6b1c5614c47008ded03ee367464e8ce919aa001460a88c704da1b2c20987f114fa29ec42e8c8917ba0aec4c78aad0d5a003c1df8a6910ee36cc73d8a850aea1bb40f983bb052606741fa83f706a605f4034807f00d6023c2328b83102a03dc05e886e801f3274045806519d233540028001182a231c13684130fe229f453d885d19122f7415d8b851b3a37b431e8d151325002e735802b1c56022c2988e011bda32740008c1508262a040038d1502d6019466a861d001201b41058aad0d5a36cc67487f11506367400288c704da2e9458f82cd077e29a453f87c30016020453e8a4f0e46129c0d481e719122f7453d885d170a2ccc21083bb03ba0a7c55088fd06a611ac04f805d15b202d473d81ee801700ac715808b1502001c68a80010c3a00240368db300ca33a466a8c9d182a104c3f88ded1b3a0014463826d174a2c7c16683bf14d239ac2988e0102d6082c55686ad15fa29f40d88a851cf615d4376846b03e60eec005808b005638ac0328a81000e2bf40d88e7b1a2a000430e800900da36cc6748cd5193a305420987f11bda367400288c704da2e9458f82cd077e29a47358a850aea14c4700816b04162ab435686ed03e60eec53f86e10cda01c42c48c0100d6080a005ca7b1912017402a885d17ba0064005842080030d4c2808a81000e27ec0008011001e063a008c023081629f402b8a81000e129400e801100ca140400081cf150a27ec0048097000a18bc3a8801f097e277c07a801b008a0712011c01d1502001c2808001039e2a143a88a82803b00ac540800700ca29f400488fd14f6170403e8877150500465408007011614040008a7d00120fd41fb88fd000a0064063809518b609ec13f87ed002e23c400e800100120fd4540800700ca00140638a7d07ee006462d801704fe14040e78a8511fa004464385c100fa1d44541401d94f606740f2857d021e070200bca7d0a2e04f2000c08b001223f400285011502001c57e853d002e000400c80c70766025413f87ed003a26f4011808b001200744de8501000202543f68a8111fa29fc1498829171e1bc437b80851125008e64380110a3206c41a8820f0b6a20a401f87b0803b) (ReplayFast.packedGroup 4 0x1c53e89670d82002401b80030012002c0078a84800729ec02e819d02420a4c01e848b03ce004453f8a81000a1b040008037012e000c32781b5021a03ec47e888880232a0c2528ba90a76019c29e806e801f2a04003841f14fe06c439181be80170004540800b04d6188c452800f0116025c0028a7f17de000407185150371003e5418a7d000a1b040278a81000e12941a980010a02003c53e80050d82013c5408007094a022c1a98a7f17de25dc00087f7147e025c67f8d0104fa16e4280806306920d141a082fb0542230409c89e107ee23c422981330d86005c25f817d072a304c65182ce801f277c550817d073a0e6c197400b80020a3c5408a7f0efe00145f78a9912ce098c04b8353001600043fb85011502001c53e87e701c6040c17d85831506016419f89e1094a277c1c98aa102f9002e000808b0a02233c121838311fa160a004ca81000e26fc002896714fa26bc02e4001802a00ac032808b0a02002c0088009001e26f45408007039e2a142ba8e7b03ee367464e8ce919aa00140008c15118e09b436584130fe218741fb80970a62380453f8ded1cd638ac3a886e11b661624437807f046a2e0c369816107762ab417e86ad17de1bb4608835d03e5005668a80650a02002c0088009001e26f45408007039e2a146748cd5193a))) (q (q (ReplayFast.packedGroup 3 0x27dc168874500bd000e0fb802b00ca33540b582c3189e000c60883dd0b862a040038a7d14f600140458ded1cd638ac6ce82930012002c541400999d2004431e800d0d5a00245408007002611ac0158a81000229fc280861d0f8605dc04c83b90e4601a2004c585102a00245408007000a29f402e8a7b00ca1704541819d03460d840448311001d002660a8d150056019466a8a7d14f6217464e8c8917ba2e14000808b1bda2a047158b3308420da45348009103610ac60082f88023000c111400f8816014a005c02b1502001c20f80010a0229f440d802c801339ac0ee829f150a39ec0f740038002001453f808b1502) (ReplayFast.packedGroup 2 0x26000839301160d4c0018501137a27dc55189dc800b2a140018a7f15021f0c003841f0041000e5408007000a29f4004805d00061404235800b150200ac00084ff051e06ba005c1cf1509002653d8003052600640008a7f150218743e185e900c200ac540861d00ca025c0008917000a1404473817706a6)) (q (ReplayFast.packedGroup 1 0x206c60040039502187453f87c300060d4c0038501001a29fc0008a8106a6000c002877f07260024506800a801b293c0be400b8056000428089f70f9d) (ReplayFast.packedGroup 0 0x2a0403c8003000200ac5408c9d00ca335467487f10442))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800240000004000800000000000001000a010000460000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800240000004000800000000000001000a010000460000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800240000004000800000000000001000a010000460000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 54, 58, 76, 85, 87, 100, 159, 174, 202, 205, 219, 226, 229, 235, 250] 0x40008240800240000004000800000000000001000a010000460000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j15.mp hpred)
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
    exact (j14.mp hpred)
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
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
