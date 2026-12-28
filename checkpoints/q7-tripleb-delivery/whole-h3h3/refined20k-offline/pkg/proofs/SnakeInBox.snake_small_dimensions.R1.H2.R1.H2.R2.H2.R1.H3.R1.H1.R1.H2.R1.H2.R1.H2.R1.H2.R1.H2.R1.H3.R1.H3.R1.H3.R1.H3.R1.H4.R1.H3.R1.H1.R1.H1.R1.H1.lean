import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b435865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x87)) (.fork (leaf 0x1c62cc51883) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xba56d236)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1b23542c855)) (.fork (leaf 0x1622bc568a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1762744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xd95ab248)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be35c63897)) (.fork (leaf 0x1e61ec3b873) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbe15c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1da3946686d)) (.fork (leaf 0x13e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xca58d240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e25c4781f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc357f23c)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee35c5b897)) (leaf 0x1101b1))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646a8c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1318b2))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1da2c45682d) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023fc7e881)) (.fork (leaf 0x14227c4c821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xe95cb252)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea35469855)) (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbf57723a)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17a2b44e88d)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdc5b1360)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0d416825)) (.fork (leaf 0x1762bc5582b) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c5786f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xce595242)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be36c6b8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x110a1f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe6dc6250)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b857)) (.fork (leaf 0x1021c434831) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc6d8623e)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1622bc568ab)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12781e)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbe15c27847)) (.fork (leaf 0x1de2bc5582f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13e2744d893) (leaf 0x141852))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xd5da4246)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da39462865)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x139842))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb6565234)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e470881)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xed5d3254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0x12c828))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x6a054)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c638a7)) (.fork (leaf 0x11718f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xbd5732e4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023c440871)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdb5af24a)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x121812)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023846c8a1)) (.fork (leaf 0x19226444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ba36c668cb)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1288a0)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 15 1 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x104a07) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1da394568a5)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xe05b924c)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235464859)) (.fork (leaf 0xf21d439855) (leaf 0x106605262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x20230440841)) (.fork (leaf 0x1622bc558a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1722844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x123896)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb4561234)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xeb5cf252)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b23544a855)) (.fork (leaf 0xda1942682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1111a5) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc157b2f4)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x134838))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ba3544e895)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdd5b3364)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646b859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622b45282d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023c4688b1)) (.fork (leaf 0x10d197) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122894)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe7dc8250)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x124898)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11518d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb8569236)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x20238460881)) (.fork (leaf 0x1c22844e821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xeedd63aa)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43582d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x4f01e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de3a473867)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215422815) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xde1ac33863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12581a)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1e61dc39863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xcb58f240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x2023846f8d9)) (.fork (leaf 0x19224444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be27c4781f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe45c1380)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 14 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12222408809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xc3d802fe)) (leaf 0x10e1b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec3986b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1be36c4f89b)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f45682d) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea39471865)) (.fork (leaf 0x15a2744888d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb355f2bc)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844f891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xea5cd252)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc05792f0)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x17e2bc4f88f)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x145683504))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb2362)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x15a29416825)) (.fork (leaf 0x15a2ac4682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4b817) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcf597242)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239c728e3)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f47a8bd)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe75c7250)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc3a873) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1d22a453889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc758730c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17e2ec578ab)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63746d8cb)) (.fork (leaf 0xea1cc32835) (leaf 0x10960b264))) (.fork (.fork (leaf 0xd216424809) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10e18d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11b806)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xee5d5254)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1da1b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x7506a)) (.fork (leaf 0x1ca29451825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11d80a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10d613266))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023f44087d)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1422741081d)) (.fork (leaf 0x1762bc558a3) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xcd593242)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe65c5250)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c437851) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x11f88e)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1de39c578a7)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe0dba24c)) (leaf 0x1131c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23646a859)) (.fork (leaf 0xfa1d439865) (leaf 0x107607262))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19426845)) (.fork (leaf 0x17e2c4578a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e638c59873)) (.fork (leaf 0x1b22e44c889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd4da2246)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744680d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb5563234)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x12a8a4)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e88c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e434839) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x17e2dc4f897)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12689c)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2c45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd159b244)) (leaf 0x3783f0600bd1682b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb155b2b4)) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f899) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x129822)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae34c63857)) (.fork (leaf 0xf61dc39853) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xca13422843) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x120890)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1101df)) (.fork (leaf 0x18624c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf37c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1be36c6589b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xea1cc2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b62744d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e2444788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x85)) (.fork (leaf 0x15629451883) (leaf 0x14c868))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12b8a6)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x4e01c)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15e27c4780f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbbd702de)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xd9dac248)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be35c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3945686d)) (.fork (leaf 0x16e2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcad8e240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1181df)) (.fork (leaf 0x15224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xe45c124e)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde1ac3382f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc357f2fc)) (leaf 0x3703e0600b91682a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2ec4e89b)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105603262))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xea1cc1a833)) (.fork (leaf 0x17a2b45282d) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd259d338)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea394718a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x138840))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb2d5e2ba)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1822844f891) (leaf 0x14a864))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xe9dcc252)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 5 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x14224446889) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xbfd782ee)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ba3344e88d)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdcdb224a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xe618c29833) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xae12423843) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45582d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x114a27)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xced96242)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ce39471863)) (.fork (leaf 0x19623445883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe6dc638a)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xda1341680d)) (.fork (leaf 0x1722a453889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2744c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xc758723e)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12789e)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1101d9)) (.fork (leaf 0xea1cc32855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd214424809) (leaf 0xde19c27847)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4e89b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea39452865)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6d66234)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1c22844e891) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeddd4254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3282d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x72064)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239c63867)) (.fork (leaf 0x12223c46889) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xbdd742e6)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x2023e440879)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb024a)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec39863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1181ed)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x121892)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1b235c6a8d3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe5dc4250)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 3 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11f80e)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d85d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3945a8a5)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe05b9370)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa212422809) (leaf 0xba15426845)) (.fork (leaf 0x1de2c4578ab) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd45a1246)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xae15429843) (leaf 0xb4d62234)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f470881)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12a824)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3544a855)) (.fork (leaf 0xfa1b42682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1171a5) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11e80c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e434859) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1ea3545a895)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1422744a81d) (leaf 0x146685286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12681c)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e00260))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xde1ac1782b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe7dc838e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c4b857)) (.fork (leaf 0xea1cc31853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x120810)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x14624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1be2844f81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1762744d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xd7da8248)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11718d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb8d6a236)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x5)) (.fork (leaf 0x14e29451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12b826)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6704e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x11318f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbcd722e2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xf61cc35863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12589a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61cc31853) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4207c0e81b)) (.fork (leaf 0x15e2b45588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1121ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xcbd9031e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x2023846f8a1)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x128820)) (leaf 0x10d1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xc4581300)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1f61ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f636c5d89b)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2744681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdfdb836e)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x123816)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ca38c628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214426811) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xeadce252)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3646a855)) (.fork (leaf 0xe21b43282d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x640a813024043084)) (.fork (leaf 0x10f1a5) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b869) (leaf 0x10e615428))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x17a2d44e895)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdd5b324a)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1941a825)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023c4768b1)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122814)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x1378be))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc728e3)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023f4768bd)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe75c738c)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc7d8830e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x14622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x112a23)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe2dbe24e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1ea1d439865) (leaf 0x10960b414))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x124818)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x10f18d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb7d68236)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023c460881)) (.fork (leaf 0x1822844e821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xee5d53a8)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x79072)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c71867)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11d88a)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023fc4087f)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdc5b124a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x103145) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc5588b) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xcdd94242)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623445883) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10ea1b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe65c5388)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c437831) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa25449815) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xc658523e)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13583a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee39c5b8a7)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe0dba372)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1d439855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e634c59873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3b472865)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb5d64234)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e478881)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xecdd2254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3584f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12620c09803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13625c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc2d7e23c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e42c839) (leaf 0x110619268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1be35c4f897)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422744681d) (leaf 0x144858))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xdedb624c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x131832))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b44682d) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d479873)) (.fork (leaf 0x1722644b889) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd1d9c244)) (leaf 0x1171bd)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da394718c5)) (.fork (leaf 0x15a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb1d5c2b6)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61dc39833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da394668ad)) (.fork (leaf 0x10f195) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc9d8c240)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1141df)) (.fork (leaf 0x18628c41803) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x2023e4748d9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe3dc024e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f636c698cb)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xd8daa248)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a844))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb9d6c236)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x7)) (.fork (leaf 0x16629451883) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf05d9256)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fe35a8a0e88fb0bec250445d88ba283a23cc38b07f109f613e8279054110d6140843488e726244b9446f8c520a8a234c8db11ba0a8a22bc8ad1166286a222c84f0889112644b888f1435111642982da886b09fc15044318cfa2ab433b43a9871e0ea45058999085510be29d8a0301ae10b607f8101054910ae3ce892911f1108e22c841785f20bdc15043e1872a236450542659412207c132882287b30b3416982a487a339c47404303860633f21e4c30319f50f0e1818cf8875f0c0c67b40e381c630521d6c0e318250e1e0718c10870b038c607438381c6303217fc2ff180d0e0617f8c0486ff0bfc601437b85fe30021b6c2ff17fd0c061808be886d70c045f3436986022f921b3c30117c50d8e1808be086c30c645c0435186322dfa1a7c31916f90d3618c8b7a86970c2c5af431186222d3a1a4c31116990c4e1898b40863b0c4c59f430796620c741838b2286730c7458f433794021ea2198c9fd0c290cae5008504864f27f4278432593fa13ba125c24b0f42282a191c27b07f90c86214831f8c4219ea18dca070842098415f43158bc6179450d430f8f3624a43df430d85d614b43fc8520861303d450243059a263454131c263140d0c0e678800119e5011e1538047055d0c065ee82ed17bd0bfe5fd862d17f905565f58a5517d9038e60482f11815037e5d880df1765002e0058bc317622ecc0aa800b062e0c645e180e316e22e045c9800b178a2ea45ce4155970a292c5c340e397662ec45b38a4316d1002e18f80e306322e0c18b8b75062a2d941888b5502aa0c04181830506120bfc0058e7f1cfa2b92005c00b15e50bfe17f8b0086130c34585430586122c62181c30516510c061808b3882ab0c3c5a340e386320c5c185831106262e5c5cc8b85170e2e045b88b7316ce2da45b08b4f1682038c183830316422c8c58e8b1102aa2c3a071cb3116562cb4071831a863f2eb45ce431d863a2c341708b0e863b0c0c588431b8b7a281218ccb7705de2de218bc30b062a2d8a185c31706320c2c183830316662cd45968b2116462c745888153161d0c661898b42862f0c445a84315862a0c4c1878b44862b0c445a943139676000c59e431196920bac5a5430f86020c2c59b4301860a0c04593430586120c1458b4309861a0c24584430d861a0c3c73e8e7b15c50c3e0058af0861b0bfc57f430b86020c1c5924301860a0c0458a430586120c14583430986120c2c73d8e7915c10c2e0058aee86130bfc57e430786020c0c5894301860a0c045824305860a0c1c73c8e7715bd0c1e0058aec860b0bfc57d430386022c0c18183051cea39cc56d430580162ba2181c2ff15ed0c0618083031cee39d456e430380162baa180caf905ff27fc57a400b93f62b9a004c009151e002a17ec009151a002a17dc0091516002a17ac0091512002a179c0091506002a003c00914d2002a002c0051456001a178c0051452001a177c005144e001a001c005144a001a000c0011446000a176c0011442000a175c001143e000a170c001143a000a16dca0113fa285a152c9ff13f62852151c9fd1402284a150c9fb13fe284214ec00b13f20022149c00b13ee0022148c00b13e60022147c00b13de0022146c00b13da0022145c00b13d60022144c00b13ce002213bc00b13ca002213ac00b13c60022139c00b13c20022138c9d7001509be4ea800a84db2564005426b92ae002a134c7bd000d099e3dd800684cb1ee4003425f8f6e001a12cc7b5000d093e3d98006849b1e2c00142498f0e000a123c785000509163c0800a84831dfc005423f8ef6002a11dc63f000d08de31e8006846318ec003422f8c72001a116c637000d08a631a8006844f18cc00342258c62001a0fcc56d000d07d62b5800683cf15a400341e58ace001a0efc565000d07762b1800683b3158400341c78abe001a0e1c55d000d06fe2ad80068323147c001417d8a32001a0b1c517000d058628a800682bf1444003415d8a1e001a0adc50d000d056626b800282af13540014155899e000a0a9c4cd0005054600384cb0009053e00384c90009053600384c7000904ce00384c5000904ae00384c3000904a600184bf0001049e00184bd0001049600184bb0001047600184b90001046e00184b70001044e00184b5000104462578008821b12ac004410b893e0022084c49d001103f624d800881df126400440ed88620022074c42f00110386216800881bb10ac00440cb870e0022064c3830011031e13a8004818b09cc00240c184e2001205dc26f000902a61368004814f09ac00240a584d20012051c265000902861188000813f08bc000409d845a000204dc227001102660b18004810f0584002408582be0012041c15d000901fe0ac800480fb0554002407b82a6001203bc151000901d6095800080e304a4000406f824e0002035c0a9000901a6053800480cf0294002406381460012030c0a10009017e04f800480bb0274002405b8132001202cc06b0001015e034800080ab018c002404d80c20012023c05d0009010602d8004805301640024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x183600387828c0f00043c642f585ea256a301c8f914150bee17d89c0895b00143df42fd85fa12b2069c0d3140515be177856e8c03209450445ff90422822119c0010465155e04b8a010aad17f64118a088bf70bcc46543b7876e282a2fcc2ed02590e2617983888bef0bc432045f585d601b2066c0cd1405035e06b8a02819f033c50140d181a2280a06ac0d5140517ce170802a877f0efc50543bb8776282a1dcc3b914150ef61de8a0a88670bd42194065800601921fac3f514190fe61fc8a0c87ef0fdc50645f185da180a115c00704550b061608a0687fb0ff450645ef91f6282a2f6c8fd141517ae47f8a0a8bcb0bf44ec42c98592281a15fc2bf140d176e4ba8a0e801300244ef45d992e2283a2ebc8f51415173e4bb8a0e8b9b25cc50740f381e62812078c0f11409116e22d8a0e8b97172c50245c985d614822e3c5cf140916d62e38a048963173450243698b9228121a7c00909610c4e1b4834f17a22f4c5e48bc7173a280c0838a0517622edc5d08313170a16345c3434f869e2ec42da8a03173a2e841898b8501622e1a2eaccc5042e330a2e9c737156a1cea2e8c283050a0a822adca0f13561ad42ad45bd91022b2444345bb98921a24625439387260a8207bc0f714090c7e340831e844b10c4112868505b50b0e431886b1435013650382bf0586095402682a48b2b1654597434f869e2eea27bc4f71c8916de27b8e428b6b0d3c5de45758aea2d6a2b5c56b16d516ce01c8055055116c66af82d51ac116be64c870f193516b66cf88551b41091e44182470a3d16ae15380a7055116a614388828b4f1db427f867c8b4b1a5c0d382db000a0a922d1ccd70ee233522d0cca71932299c64d459f90ca286a2ceca03019e291c066459b8eda1cd22ccc58b0e6910a62148a068b2f0abc51782aa8a77112444344f590a2213450d44d98a76130e50180d7145e034a1a8c42702ce0ffa1a5c9cf09e90c662a985c6862f130c507430b8c5619ca027c04f140d0c060a1821303090bfe28182c5858a281a0aaca0b071e10241db40fb85c21362071c7f90fea0a8a06fca050612290407d40db910a2b3444040b3912a226c13e8522801705542cb80e305fe0c445fc830106a20d2c005830b062e0c645ec8bc717b62e145ce80db170a2f1c5ab80b31405036e5af8b7301be2e1c5c28bc9178e2d9c5b480db0b6a281206fcb8116de2dfc5ca8ba901be2efa1a5c34b171e2e745d24351973a0d445d48bc100162f6a2cbc16d1845055661a8c330b2e0554612459786222fd41c083ad06d705b4610431186d6165c1a78bc106220d445d5459797ae0d3c5dd8bb117662f545e48a4f178d0d3e1888ba517390c4e1838b8a86230c1c1a58b90860f0d3c2cb859906220c4c2ca83068b3315d45ae45978ad62db22cac595140a2cb42818b2a8b2b2cac0298b2c8b03338c0038ce48aff34840028d228afb34bc1438d308af737141bc8dc68af3385420e8e1689ef13dc72084771c7d13de27b8a0e8aef398417e8e6286c339a40048e6a86a30d2c5ca83610ad60c5c5b8434b86a215dc2ba834a8aef15ac5b7457596ae280c0408b5882db305c60c816d141915ce0f681d30ae301e4501456d8c561da4380420b9932082c64d456b96ce025c5b444998c561da424c456984b60a0c11945678c4219e22b2ca0b11f62b1447e4563903a2822174c1a91431089633982250ced0b9617482e50549158604682a48abf367c6d0886d141115760d381828ab7283c4b88acf12f10c8e5068421064511de23b847b88f6282a22fc45f141d1556502858b0a8b1db42e34481940e0f6415280450901029619d80a5068114fe50383770a7b012c15f447b930e11ec5074539835606b41504047855e011c50583bf076e031404182a48a6f2834209816907e914ce0b3813b032a062a298c1eb0276075a1e6ca0b08160e441db43cb87960f34152452b874e0e941504529940e0de41644287941a0a1c50345259412208c5628824838728142e481c30b8d148e1ec82a88a3f207c504451d91ee282a28cc1ed0549145e6fe892d1bfd1456222833d0a2721a443782da8a232224553888a8a1f1a4450d450d83a228dc0ea440d881a2832285c28707f10fee50683fb14f20fd2029c053140d0f861f083f4892f203c24b45078d661ac4282c7c1054513ee40687c1110513de71f8e4113162822279c67b152a19e2278c2c3140d13be6278c6489db32640f88c9a89d71e4c41240f981f22812273c6450e7d1396506839b08420fca270c827141112761c7849c89bf18243014321884e0c821f9c3f31419136e0df81dd0b95135e71482f51c5513563d3891689a737f46ff8933126a0b6a268c0fb140903d65028a3f01e9133e4ba8abf12f5025e04b8555140913366bd8d8a8997373c1798dd08993392c26444ab89563952264c4ab1ca5131e493892514350de61bc8a06898b26944cd8a1a8987118c53184588983172c54a85cc897f1c2438144bd83be0b6a25dc60f05b512e60d7845e896f1aac30144a19366128225ac6450ec612ce341867a895f1a0c3438a1a879f37f41e78dfe8957393c17d8e5089531afc35e82a2894f11a44b844a18c561bea117c1e7045e0b6a24fc673156219d224eca0f035e11d4230449b8eda1ce224cc6b513561bea24bc80d0545120650382c714e60b0a163c2c7140d) (ReplayFast.packedGroup 6 0x5f66cb8da682bf05f40af867c8fc333fc3cd8d008fb70bac15047d388420ff23e8c0dd14311f3636b8ddf0f7e37a43e5cdf51c051efe2bd83c90956168c1b584c907591ef638582da8f7731e464643938726283226ec4dd01f51ee630f87090e011ede11d82290e011ed6506840b07f51ece504879f1332147a3d8c54f0b911eb60768a188f57107c20083fc890718ac2a989b30df511ee241847a8f53282429a875a8f431d24273479b849628221d5c3ab0766118a3ccc41300760a9a3c8c2a30f0203ea3c6c6230e011d063a486450e811e2e21483f68f130e543bf4123941e124c18b41218246048450c47878ca21cd223bc983141e11dc0d7845e8f0b1cd4559873a8f07104c0a0878302d606123c1c413028208f43be81848f03193c32682a28eff19441fa477d82d20a823bdca0b1436131c49c85ee8ef307d40fc860c8eef138c07d4765941214b44cc875a8ebf282c4cc879f0c05192632484de8eb728243cf8724897f188c25f47598c220b6a3abc8cf11a20a8a3aac7950c0d1d462a3870b0dff1c0c55786fe8e9724a449582da8a8315042904747807218521c9c3f514b60ff21c8c39107251cc6507849308b20e8e0db81b505410e863b287430e75087e10f873a832f0e8c1d082a0831b06340cac195032e0a92397c213026a06121f0c8cd07c210245054171806205c42f9472d8b061722395c8d511ae0a8a394c89b1411093644d88951406104c01d82a88493092412689168e4f36a46c98d7d1b051c9650488950a3d1c8632287490e790e2e32785910e690e1610481cc86471024506838b06450d9e204827b07f10d3637b8641194a1c3c1818cb706ce0dfc32a8c91069a3514389866d194e0e146b38715099a32ec6bb8d8506f60e1c6a38d571ad235e46c386771b321afc6d386c51b661b5c1d7857b1bbe12ac6f483811bea0d8470184c90792168a38fcd811b291c5e6c08d908e2b358c6ba47139a7e35421c2cd3f1aa90d361a6838486ff0d341bf470f993e32ca386cc9f19711be62bb8c888def31d464446f598ea323a1c1c38318c905b60b68c408de730a462046a182da30ea2bfcc29187515f62bc857f194115e62bb857d191515de2bb857918ed15de1c1857718cd0e0e1b6838318a10db60b6836d187905b61b1816d185500ae007800d05c2012c13e802a8b4b1a3c0cf85a48c17193c3b685870e6912de32688d105da189c30584b68d3f1ddc3af45098eee142227cc8c109f118664db86188aeb2744393456b93a21a8227bc9cf0e490ce64e7869e860f0c1c5db83390aea2f3a1b1c30706c615ac5dc44d789ae13da2dbc4d70b6d15ee2bd85b68de337ec70446e79bf23822372cdfb1c0d1b5e6fc8e068da737846f746c59bc237b235fcdb707851aee6ce8dac8d4b366c6d646779b3a36aa338cd9b1b5519be6bd8d8c8cdb356c6b6466b9aba35b2334cd5d1add19561828d4a8b3f167c6a64303997e0c0a329ccc10605190e64b8caa8c833254655463f992e32b231ecc6d190118ee6378c828017002c62e46398016316a183c639060e2e3231ccb8917450d8672c8360875b395c1b043819cb239721b5ce571cb90c461888c4486930c44621400b8622002c6234313869230b2188c63906d60eb41c0831306222fda31cc349186118de1a48c2e86c3396c1b044ab9c9a12aa27bce3d09ed16de71d84f68b4738dc2db44d79c26135a2bdce1109ad0f2670783c88787370c1e143af9b820eba265cdbf099615ec6e444cb8996374a182cd0f0609167e6888304870f34341c343859a160e122cacd0907090dfe682837e8607334c181437b99a20dea1b3cccf06cd16066668366869b33241a6457f990e15f6639857998c615de626838398720db60b68c2686c72f3419c416d8aea05b41c1836d17de2f2c1b1416d82da306a2bacbb50ad72e245cf431d963a0c721e8cb1b06390d861e883610aee399a1b0c3611cdd0f461e8856b0aee39922b5c3611cd9135e26b8e270af2387226bc4d71c610f261e48e250af2386a1e4c4d71c5d0f0e1e1857b1b990f0e2658dd6875f0ebc2bd8dca875f132c6ea4305875e0f0c1828d1e878715fc69643af8afa34ea1c3c387075e0c1468e43af8afe34aa1c3c57d1a710e161c28387060a346a1c3c57f1a510e162be8d3686ff0dfc1c283051a310e162bf8d2686ff15f469a430386060dfc2d18ce086ff1604677437b87920dec2d18cde86f71604676436787860d9c2d18cdc86cf1604675434d875e0d342d18cda869b1604674434986920e1c1898bf306fd0d260b68c1e86730ce41c2837b06ce2fc219cc16d18390c761a6856b0aea0d2418e83390b290e561ca88d31415146e70f84291c41143e6de8dbb113628220bbc0030d2e0c5427f851a82eb05d40bb80850a45108e428884d0a1e11120b7ca0f091e108a0a4ca0f0926108a096c2ed02de052409645279b3e36842af859e8a430bac29385208a5f0bac29785208acf1a042b3406d85d601cc03646358eda16622b4c0010ad118ce17580ad011e01b2318c9c90b31157601c855c89bf0bb426f42f385e6218c465430f800a0c3a317c68f033e2f245e385e10b4a0464501430d8b1e1ab4186461b868a290419f461791062a944454615830e29440c440f581ea03e226dc4db140902ae17780aa88c31184507445988b2283a231c463141d))) (q (ReplayFast.packedGroup 6 0x1ad43b48784865314a4443424b8d5e26244be420f8c062aa42f5410b8d6a26ac4be40fd90de1d2c06ec00306b20a92064c7691271031e01d818480e309ec291404794121fdc4e6844b0b22163c0238469140e031c03886b5135625f44c183671415031e21c8a090fee16442c7846908a2112c4e685930b1603745038a050946129406389830d6a26ac4be40c79406282c09c850d0bf20f8c1de80c701320a9421680450132031c152810b140600dc1ec88bf00ca032407e41318496055207ec09b0f5903763fb86af131226ac4be40d590d20b6a023ca03139a128c252843908961104228844f07da0fac1ef80d50102011c2c882ed0b1e0a8c2c58a0514121fdc39587971306147c2ff887710aa181c1318968808f280c040859105da163c151858b140a28243fb8469008e28242c58a0510aa0d74501859301ba0cbc1948a07083e0af44bb40dd92de281a023c4eb12f21ca443b80470496181c50387a712f5035606a8a090fee1644176858f05461f0444a85110b1625c450240d58b1e164450487f701aa04c4357898908d226ac4be40d59406257c2c58a050b260a94216803709860354064872901ba0d7407e841f140d03f61078a1881bb280c2c882ed0b1e0a8c50487f712c61f444c484e10f360efc07e80dd11be28624bdc26312dd25e650586010f3604e41db44eb941222542754977908e03e24bac097012a12624b7c37712dd25a65038377111625a24b9c139039d25c61bc87930f821fdc2348607140e210c131896f911625a619d809709311f4610787d092c728243cb898309c11f46505813903a20ef408587d092bf02a4060859692bb1e9c30348df8b1628145018593041e237a4adc98512f925663a48139128104c609885f900fa07424abc13512ab084c0e7495382720eda3aac7c10ea90b7e16f8a1892871abc3a485d29283086c0e749398d6a1e12484c6450935240e2c9880f01ad240650382c5059214a451a85bd11ff162c50248fd8ed20e2a47dc8cd11f326a44be480f8b16203c50148f78ed21c823d8c7490e9e061a2c6c591092d02c6058858d140916162c287b09193281407f808b01ed22a66248c4b033e069e0d382a491170ddc04a833a80ff061403f8186896328141b48a9d0961211e081810514311d063b68740894f283c4d584a690670c1c1b1810717611f36394837911151efe6d986d7075e15ec47084ab1bd222ac6fa84c91c060f242d1449b8b16126a350c2f105b5146e3958754863b146c18e88468a37282c18e8df70de223243df43d187a222a21c1c3d1186e280c4198b9d0d4213bc45283828a1f0c74287851b1ad635e46b287cc8d7f0c743df46378a1e1afa265c50f099516561e8863686ff1f841bf457d8fc2165201fc3d1007e15f465c43878fc20e1a32ac7e10ca90d261e8834886270f44189416d807e0f440b6431187a20c4237cc3d1007e1be22bcc3d1007e15e247ac03f07a21a82476c03f07a215f465948e787a200fc1c1436d87a200fc1b6436387a200fc1b1430787a200fc183434d8a361f8418e850f069915de1e8803f0aee323a31ec00b0c7918ee005863a8af70c742bd44d7863a135a2dbc31d0b6d0f2618e83c88da7146c36946c58a361b121d7c50f075d0f0e2878db90785238e28d8ddc91c3146c6ef48df9406040401a80d68297052c2fc4041830a01040c547fd94120a8c3fe87930a3d0c26502837701ee0c24048804b0541236635886b30ed218ac12482a30f02055c18548d7918e0e2450c47ff8bfe2b042fe47fd8ffa1ffc15145db9356260c2ed48d386aa02a4152435b9932082464d435586aa0d6c50c44b9941e124c25c48cb8eda19f2464c5171c05231e16782d1143123161ec82570591230e040851e91831f0c44a8882917f280c0688a3701a922f6506841302ce0fe245dc07903da075a45cc141007610640c748b1940e16c46b448ad8dfa2adc37d46398ed61acc41b400b87a218e40058829186d002e1a4800a8a3728346ec83951bb50f465f5814317d90c7628d8a0c807f0f4401f831c9157397c1b048a986260c42453c5850a9a17221ffc42107fd16262c485010eed22962dd8c24914700bc20588a18282061244fca090a6a21bc2b14043808600b42f94899812e154c19f40fb8b12140407d41079792041c5e3425f84be247a449c5850b120a8a43dc04b10eb00bc2f945b58b96056c2da440d92821034505487384ba08ca438c0330be5089e113867484bf097c48b485f88ce11922efc5df0bba286a42cc40b07e91f366bb8d891b2e1f322edc8cd0bb5215e2a987048803100450c48498d020b6a423cdf70de21efc41fce031c0a0f3c6f88df28f1f1e3c303483d99321c6464d48378a9a1bea183cb9d060d20ce1e8803d063920b66a18d52905331240cc8c4a904f367c1af8da08847108c2fd8a1a904b188448f82370cf5208e6f38df282bb0c2c315815c9043312434b8c4a903f31c463c481d8c3e19ec11887029037098c1a248198c3e1c04118867a902f071c16d48118282073a407c101140906fe0df8702901b326438e8c9a8a27367c2898da0837f07640df85fc901707e40ef85fc901305041de480789c2079428f47eb811202aa3f3cc490d1e312a0aec15d0cf51f3635d87270d7e36cc36283af0f991e36384878c8fcb2f245e38119023e0a923f1c5f10545) (q (ReplayFast.packedGroup 6 0x361c6bc8d691aae35242be8581196e328c6468c7918d231542bf883281ef35f450385b106b6317c638863d0c86175418183791a9e378c505806700b601844138959127235cc72386550cda133407b8d7d127235cc6a78a070b620d6c638863d0c86175418186550cda13341bc8de31416209c4ac808100f214945cd83630afe31546348c79192614a465d837b070e351c6ab8d691af2361c33b86370d8a20c40c040f783a6258c10381ff190a235c50c8c9106ca329c5cd8cbb06c60dec2bf838718aa351c6348d5718f235a46468d79069a03dc5d988e68997018c09a841689871da439a87810aa214bc4b184a087a3273449c810d11060a1c5038447141a109c45e416586262e1c61f86f3186e0c1c1b18bb11736105c02580af02ca21d21b3cc2507a20c4c62b8c59105230dc61f41818a2e1efa0bfc36d11ce13bc4148c36821b113421b806314a201843948571100903de6cf8379116a363c3388d7d0c6e361c36285170f7d017650280f7146a134202dc05b00ba074a06bca0300f2130a050cda300d7238c6d884ca80d31134031836700d610dc09a8a51030205fc03081d3040e07fc49c89cd1406167406b8729021a01f444180a1013a281c03482ab141a1294463436780f2280a035c64500d6018c0a18437089a2734502813514a205fc49c806114161dac39c87350e8a1d4c33286b3140601e40668729110e22dc457841714120b8426380d38eae159204fc9610e6901ae4e6806b0c8a2502035c437089a019c22684371272273406980630272111c50684a5094601ac03c8a0280d72834030888706f2281c0e9820703fe280c46384c300d60164441828707da0ca4013809e80d725a41b3406780ce01ac0e94969883e24d639588d6813f027c15040698f861f0449a406180c201a40e948498d0a212249ac9610ed21e123dfcd9f1c8e363c19e8d9704c2369c6f887be81a719142268437139a25a44e6844d086e15c449a872900c604e44a08417004a034a4b4c571126a1ca44a080cc92c7008400c8519011a02aa4b0c6b30d620a8a49ac06903a6085c49a495f8042007c00c85190fd52566010801f0fca280a2f2c9930bc9250610b87378e722af439b4063886e11344a08063039e084c50149418a1a280a49cc7fb141124ce5068413126524d639c8abd0e6d14163e18504926719441fc4461941e116c53f84609067280c5ce80b1170e20ca47cc0c10549237e0e7806303a9235664285af117f3234651481b94062e7441947eb885a1faa28cc1eb0a312016501803b04260332027c04f0eda19d23e8c6810c3e19ea2d0c801100a0a8a203c8050aa21722200c407080114a665485a1190a3232260ca0704f60c6a24cca07058a29c4278444b898228121edc83d101a0b6a10dc21b09350f5e23488f887a7102403841558342069450c4131812217d203ec0ad015e0a82023c499141604e4228844b08721294251807d140612644e681310a52011c2c58a050b1e1644505840902aa0ef412183db07a60f5c50482a5085a00dc2348a0702160f640228071131201941b288bf0a191cae1b28a188a531ad40988a0b081214a409c8a0a8a5305541de824307b628241528003126624bc49a893105b6174c2948941010228dc27d87850ea61d143b782c3089225e224cc135093116ce2d585b3054916364708de88933126417689cd0fa216342c8858f0e56042a3e8ca030d6a27342e9821709f61da43c247ad812a0cfa3a7c72900e114a63a4874f09f705a406341318fee2822064c74d12761792023c58f05da164415187c10b16281422784410872011c098858d09f6235450581390b1e0bb42c882a311aa282c50180c90a5113ee3d68606895313ec44187c3095112664c18a088797109c1b3407d80fa280a1e3c5910b1e0a8a064c96d12d6258402389cd08721104228844f01920f1c2c785bd0ba60de44ac808114121ffc2e48097105e0d021e3c3c7026203cc4ab43c785da174c4ac80811412225446087fc81e7020439240f181e2291c07940c9939a23da03ec135019201f44b689cd11f903260b4807d139a11a44b6858f0ed2032439d8217018d01f60238441089e01f42c58a05140e12642278441008e0bb403e858d0b1628142c8858f089610e409887d100fa1644176858f0546113c2208439008e04c42c68a030b16281440d87ad0c0e0a1c46f8451089610e450289cd0946129450386b5135a25f4504824b13061434505824308120ef404c810907960f1c1ec842d0902011401b806506e622fa46fc9a907c5126619f8097012a126245fc09b1431206e22784410872273402382ed00fa16342c58a050b22163c225813114121f44085898302a91f4617682a3140e01bc3d68607050e1f442148421135624823e8c41307f11eb63d382630c3504c62c882ed0b1e0a8c5048797141604e4098407d80fa280a19fc34114e20cfa294c1690426031a03ec9cd05da14a424b810b0872112c22889650fa228244c48983141604e4286807d139a1da43c2407d82d2102c10985f9077a010403e87ac8fa310e42258a091306282c09c840b076d1eb605d82a48b271e9c40d4529939a1ad447e45238ed61bea275c7291105083e1078a0a87c72484556891a865f011407a4047808e0cba040c0811405031e20980c6865f05a4501803b08261cba023c047139a) (ReplayFast.packedGroup 6 0x143a1c1c9f1143e0e0a35fca210d7d1c564718714807f27c450f803e8cdf238c33744cd91c613320b6c9f102d91be64f88a1f0df115e64f88a1f0af123d64f888f491db27c450f88ec91cf27c450f88e686db27c41b6430793e20c1a277ca1f09dd15de50f89f10aed18f650f863c8017287c0058c6d190512ae51084aa899328842644a4d91c635da525ca1f18d5292650f8c68948f238c6bc4a45828211d41e04463941e119c24384629487283c2318a6508b52906310892b13b91ef638487bc826f04dc2fc4a3f828211d41db4a3d89da321251dc6ad0f4128e650783170362105a51bc007143128d63cd85969463329463886f6945f080450c470d8e1a0dea514c03b145128ae1bc88b5067928a609b8a2788320612512c375069d288e3cf89e4825f04bc2fc443d941e1fdc21e4a219c8e26d4724463b943e31ac31d4209992614a2102c209040a0a9250fcc5f0d6e318250eca0d08260e4a50bc3950efd0efe6af82d51ac10eee1df8a57077521c66d18870942b00e40384a138b1a37d2508ca0b125217aa3bec16b0ef91c3e387837e87a70a9401b83d2940309ec4638a19083e0b224ffca0b1252083a133c343148a0d12127c24f04ce0f8a4fec47503a927ee0a089f890130e3c23a880884d3096413483e293f3084c45d49f793e228145d9810706d927d620a83f6825b04e409649f3903627c65c280b1170d27be44a80e30c2d27b62ea8d569013282c205880893d7024c19d46ad8d561ab415149e9871e190a0ffc3d903fe231a4f3ca090ac62b342ff49e59412225427045898f8616224f1c5531095278620983f693bf02042ff49dd923a2b1c48f49db8286050428e44838eea120a350c35910d21a824ecc0350052060a4ebc6af0ba50b966af82e51ac127561bd8ca3196d274e38885f690e301ac6f346d38d2218322bec137076d0dee369857c86071b4c31f8c930606329c32a8cbb0cda0dec26685d50ce2355c0348d690dae35e443886be86ff1b4c1bf49d18da60dea329c6d30ca5273e36983028d431a8415249cb84a608ca378c07b00ee062a18ecdf1070e37d418e86f11bce1afc6f285171c05270620b845c937f193431a49bd941a0e6c1fc45078f86141a4ddc40b07f126e645a80da80bf0d1402f833a936f35644584473941e1fdc23949b1941e272440185d8915706cc17c809100d91c9e6c18d990d7601a436b857b095622ac26485a30792380c6fa858d07a2369c39389ad8b5a363a40fcca70a5216bc40f4395872a2832409c81315aa26724d3c81d154220624d2c76912c20a8c3128702933f2834209877e85fb11c417e4813902a204c2eb499d902a204c28e4997922e2b5448c49918d461da447b8aa70f41261e45a8986931f1dd431587048d7b260c47d44e5941a1f4c52c84e4895312a435e83c6931719f433d805308520afa4c3c89305461f0c44449818e8a1d4c50d497f8e5222543cc497b8d061a1c22b4979800a0b6a3a0c9c90d5e1d0206cc07901b102fe05f80c3054d257e03c895e92e314043f5410b9392042a4b6c1ef03d22862162ca07059228d4162496b8e861d8c39e4969940603fc06b496386de1caa369ccc5042e330a188c6d30622246c61f43118622315a48dcc491896297c61b48e39ae635c43fd8a088bc3282c309879f073f175c56a851c835717842f382da829706ac1cf814a91c329840e648b98852108448f487b8aa616d2439c7690ca21cd23e9c39b0fa5160e0b584d0893b282c3018ac30bd9019e24e8a0e80c3160c2c382a280b70184033805b015521c66c38e031067365c6fa8da707a21632402cc25088e314c62a8829186e15fa2feca09113617f23ffc9b10011181e3c980e30c0d1c5e03585039b4636942d68d8f0e2d014e281805314091fae3ba830a8fc332641028c9a8f7f0de426046f38ed61cd2321ca0f08ea118231fc6430c7e326464d8c9114ce3212362c9cd0e71191e50584c71436263c30146378c6e191a1e1c3c30c8d16061e186c48afb16042be43498692315a369c31118b1191e47086d2870f23846f54305870e1f841828d4c8bb70e1c6a445d5870e351a1d7cdb5075d0d8e50485130d2a1a44293412b82560d8a0cbc015032d12a655f84a88b3f00843f5451b824e146a2c2c7ed0a5a1612125c7f704950f2e1e58a0c8b13191c2c44571842622e2268c0af10f5132e2ed8a0e89871ab4296872c82e30a040b8442b8856282a226c7ff14110c8e1918a0c888f165437940e98d4e03a221ec9890b9d0e761ce839f0541092e4e4824a8837283421a840788120fd21e8cdb3075d0d8e1b18a0a86cf106c17e4197832e21ca1b1c74b0c22180a1a6c9290f4a246a0c0c25f05b5059602580f8821b058c0ad867c81ef0e5c1cc82a081d314b420340b18162280a034c6370d89018e4ac8063089a24e421e8daf089e38d421b8447139a01a4612813514a20504503810d1106221c143816507a230dc2658a0d094a128c0b58c7118be0d9c6358c7d184a00cc20981871416281c143816b08260fe421085171be203a47058c5f195e353c6f1806700b601845c38939141235f407b8d3d0f8206044b18079140506060b5841307f216c4705835b18e218f432185d5195e0c0c1708379104e35cc64289611922130c6538d8f067a32ec15e837b10e20e1c2cf866d099a19c431b86c50302)))) (q (q (ReplayFast.packedGroup 6 0xaec1668297056a35f403f8141145e0a9426687471bc619c403486d70af60e041b084c90792380c6fa858d07a2369c6cb8a4b1ad2355c2ea8a5b194e32446428a6f0926018c47c4af398e231e437a8ac095e318ac3b489cd1366265c13187a50f4e280c4bf82130b2e00ec03f818707b21cbc1778a210cf61e04175858f110e018c45a8233140a2bbe26882a08397084c0e580c695db28342108a06954b36646d34a9b9892068c62549e585da0f1a1bfcc710af21c3c51e837e8edf22544f28a9b0c010226044876e85cf07fc552896c85c70884115c19b045507fe4b682e705c507f60ff81fd118d28be64c8c9b041628ba523cc250e1e0dfc4068a45948a3122329cdfd125a37fa308cc491442312a303c6110bed04a63e081290c0d0c163298304939f273c18246558ca61952255c9cf0ca90e06255838086d712ac1b5466f948e19ba575ca471b11292e5238d8686930d2452543118622292a4e8ccbd13a1292662a8a488167282417780b3100d28065008a068f971f2c50748139026282a3e9c7d314191d062c5874082570534095459f803e167a28dc11d0a351d7610b875c8f8b0a1c3e24aad8ff22ab2018c0af006120264048a0a915702b445546498d62234431486488657014c195433182860cc219bc263066d0c766c18d991b4e1c7c18e4ae98d6615443b484a0865f2814080832e89fb06cc03981ce89bb13f426e4ae780e618ca3accbc9178e1d643f24ae584262042497c92f1bfd148e2a985228c3b24ac30e89dc88b711d422d425184a208ca476c9a110950dfe476837e935f2584250429993661da44984297852e0a62004c9af00112b8e3b486a30e6912b6651870c85c70b8c28c437b888a1d2c25682da807f00fc1bd481188ea20420b8cdf11416378c28b817095c313bc37a4adf913614921a9c35307112b762808672908b28dc2924843908a210c4cb454f8a9e112a51bc8351072265a256c7a50f3a12b2516c9b30aa61dd4498c62b1159062e4988a370a4d06260c58a2d031120164028a4895b716bc6514ad586be02aa47cc8f906892b4e1ec82b085fb098417e410f9792043c5e343bf940e363c1df850e957b13bc55e8c4a95572f245e38aab0fc92b3e1bb8a50959b05541524acb904a1cc2379c0610de5130e2a684c282c7058c0ad8674957b309455e4759800a06aa078c0f1140907ee3ac856483ef326464d81fb03ee0f622ccc76b0b312b261c38df4958f34f45038d4f0b621c4a562c48708b92b0e6a98a4c958323542768ca2957f367c6d0835706ba2862513c03b144d2af6277817f0c5e312252dccbb13a11d1e551874714b527f60a089fc95770ae42cb8a02956f206c2bf48f980be015447c4ab598a62922559c82107b5065e13e819694a30be45284ab181160d7c19e4a458b4a312a4f5c2f913d5106620c8a44955b14b43534197882e065c1504a4d9aca2932555c2f10355150e2a1852095530c543a544eb89d60a9a171c2e312d926760d881b30541229e505879f112a1ecc4cc86e3133a2792395cc7b0c750ab6463872b05591a9e35388a6954b0d941564aa39b3e368452d835d06ae0552528c09106750c761e88da3063907460e88a5103a52a7e2778c7a863b01ac18e4a9d89de1bda54cc8d5194613bc1ad88a88d43367c6d088270d412a5e6a28d528d4321bc3504a938dee1c3a548cd93151f35945268d82951b13fc33a418182ba0602545c74b12392a265038255059a0b1a541c8e3150300141ed4a7d9892312c45482ef144118ee61283130622292c4f98805149231fc1048cbb13a217546ab863b0c7e273c32a866d099a363c181850f104e295c6a988a91a8615dc4ea466b9b1e324440f8cbb13a217546468ca30cd6355c65b8d6906f6291c6a1866f1aa6143a46acc7b11a928c61bd8c7b196e235664288d5191a28c22b0c345068209542b04a7b996e0dea53bc4ef18f6323253ac0530fd62812519c25b067500e601c82d30555209612d82328f97121c235845e85fb017c1ec4215842a0bf2156c2af14660ab21dbca0b08ea050420c80f7076d060641281808d7f282c20c871482e31b5c2c687cb0d7d012602480af02e1168e2d182a094e725a41ec4031806200aa078c09501e129be058858b01ea29bc5024a7180fe10b206fc05301bd29be21680bf00fd086610c836f05f9254e505847512a529ae2a784c2947f1db42cd8ab90e711c5651f8a0a837f1c2c0df47138e261c52534c79312b91dbe0788a0480131dbc004478f8f461e3a533c6250be10eee1dd8a0a844b0c7c16d84ff044929963cf856294bf30dc52f4a618286159214cc2990c29297e47a814494b7209c1528a579b3e0d646d04a55836217e235ec7f10d79205e40c856d04be205c37d414589de22940bf40dd9b3e368441380dd0a2504be0a2812e9423282c3ce8a1094a71bdc45484ee949f1e5c28f4a218d1e1a5c16d414b826a052a471cc99040a326a42fcc99194517e609a85f89017050447142278462089a132c26510160b6a244c48910bd24c66cf83571b4124be49789311435096612c891c922f057416d46ef806617cc15d82aa8ddb1bbc37689168b47105c2b444c98b46132250fc425118d27c6233846d1431238e23d8983076d206e4f8881a8e4f2884393431d94420c720bfca1f13e205fa181c8e314420c0a287c8e31442) (q (ReplayFast.packedGroup 6 0x144445a8a05020e2ecc6d782130076382c20983f50a6e32bc0b58a7b1a86354c5268d831b32369c1e883c30a5e32bc2d68daf173a309405885910b1e25a43ab88a906fe2b1c18e8e351306042a297c4eb139238d4290831d190a1af456343038a5e0fa403f83d90a1e13ac4e483028a5f108428b8df10826382c69e83f50a6e32bc0b585a303661d1c0a486431c6a32146f1856a8a1f02c42c58969140912a64c1810a8607363c71a8a070b62353c1c78de3150a37c469e8d7d195e0c0a1d6cdf11b5e143c6a98d43195e29ea1b5c15d102d0b9e3d38780837f0c5c4da862b132d06460c881bf072a0b9c4cc810a83ef0dac1d641bf984a2e744f98447141a0a1c5018d7d1b5e104c2cb8799037e38d40c88a850a2e0e3c6f18df107d2382c69e8063140e353c21385b103ee0ae415d82b5186e15fc5248575141a281c2138191150a0b9c25b8287037e104c501859705760ae41f4803b059a29bc214862b0952193c2974575892627ac2958875006232bc05a8a0517622f1c55e872a837f0b9c3518e35141a0644542851713320a1c7058063184a12dc3b4862b140625fc4f981bf088e15d4315842915d226cc1248a070f02109c2544575995e15d42bf8c37084e281a2bacc85184a0c4c188800b0b5e190469e84ab1b5e104c01d838f1bc62a146f883e9149231fc2b58c7b09de0c041d486108ad7281c6a785b10cd506461738191133204f2290ca07082e2b2a254c7690c5626cc185824902ae0f1c297434b8d461da439f41918322018c506828708260fd40b58537035e05220c8c063141a0a1c50e876905ce1a8c209877f07ea05ac29b842902de105c18b84b70c560c2c4da8249115a1c040ab82a30d9e064439f42e78e4e0e54173898302150c9e4548ab485cf018c5068a071c1631c438b85170e4e0b9c6c78427064e35f42768c25062630dc61f89f30afe29242d88d4f1c6a0e3c6f18df11a7a32bc6d78303984a0c4c1888c7118fa31e4649852914b617546ab800b0c7e195433684cd0a1e0c0c6a9882714ae350c45484a8864f281c2d88d4f1a7a30941898311001631f431f8427186e30fc4f9857f149231e464985290caa19b471a838f1bc637c46428c8d085e27442ea8d571ad219bc6578a7b1a86354c6d7850e85cf018c5068a0708521c5c39383e9083e109c21283950c5627744928927136609241a688d90ed229045038287082615ac327864d0f021f141e382eb0aa22ba43e487c70a4214ac50187050aea0d2c16d802f0062165c10983df05ce1c8c1938615140a0b54144828d02ed15ae31589dd124a26cc124834d11b21da45208a07050e0c2c0ae867b02ae0b6c3e282ef0a961f24382856b0482077c34e819f07b2093442247278e4e1d1e466898302151c9e0318a0d050e287420983f502d614dc3bf87170852105c18b8123136a23643b4830b0c5605740ab8997102e098c3ab82330fb51c5e5068421140d05be2478a3902dd175e3818aa10f7108de11b85d683572f240d58bc68def1a2c3468a1a8d7b1bdc387835b148d1a9e183857e8c3b355c28dcd69149512a653d84ef15e510be5608a99194613bc0028ab287bf11c41b7836687ab11ac4234121979204845e3434586be0d5c56642ad8d7a12a43e087a70a35091e26888ab0b45072638f8716838b084403f8aa3030d018e50683e507be1c540318983027b23340854063941a0f941ef80630e29044615e833a817f024407c4063941a018c2138a0680c7281c50689cd00c61a8c47e84b707d6280c4bf83e507da02fc088858b140a280c26882131156168c09a80c68223220c3e082a30ec902fe506841f139a018c35188fd15da12dc3b483eb140625fc6f88e35195e382c6d784a307ca0f7c1f681110f32165c01d82b905760ad41668d4f038a16c461283130622002c4f98447186e15fc5248c7f0c7e34f4255866d1afa13345018597059a00ec01c84b70c561da435189990a2e2734058858b078e29bc5028bb30f2e3214083851f09c232441c1881f11aa296c53d85d51a8626dc6a98a4b149a10bc10880bf055a03e404b84a1115a26d4393835d01160d146f182a5086e04f41ea83c0838b174c10f80c700fe0f644cc86df038a072456f824705461a9c1868a05012e10b456a452f936603a412482a2885f01fc2174063941a018c2138a0680c7280c1098a0d00c62254612831315da145c6f88e35195e382c6d784a307ca0f7c1f683eb0222273461b8769187e1d1c3158769085227344d989970f4e14bc214862b1366265c50387a70ed216442c783c712c21d5c3c0861d117205742f8844511d2288a297c8c10b7a258441588410e6a12843828781035e07c429781d308f6288a3a3cd8f10361d1c503481b91061f0428387350f02206c2bf8a49184a0c4c1888c7118fa31e46498529001618fc52d830505d6353c50382130b6200ec063866d0c2a1cbc03f81411546168c6f18031140a2ec45ce8abd15e629ec2ed8d57116219bc33880690dae15ec1c0836109920f247018df50b1a0f446d38d97149635f23a3c58b140a22ac10984d10b4604d40634297808a0192031cc2506260c440058c7118fa18fc5068caf1a7a12ac57685171be238d47058daf09460f9421483df07da0fac08889cd140e353c2d8841f084e00e43368af11b1e2aec50182130f32165c01d80c706ca) (ReplayFast.packedGroup 6 0x156c2e7839510150efe6a98a8e864f329c40f835b064d0cc630c8330875f0f6c00188e28703151c3814361940a2ec455e435f87020d821a2c08b01f10af6234810a8563010c505838f08161c52156c6b70d5e116212cc47b1312290a118c7690d460f9a0ffc77d07e907d60ab81590fd505de1ac83448187368c1d74067926e24942f54043941a010c2138a06809f1db456e4043940e018c50680c3140608c40218a79133222543cf876f0eca1ecc3d486e30dbe1b540278395074a0e9c1c783e9075204ac453875f0c760b6c49b893b124e281425b858b0eda14144418511138e22bc26383150da5013e0d7804f14b205a43bf83bf0b7e272424d8a04809f0fec3da84151025010e50384eb00c628340618a0304620ab453c8425092606bc109856b112a1e7c2148067008611ec238846b01e6288c4038531009e0e541d283a707d20f7421d863b02ee0de41af808d012614ac01783010a5e12720bbca050eda0e5444a85110f861f043158258809f06bc1df841307f5010e0318a0d0462124c03381af0186280c53c8425083e084c44a879f0852118425c8395074a0e9c1f483dd082e18ec0178a05060201fc30a81ff03a6020403c80f30c0226344c98177115e22dc35d8693008602dc5694043940a1db42c5804310ea0a9402982bd009e00141ac86211456025c2e385e3056105de502858b112a14442de89c702ee07640fa44d18bb6355a1afc33f014a0d7c152834507bf00d430a42b18bba0b6a0fac1f508950ab650680630186280c1188a0714f2109420f81af0ad622543cf8429055a281445a858b0eda0ac429284e1010211ec07a81d107ba07fa158ca37107618842da844482ef00ec30a830102ed0ab611881af0ad6280c0618a0d0852018c5038a79055a0ac41f483be856322ac268852b048e03d452a8a230c5a28da0ffc21300760f7c0ff82b106ca25b2156c89513920ab22b5ca0d0842281a25ec1b70c650f9e30f87090bad04c620b813086d714ac2d142598dde096401782eb0a5508c6506856b1c16280c061806306d60f741f483e708520e941d38a07097a0e3c1ca84eb1c6a1da46d7862b186e22543cf8c251afa08c44f9857f0c76281438b8c25062630dc61f8a49190a0c4463f8c91103e002c31f8d4f071e145c4cc8c7118f2323421789d1060a32bc53d85db1aae19a445886bc8e2f201c01d86ee84b3258412c46ef84260c040c3849d08562884546874a8d7b133452581708d77131c50d89370bdd19ae3b4864f0a020c2a12cc7690c561e04151864102ba0962320c7810fc505de3e787d50fae159449281770e9518ee26883ac897b162c50284d1075b22ac150436b941a281c53c84eb0ed2280c06188950f3e018c1b582130b7e04d427d436b940a0eb4403841314f218ac214877f07f60c2c0ae816b02d214043a585a3082e0bac18b8757136a22e215dc9c7116e1ffa118c7690c56225415d89b306d614444cb864f09ba21043d2882b0cf61bf42928231097916fe45585a302d6091a1b5c7690c56225415d89b30a220dac4cb8841135d0f5623883d48aeb2a84381456b941a108450345618eae1d54151452f8e9603f4001856084b31d2c31382588a5308140e645218e961d5c48f44eb930604f215dc7c305750efe0b5816902910c0e315815d0cf61bdc16d41719bc6363c6cb86bb00d205c418183d1107a1f8406e8da6875b281c07a81b30362168c0b5841307f50dae4678a68829705a40a543039bc637c46a783bf02e2354c1e88d451b4e1c3c4138a5714a50966302825905b50aee57487570f822ba428387690c5626cc3c0836a83230ad415c88f881eb11ec4c1846081872834061827b140d038610b834a817f281405680be81872834501819112fe14441bc84130b2e03846be879906de0c0c6d78e0b1a7a10a40318c250626281c6a78421084e10942d882b5057637c461b8517187e0eb45068a030606281c21084b70826165c16682bb032225fc28883790f3200ec2148063116a281429784eb139215ac29083a5074e0fa403e80f5018629c2290c41307ea14dc0b58520875b16fc1d283a7071e0fa46f185750c2e272471a83ad13e600c4377857f176202d46578a49173a2f1c55e8c7b0b5e18ea1d6c61713921db41c78de3074e30941898c37187e16c42888d7d1a7a0c44005852b082e2e744f9857f149231fc31f83ad06f2170c5288493136a24c21d6cbb1157a31ec64985290caa19b42668c2506260c4463f8c7b192614a471a8d8f039612e446a89d113da0eb22baca050aea2bba2dfc4b706f2104c1fa85370efe05ac20b85a30d46209417585750b1628fc3b689c90e621d443f5815d0b7e140440e875705461e3c16d4575940a02b45288091090e25da2b5c299136618ac42089968a5f16442c783c70eae0c763cb895c86072834181827b140d0c0e5038a03141a36bc209859701c21e641b28c2513e6111c1898311001631c463e863f0426018c10c803b0322382c69e8427084a30dc51785170afe292463c8c930a5219541818a0d084e30dc50184130b2e0b342d8842112fe064428882130076018c45a8a051766041c1c1831d074a0e9c1f4807d00fe29ca18ec5ad1afa353c69e8c2506260c440058c7118fa18fc5ce89f3088e15fc5248c79192614a432a866d099a2bcc4e885d51aae35a4525867712fe))) (q (ReplayFast.packedGroup 6 0x2b8c01d8413042e194449987b100fe0d720c8c7f70d5e28142c587410eda18d4305827b0ba61e1c10f819106f226243fb879b082600ec49987b100fe17d44c487f7012e0c3415e45f5867e0cec1aec2b5049a13840bbc35d02ed064644085bd110e0a1c3948413007624cc15487b100fe064216ec5d105b916a6213827b117901b6503806d1412280c13d897e80db01b43fb8a0880db01b44c2813c8afb19441fc406d939a01b42d48a0b081622244e68a87140e01b42d48a0b140610e4205857d041a113c22885f5041a281c2c188748beb160c03e82a100e617d2444ca050d5e2a1c4e689430eda1e1c1fc8063141101b6444820d00da1df435789cd1412104c44587690e41222e54382b107f101b62c58a05140602c42278451012201b2444c27b140d15f62be8a0a90eb022c0488874868b281407f834490eb011c1504845930a200c47d440d881a0fe2106c20d14110f363c08634841b0f3411e84eb1415075610681d4879b10e427583cc9083084c28c805b027614321e6ca0b02820f32415c93d0bc10ace1598a0e8faf1fdc3eb8a0e903f124c4454569874a15a240ecc791926207a40dc0530635205e4f98595187e2ad463d857715b600fa406c0810899062e0c58d9e880b10141fb480b925e37f23ffc0730fb51fae5028bb3020e23d2096c39102590b0650382c114f20b1a3b2ca090ff21d92386ca0f135226c22f2c2131145106e20d8a0c86ff2e745018a051766041c1bf45e1912e179201fc9f30b2a30fc55a857f09de2bcc6388579007e28f4386455b8d6e1e12248c7e10eb1080e13d82028797178450542b389221172101c3cb04060acc1ca855a8c130ddc18d42b38c12109c15947e38c82016a3edc14112a90b5e51782d704011f5e3fd87f70e8d1e7644a85050c2d0f2e304838f02ce0f2a2f9c0af0be50e1603c83848c3b282c3ce89fe8c13282c30482030c3917b616685ec89d71fdc27547c9899a19c2304c4270c122a1c45e440388060b442cb4609884e1c9a10cc4a304311476505860911a214723e3c94d130107f616682d303f90b7e3b587c685bb160c15042019932326c10588e304020b7416f42078fda081a3e3c6b30f091e66505860f12561592101c27b040508ee505823b131a1e62101c9cd084e1c9a0fec20303f917b612a82c8891b1fb445a840e86fb1fb44c6885114450d3e246837d069d0c76467831c89e30b5427845e193321782291c9610a4512ee505874b0bda284425d4473941e1abc4e484728bc3282c49f85e0892b125451247c5941e1abc29cc9890b990da61b481c30e55016e28c805b054904b6150853902591ee60358a911b451ede03981d68f33282c1078927047507ce0f988c681d3163c07442b382ce26ea103c8b50b1616f2101c20704060a92044ca05056602241ec47618ec21cf21c4c10507111dee70583c88ebf16442c785608eab154c22287a51366212a379c6b70e7d0cd64b086f280b701e402d423b94161dec49e8a0b0ef6264c28e4229845208ec37e4333866a0ccc15f4747835e124c22e46679302199a395c925124e2aa2393c16713c11c8e0d881b30ba1103e44a850511110d4620983508433103c10c47178ed60c6237cc49313811bbe505813f0a1a02641de464183d61902369c0a3014e0b1235eca0506ee03c234ec2d30931190609f850c8c670e3c1fe45cd8b9e2b642e6461d941e23342ad4619994627422f1c71912f208122ebc46b158915664908aaf123905c60b88a0c8aaf175430e44f791be0a921dfcd931a8a0efa0b8c171084e281a214ca0f139210f21f5c42914190f965018b9d13ed0f766b4866e864f1c3c2d7837e848f283c1c6848f08b909061bf86f90b5e1c3a0b8c3dd04822544506817107da0f941f586b50d62283c4e685bf0fea0f1c07189410cd6281c5018a05048e04d427d41718bae25446128313186e30fc12086a3190a0c446388c7d19220c9c005863f07ba1ad43fd86b10fda038c3358d4f17660c1c2bf842f13a20c146578a7b0bb6355c33488b10cde22c45068a070c32282c28b8e351c1632146be8a4b1b5e05c219cc79f0fbd0a3e1c787b4848328341ee87f7141e1fe43fa87690c56104c12089cd07da2a1c1c586bf14061d5c320803b06010906503827b1c16175c4a883dd0ff21fd43c087f7141e1fb43fd8c25062630dc61f8619195e36bc12083e9074a0e9c4f9857f051e353c50385b1190a30941898311149231fc6488327001618fc52d83050cda282c28b8e35096e31c42178a7b0bb6355c458866f02e235f4525428f81c619ac502863b1405090650386191416109413d841312a21da418580530c5619ec0ae8a0f0ad20fec18b81bf0efa26d42438263036615b42f186fb103211841208757038e11c42c8866b0e7e28142ab86cf06ee156416384f70672287c0fe81a30e460a3c34e461f8426031a30cca0f071e1ed4321856903661df220dc38f0835178e315815d04bf1bec38081c704bd175e5038421141916fe32780e28b4720341ad8a4481c31da410b80e1154e1cf20c5cda106ba062a193c81f064e208455a456b90d2279a217cc71190a29243dd842e864f329c54083268a5f281c6a785b11585132e222869509e90f9e10988a087bb28341588a0f0d6a132c505840b13920f7212fc91f04be1edc16d43dd941e1ad42658a0b1356) (q (ReplayFast.packedGroup 6 0x9fc6128033000a16a45034033986e15fc1b08b9c805700ac5d98307100a309413f8033105213bc1f2403380562ecc183880504fe280c08383828057281c50686b7006627cc402827f035e120c6578a7b190a06cc3b6802b1406041c0028c2506ee174416e858b00020bdc12d81bb139a10fc07280a5079a01d402f854d11521bfc27786cf0afe31c461b8c79031a22fa0ddc483141a0b7412d82f70ba20ddc3158c25088e23141f98427083e109461b857f09de10bc6248c4b10422a6c3a885a50376017c18585c1114d06f63678317136a15b20c6c21311c600d40c641bb811617442c182dd082e06e412d89b50686097c1aa8411142d06e61508417146502a61bb809504b6174a03ac253139602a430d4033940600cc03a8107141a05ac0b3865101ca06e45d98769000a1adc318816e83730c1c402827f070505164f9857e81cb059c61b8c250d6e273443989f30b162e74402857f1766051413f40a58d6e273439d4033800a281c0198a0d05060a144ce4033941a1084012402b801e005c4ce4027936a0c5a012ca0d08260fe2002c005125e28340b58a03005e104c0dd4005925e00945d88307100a280c01781c1184a111c63881af18f232bc5068c8514f605ac6468033085e328c002883d03560db45ce4025838224bc22184530d6e00ac013802501d603946578a7b13e60294497802b004a283420980270375029601981af09060292019c80518e206bc63c8c85037a32340dc885e805724bc008800d0066281c015877d141906660cc867e838328346128bb3060e201413f8a03125e05ac4988c370afe13bc4408821123e070430f493194062814024892f933a0e94506492184c62b3c5034559904218443a587a30ab1247e63881af18f232bc6428c8d14f62a0c65141bd990a3094223880518e210bc63c857f191a30dc0c68ca2837706f40e08184831b32641ad81bb0319247661f8ab4923332bc52d427f835e32bc518423384fe08ca450ca0909c2226c450439f873e282a48bc76d09cd23ee50487ed09c123e66488ca691d3297c5494319940a1dd418c45dd9892312c3498699143512be44b888f095d0da6506842704f61c9a146c28d0bba1caa187c369140909a61ba8a18849f1e94134824f061d1ef61f5842712321e943c0891683cf28142a9876b03cd16d616d87bd0a961c120f3c5cb116a079c2da48578ed6215a2d0c2a30a0a1682473c88515a2220a46fc141144d236611c8250880f101c50648d588ea25ca462c3eb07e522f613d899e87ff0e6c1ff48b984f6281a31ac99f0c6911e62048478916327342c587849127224c2828884904b04e400b899d08ea237a07bc0f70542105c401c23d1049027e3b4809e84af00840118a0704f60f6412b842105891c064ce83a5062d071e38081c70df51c0e38188030df918ce50684090c65192e08985050c951fa627f868508610bd63f4869505e9212e2a58853109522b60d7850c8b9728142a988b50ed6162c2e548a7936a18ac45643ff88260ffa451c41507f516862d08438894312842a589b30c56269c0ae82db0e961e9449143ff84f60ffa09bc2a1072204da2d5c413007616aa450c5ff0102033a3bbc8c50549192e325877691171da427345fd940601f44b4445b88b6283a153c5fd0f360a9a444c14f029a041c0d58a048f230e541c78a0b13061fdc08546bb854614043c8441d80fa280a1a4c34918920c441898c2514ba312a192c41d128900f6501803d06490ade35d8a0a81130adc0444773914e28220c7c8e7031d1be637c8a0e89531fdc254416f82de283a21cc8cf087117b62f68a068c131824503440384f6100a3a3c747141d175e2eb8a0e8e2f1c5c50245bf8c9a16fa393c72714190d4613d835085771dcc15d406780ce282a004c94f00111fce5118a08899f133c50745a98b5228322bac5750e0115a617b856886fb0df450445e38e3a178a0d6c1ad15cd160e142858282531fcc535411d823a04a2440c01d003222a243ac023003e22a240bc03b0e5d1dbe3b78a0887e728341f98a5907f90bd64a682f490131e6c46148038d6e26d44b384588f5f253427a4795940e0bf413082c88ddf26344c98a1a8b6b16d416d45cd8b9a283a2c3c2351395151650285010b0e1512284c5090f5d1b4e39c8ab90e6917d61bc85bc8be727341fe45d3802e004420b84930675114655a85bb1009110608e81130236261a21cc79512b90a0650386d3059a165a106ca03006e0404068418f902e29ea036c35b1151011e357895a805b28240368441141610e422885f300da11044048a871416102c38a80bb041a10e42288a030dde01e415280730efa083400c80470bea2a1c2208a0b08161c543cd89cd0502280c01681410816084c1f3818f00aa00a432285d28beb0a840398a028be71f6c50145d38fee17cc1268a051186259431a4585854a0f6412b82c4888313ac50443df8826006400d8a1486bb15f431a433f80aa0b0215ec8ab05b906461ef82a480db281c504806d1006280c357820d139a26244d4884512fa282c46e88db078e174c4a182170322281415e82eb0efa28a416e42bd8d5e200c4c489a912fa236c46e83c70f022b8a0c8c585079901b64e68a87094a128c220844f00da280c504819113121fdc3cd896f12ea0cfc1ae85910b1e0af21aec9890fee1abc13d85d31286) (ReplayFast.packedGroup 6 0x282c46786028aff102c38a40c181822822242c48508d615fa3b5c76b10f5010620580408fdf16c45034253888e094c612463d986e18f237ac6f51a9e354a3dec4090f1d12b6256882c86a30b341a8479986ca0552155c8c705551e3e166824305551dde282878f054508963b6864504491d4652d89ec8e7f1e6c3b7472d941e06bc2814447888e2ad4524891b02891c7e02489d68df71c3c4548a9c8d372b844ea864b0c5f13b4144453d90522ad2265c8af1122223222dc0510ce50fc62478261159d0eb642886f70995013e3b4845b139a283446788d1078e244448783ad07e2059c3c389610ca2013c3398a0500a618221d6c3ad072a2834503827b0049131613083770779116e1d6839508b60fca255c6450d8a197433d445b941a09ec50342c3858621221deca070ba214f415042fb85f6217442d82da83f3193c51f41df83be07e44f343b98e3217da1d6ca0d0842281a144cc85153907fe0ff8a0c84eb1da437d41ff882607fa139c92b0d36274a0c6c3bd14da0ee2067c0490d6a1cd2019c9c504ee09d41398289098a00ca02cc99d0a05011e38f8c37132230941898c3f008e29240a24047932230941898047139a12ac5078a07141a09ec38f8c37082600ec0058aa7080234f465784a90c521a8c31f89cf14b6082402c80cf072a0e941c783a7075a19440e58615031a0b745028bb10d4e2a7c625862f0b2a2e721d6c34b0db61b843678b9d093a05144948a9f0c2222242ca8bb317620e641d640cf941e06bc506841307ea14dc0b5814880b332bc1098991184a0c4c25484ab141e06bc0238a0d140e100469e89cd14160a74147838f0efa116c35f807300b2033a1d6c58307591c7e5038047139a0da213fc27f156a292448d86a68c7b11f461f8a4904a63094353460d8b2a2a7c2dd8c24838318f40e044a98c16183431f83bb09511c0621087bc82db11f40b646f59ad6292a337cd6b15d5176e6b5866e8057176c01546bb8bb635622eac5d5005519fe2ea8d588cd332944e8464b994a29ea1a4c34918f918a61a48c7e80170d240054311862231f2306c31118fd182e188800a82ff05fc37a459582fe31ea223c9f3088d0c1e4f9859484ff0c1c223426784ce09fa1c8c777140d092e1258a0c84fb0e4450640f784fa03da2f4c701141d018603086ba8b4b169450443838706283224bc169092d0a3e1478a0c8af31e9c490427984f2200a064c9950191140e4f48a0e8987046c32541b78926229a0c6ca0f092606dc17c818c88cb0634507429d80220a72228c54d0d661cb2193c00f10490c763f7831c808f011c2558a0f01ca281a023c9f30b2a0c442008d3d186e30fc2288327195e273c3518a5b08ca011c3058a090a06193426189ee8a071a8c2cc44c3955a141221cc7c1100210e2255c6af0956272447b44ab895620144f944ab984a0c4c1888caf080234f419389cf14b611942558769141227243fb84c30d5e182c50489890b1626fc44a873b0dbe1ff2255cc25140a2ecc083817f1739070631f81c08953296c4e741c18382273a23ec3070b29119663f8c7b0411100665784ab0802002c193863f18fa31c44c8880513e51006188859513e50eee64285af11f10eb605483ac8733154c4d9898e86a3090c2cb4327801631fc31f419d9546066c0ce8abe863719342cd42918af20c9a142cbc90bd22f1a125c4130509060632887b4825b1d8c148410b8732254a07cc6290df503c600a800d133a1ffa04cc44908ae1442024c0490b162812024c0491419013604c850c8093282401686b51356013450180f1005a22ac024852b06a2281a078c4eb0b1e164450584690ed218ac1c78409038e1da4503837704f622f407883eb07f903c631581810616014c18d40c18e3e140a026c04d11b623741e3404d8fee013423d810a809b01341c784eb141501360d78095092600b44d580b108ca0bdc17c858b0952092c5058a030c8204b43158a0706ee0cbc06083eb009a04e445680750a3103065038377065e1da4505864113f60a940608053009619cc32883908183281c12a83771416025407880f90582088411181db020a029c06280c108020eea026ca0706ee0a842e8804b068a013407c440188fa1002096c60d025904de3be81368c3711d45048797141518360248a048ba700b44e687c487270e4c1fe877f07d60572146c28d098d16964cc8a64853f1cf4553873e819f280c01d829f019d0e36351876b0ea10ace5078475071a06bc159457f831a00b41cd84648a9f0dbc10e8366876f14b415f4247941e11d4123429d9416005411e83b6852727cc4024291853a0a4c14882890d06260430644ef9366278a24bc3a70bf111ce109853087230e443da445f8a9e2812214ca0f08e62b64214445d941624fc3cc415981621cd20abc15902ae10c2229cd9f10ca368221fca0d04f61392217cd4f140e16c4336440583520d521fcc4750e8d0e0e20f840482eb05d40c142bf94120afc158436d827622b21b0c497094d0afe3cd851e81b303fc06c425f940e096c12f42858efa0fda13fc3430c36025c4da86fa84bf0a0c15f4253986e16ec48e41c1903a296a0ddc9cd110d063622f8a8708b903965068369150e16a2052c9f5141901d613d85ec80bf02a41d14047976628145018107070500ce4668046805719a46a78d56800b00ac5d88307100a))))) (q (q (q (ReplayFast.packedGroup 6 0x229621a85b2913b1a2433d483784ae12021a2c345140918fe6be86bb105a35f447b863e8fcf1a9c32547598c1a082443a87e70eb120064448a448e132ecc31e8c370fd61c244528a768c0f181c3f38a76891b04a424647678842098416241178eea20da055c11701550d161a288a71191151e3ba854689671d9c25947b9954a2004468447988f22832303cbb104fe22745024539941e1fdc29c425d84ba0b72293c62112561a043034407871e101a1cec27b08420e721dfcd7d077e28220f0cd9f1b42157c229852710de21a44a68302826f078409b46fb8df61fbc3dc48238cee1a944598822928b364c46883d1078602841c38ac909bd1dee6c789ed0a36133403486d70ce20d7c456867714260f440be863f104e295c6c988a90ef62a3a1e5c87b0a36192c4f68c71079634f234eca07008a1a722a1c9610a860a8a496c2c30a4920ce45688330ced23fe5098676919f04bc15243bf82fa18fc37d83be9167145c6f2400b8692002a435c6290015217618386288a7b14f43144829828a192a3bdc82d0c971c9c144c8030512192a278c3eb09e100264598008895b05f431f8d9f1b42209c6c9886f148a12b454745db990a1eea18cc31914090e5e1cb82f704f116562ca89ad0bb51d5613183428c33177443586108333066433943cf879e37c441145678ace2a5418f45b794261b9c338835f115a19dc4968dfe8b4709ec01244df8cee16dc47f416d92c2137a0a8c6190b4618ba099cc7102d9049609981510ea9046e507811b02490c1e183882904a514f631e847d0a791a96702877a8b6f380c2db46779c061dea338ce0b119d15ee705857a87bb0f7435245db8bb61a92266c4cd0d49188e1ee86708b2b176c33b42098b2a0822306ca9f041116d65268d8482db05b442e43d38d4616d2153c44d054d0abe15783d2802726cc311400d802600320b6c16d0c19250621089bc927b0fc449bc77d00490ffe3be83fe8fe331c44ac835b11d110ce0b984328bff28244cc8a4e89bf137c15142e99892312c54d82e88633140418c42a7854e17fa161c6830d0e0b0a0b6c16d04a50e761ce80248e031d8c50d45d99366071c1f5842702ba269c3a5870089bf189426f45cf941e173c2ec44cf941e26a446689830fe2133a2e7cad70b9d043e5d98a051102043a42bc7ef0a350d861b08a0e8e13165464646238d461c243118856921f243c506493183020d2a497c5c1036d16d64d9862b0ed216d2494c9610b3524862108df0846f08b411b42bb929e0aea48dc42507ed24464408a8290e325640bf46b984c2123c1e245858b0a281a0eac1e903a9129e506802d051d0f264e68de51c160f246d78870855f102413d8243059a0aba092c1250d72129a225c5490895243e3be84d691b71a5c54648a78ee2116a334c66914111bee638882714ae19a437d469b98e2094c63c8c37184a051434d46698e321f8406e454381c6150a317c6190c5e19a2297c36318950a462978d82821f043c148485d8d36217445388a502fd163628b858c90bb200c34d441b82d6106a34dcc85191a27542d1869a84a70c1c12946a993121aa44d5885c907f28145d9810702fd1d5645a87ed0ea91ed6350817c879337941e48a0a89af27343da43c991b620fc1e488ad09ae0d7a414c829123923fe456835e91ef364c3f78a8e82db20a40b644d789ae2376373858d079e37c2372cde711b50e1e1c386e48b1b163437248db8b1a37da468cd991b511a966cb86a48c7f365c6d4460b8c1618fa005c00b0c7d15ee719857a899338cc26448cf9c6a15ea2dbce350b6d22b671a84c88b9302042e4485b9392283a098c39510b500360068130875b21341d647618d461d8224ac425092915fe2bf8a0a8e1b0e3c38645778b2a15da085c10b141509ce3078272831b0634505417f8b2a05fa24bc1b1092d130e2c884c28f1719443c5487b90f6281a2cac4470b2905b60b68ab48deb1e9c27745df899a19da17dc9a105f50bce2ef82f28b371e042cd443d887a1bd4503443d939a2834456802d13561abc21e8a08917f2e743f540c993860322456ca0701ca283a448c1cb0e8d07ee505899914221d2c0fd42738c4609ca0f9c1f307b12216457889111091bde1bc80da86c7157c22986f706c522766468595115a2a7a297cd450a5d1d863a1876088931fdc22488868e33326c38c8c9885cb008c01082e48e17006400d82e48893262442e899b0891032644e80c887031c2c1c046f5941a09ec37a476b8ed62812456c8750eb1046608c85ca8beb0ddc47f85f48a8f151c381477781c61dda453cae1100514f661f853c8f1b26cc3c646f58dea2832422c6af1392211224ac4a5092919be526866e90f7134441246bb9a861aea393ca9f15c11bd621387268d771aec37a44ad953a12b22abc5b10aad2166506838f10b1217e21a81fe87f30fe450745e585421df42f2405980b2283a42ec7f712f9216e1c7839b1516282a428c3ed093120f628386b113dd1f8e23a87e2904b16c428d40c18b762a7c0604805929a19ea060c5bb195e2644060480389da2752060cc710d3501ae060806a8e1b0e5438648018b5a1ffe6c78d9284fb162c51f400f941a004c007816904f9173602485cc880b31246258a9b080a22a2262ca07084213123fec3bb18e2207233fcd430cfd116e029845a86870cf453f83428e2b) (q (ReplayFast.packedGroup 6 0x107c212845b017e040c082884713e2258c1b340d18e9a18ac3b486a30fda00242ba80930d9a1b2c0ae87af054d033e6be8d3d008e32bc019843d186e2e7442e83bb14b617544c88c25028a094c35188fd0ed22834503827b141204446d78583020e104c01d85b10b5e321428b811f1b1e033c32880d107e20e72068cdf101a2128c2528a87004a0fac20f8d4f13da146c26681a7128a2a3c41689d50e1229dc1c6858b155a166c3ab855881a31944506877f074a0e9c31d40cf887a00cc503803b1412047c6c786a311fa12dc07185171afa34f40238caf186e2e7442e83bb14b617543b48a0d04f604446d781070b5e32140ac8599053e038436987610e121d341e389d5000203446a7867f105a1aec4078595019e05844a28df108420e6c49e41a7838a2afa0b0c1e10d42253c0ae411f896e1a8c47e862b141a09ec3b4829915d226cc2ba82a30eae0c743d3811f0ca20584543802507d610843764161941a09ec209843f0f16092208fc6a311fa12dc57482a30f2e1da431585750e0e1d5c00480e31332056414f80e1094222843a687ae82231a8c4e48049005a1aa43c383e081df2a941e883c309be22cc4a240cf8fde2a3a049c78d0fda15d422286cb052d00264e3800880c32724067405d8f6201fc0d340338066283201ec16b006100ce5048a0700ba00cc01e8a0f071e0fe201ec27b0d5e27244c487f70ba6173429c8633080e1e1c24983970efa1dc43b68093007a0de415c824d110d00f608886bc8067281c50480ef140a00cc5078493007a2734543827d055a1944448403d9412281c02e80ef140a2ec40198a0f087a30dc29e863d1416145c6f18d8f04f616c46be80471a7a32bc2728df10396270c4e38daf007a191461286a7173a1d6452d85d51a9e27b40c7851b07ba2f245e38069023e179c3da858c807b072c4e18a07141203bc50280330b1610f43b68a0b096e08243fa87f901c621e443f850100c2070c218865f02c2048c01e839509f207ec4a4826b064908266d781cb138e270c5038a0900ba03bc5028033141e124c13d8413007610f42c5876d1416145c6f18d8f0b6235f40238d3d195e0824507858b0eda282c4cc8749122e1fa415686130d6e0e541d484650d8e1b04153852705860b6c21888630ef2140411d861b14750826612820914b617541a58d4f0e8627b40f0851b07ba05f4034858c841310f461b8bb10d4e14f431e8a05173a1d620fbc17d0b19072e5038a0900ba03bc5028033141e124c13e86510c8a07dc00281cb08c907de69e8047195e10f461b8bb10a7a18f4502827d0c8a30943538a0b00662e743ac8a5b0baa36bc28b8de31b1e35f435d84cd00d216346a7863e8067162c3b68a0b133209ec35789c90fee16dc2e980330e82233429c83a10e6a085c3a68651018e104c1fb814305621e6c30189250892131a09eca0b0a2e378c6c78d7d0d76133403486d70ce204a4456867714260f446a7863e81df03bc02e8a0f0926281c2c1805f08ca02a44c881ad0efa072a094c1f7139a0d7a077ca0b141226643fb813c80bb03bc204805d140a082401d8129139a09f432883e682532824503827b0fda03bc02e8a05025214bc104c58b0e921a8c48b405d81de102401d821100ba08244e6827d0ca20f9a104ca071412017409480ef042209ec3f6852e825304a42c587ed0d5e27244c481f907ad017650487ed00ba27343e280ef042208241088a0901de1fb402e89cd0f8a281c204827b094612941c785d30b0600ec24983970746119423383b30806010c1558847004a24dc1108169015a0c22047c3771892312c43a8a9b080a06a4216893480bb08440778a090fda281c13d852f01de281c007858314121fb413d86af139226242db85cd0a721c3410b8633080e107c21282b50efa1e1c20e83a3011e12f43b8805d0912041408180bd108e27c41b3421194121d2441c8a0f01de0e3c1fc40ef9412004c5048a0b099e03bc5438a0704f6084449983eb084218ac4d980e905ce265a108ca091416133c50380ef139a2a1c5718a0b099e10f425b89990fda09ec2c78591078e1d5c0008797063a04ac43b851f11f6020422284bd126e0fac3b4815c81df28240098a071412282c267858301de06b429540ef940e282450584cf1322160c13d8413007621144cc87ed14860fcc21280430f36124c04a83770e62096c1a3885501de0a9c2708081113609342ce82cf043a08445004013940a162c09286a30026079c1cc46bf9a9e19b2104c03b071e084c10486be8a5f283c1c783f3080e0ac40b5823d0e6108260d68782831f14f46c78d7d0412296c2ea89ed10ae133403486d70ce207dc456867714260f4431f817d0a5e063a26fc17d07a2137a156c7490c8a1db42c589170d8a0ab231fcd8f0c7d20e64e485b68e3f22e431a45b78d5e1c7c29c458d941e09ec2728df10dae19c40fb88ad0cee284c6d783d089bf16dc5098dfd0b1a137a400ca970b622a3a3e6c3eb08b51d3e61b8611035615da203c407141911264578448873b0e7450644d99072363a15ac40904f608f426c82b50b2d136617b823d046508363e6820c85df12dc3b68a09133218ac556866b11b6038c151879702560b6c17787a90e9e201a14bc6cd054d05fe4ea887102fe2752068ca0909b2034439485fe82ff192c400817e8203040401b82d3052d) (ReplayFast.packedGroup 6 0x282444a8a0b1332024c02e89cd001a24e417c82f7140e1ecc3f9877d05ba1b0c1d3807c80bb024c35b80131412282c25b89990eca011c04a84930ed21b4c2c883c701c6158450380010fe6098c2bc837700ba160c19e8ab10a561df416e8359119d024e0098a091416266444a80470ed20a7c04989cd140e02a42c1800d12720be43d987f30a561df436c807c81271da414f80131412282c25b89990f3e1d9444a8047012a124c369838b078e038c2b08a07000217fc3f982630af20ddc16e877d0db20cf455883a7036a04bc07e871480fb228c409400d802628240238a0b096e2a9c503858300be02a44e489cd0eca14144cc879f112a124c22c881f0f5a0e541d3852b04c6227c095807d001a047404082a30b4a137406a40638f720f4450986e70ce204a445686530ced0176369827d01620cba023c013141222543f680b314160e3c20580470c9a191402e82870f8214143bf857d078e0c3403181bb105e1cfa02ec0470ca202cc505838f14121fb40098895140e135c253888300ba1442023c43d00261da40598a0b140e0024205838f14121fb444a8047139a2a9c4e1800f01260a1c3e187c10be61ab451d829f05621d0c06186270a0a0bac29682dd057e027412c4093802602cc5058a07008e27344e48a090b061fb444a851106f2024a023c43d00261da40598a0b140e00241c78a090fda225436980470b1e164406887c10a0a1ab41768627053e25ac3a680cf0b0602cc505838f14121fb40638012818728243f688c507e619ec06182b081a3282400987690da622543f680b314160e3c50380470a2201762c180b314160e3c50487ed002620c43b7879b0f26279402e4093812a024a067c4f5075a2012063c76f0f360172061c79b075a1dba059c01314121fb43cf876f106220d43b284b70ebe02ca05fc6c70dbe0a7a059c7ed081d028650488950eca1e7c282876f110605dc3aa875e80bb15a41d184170df201741b5409389260e3c50487ed001e105c398856904b61e6c1a388550edd017625e847b1019011e50486af005a01244d4898912fa250c13d88c108d20edc1f94033894a10941a740138026283c50486af0851004e50680330076104c4c882f905ee1df41f38a0d00660be417b877d1afa28246d78a07087a18ac4c88c251272104c01d86a304f616c40238d3d186e32bc5058de31332004c4e6844f0946129454388fd126e094c42e814507d6108420f82b11be2069c3cd8517096e353c336805d1b1e1f2403486d70ce204a4456867714260f440be851b13da296c306887510421cbc180863b01661d2c5028715155a0f32009c0331412282c6f18a0d05f20bdc3be8d7d1b5e10f45038991184a104c01d827b0b62011c69e8c37195e02441fd824b07060b7422a843b084a145c1498a051762004c2a786290d4e363c6a781a70cda2e743e4875900d2296c4f6851b02fa163202ec0e913660a8c3ab84d480671a8c05f8a07141a09ec21e80331322104c6128769008e34f461b8caf00ba28145d88a2d071a162c15d8a090222024c4e689c3087e37c40638a07087a00cc4c88093139a10fc6f88a0d04f6270c02e8a0514122ab43b48111145a0aec1c68bb10c56104c61280471a7a30dc65785171332353c05086510f02267c3c4878b051e1e5c0958de3173a36bc0c78bc90356058c3d18130814335f469e8047195e00cc21e8c3700ba2ec429e83bb14b617545028a2d1b1e281c2d88a091a9e27b428d84cd0a2e264404989cd087e37c4506827b13861da40888c250d4e18f415d86a30b5e321414f8b9d0e86181c0f089d502fa20b45478d9301860f0c36b8671025222b433b8ac91b5e0282063ca0b1bca0e3c319893108c60e4c20f8425042e134c5ce8daf1a9e063c090836f08da0d9a05fc4291411024e02e8a050066282421e8769132228345038d3d008e32bc61b8bb10a7a0eec52d85d5145a363c61286a70c7a162c209803b0d4616bc6428787043e2e7403f80c70c0e050c4ea8d7d0d7613340498d7d140a162c3b486a30e76283420987870f6209ec08885b11a7a145c6a7882d151e02fc25184a5150e36bc0ce835d1242251205fc6a311fa2ab43ab858b0ed21cec50684130f0e1ec413e827b0c6a1e2c14783a905dd024e1f38a0a812328341d3853680bb00cc21e862b140e283413d8991082600ec3b486a31412044402e89cd154e0244503805d139a283413d80930ca2267c1d283a70c75024e28b8a07087a00cc4c8805d139a10fc6f889c713861da4506827b141204446d78413007616c435180471a7a30dc657829f01c22e743a18d7d10ba03441dd8d8f14b607842ea87c901260e3c6f180690dae353c33889ed0252146c41940939a7a011c6578033087a30dc42e83bb14b6175450389cd087e37c45068daf0c5609ec20987690b5e32142f988c502e20c2c0498107087a32bc00289d508b224bc3844093827a02fc49783aa8123282c1c7863312621dfc462839302e2085c18580930f3608f40ff8377012202fc1c685c1097e1c0c0db82db0d961b342b5834080bb264450684130076033c505805d0ca20f9a02eca0d019e282c1c78a07132200ec209827b0f1e1da450481110c561a8c0ac8599053e03841bb8279017e040c21e83eb07da0d1402e867a820722ac49b40bf941a0e3c13c837704f618cc23188c503fe))) (q (ReplayFast.packedGroup 6 0x89c3c0864f0c720caa088cd7d141205f433484ac820b0dec16a8a0681e32ba407841038fde2a3a02fcc37184a1a9c31e8c710d3613b402f40f1936611bc29140e98e221bba070ca050aa6151429140d583be151a068c74b10920b6c31083b8819f282c013813f0319032650786b513561fdc4e485ce818f20743a840c39a7a16c4200866c817f0b5c16c8200816709fc61b85bb0fcd0286439802480db0c4440e88f900da2472049cbb1140a31c432589d511ea1c6424840838c8a194430f407d882600ec0c1406790c2218c3084063842600ec209881700fe229430a405f984a05fa026c5db13a9011e23a80f080570aa41ec813b00fe05d40eb402781060132006ca0d008e281c00685af195e00ac4ea843d132200140138a0b14121a8c6428013020e017c4e68b9d0e122ab4033405f871e1da40c080610c85011e00685af195e00ac4ea843d132230946428c37176218f43538607173900ae50486a30026018c5028aad00562734033402b80fa37c421e800d00c6281402380271416281c15d87690d4618ac1c0805f132230941898caf176218f42548c370a7a0eec52d802b0b160e3c6f28d7d1412363c0c089310e861d346a781e110f61f240be85811b5e0f4450988dd0ce204a445686771016134c45784ff021a12c203eca0900c6281455686a3002601f40318a05140e009c50586a300be102c1c783fb001e05ac0b7407d939a019e059827c8093084c0244063804e2644505838f042615fc455804980761e0a016c677079e1a92013c027001a10f4009876514121a8c0248a05140e00b44e688fd012500b63b486a30c560e042c5840b071e0fec0078181126205ac3c38417138e00b425b8a090f3e1d9406488950ed21a8c3ab82a301c61ddc08e87b30ede098c365856d0dfe26d44d18913113221941814049808e281c1bb8013001a1a8c02489cd11fa129425189910eca009c2058a09112a1da425b82a301c600043d98213115605042f286d5092e1df437f86f10312025c0504049801a1a8c3b48027071e281c0c0829f0b06282400784eb082e06f2016c66b04f62312013c43d001a26446128c3700261d945ce814504a628244cc87690d4616bc6428caf140e18ac01389d50c0e041c2c1870911560e042958049139a12dc016850500f900b625b8765141222543ab80e30f661dcc05f86511145009e009876514121a8c01389cd11fa031c21e8013001a1a8c01389cd11fa019c6d7802d132230941898caf0eca2e7412984a9186e21741dd8a5b0056281c6f18a0913321e7c44a8d7d008e363c6428107096e018c3b28a090d4623f43ab80c280c71d5c15180e31a9e2ecc3bb811d0f6621ec30884cd048201a440080631be2242c48a87150da215b2063ca0501270f344df87c113dd009e006843d0c5628244cc80130f3e1d9444a87690d46009c5028381096e141403e82a301c615843d986e30daa1c54483856c80fb162c3b486a30c9e1374335829f0e961b6c367849d121a15b2013c07d140e004c5048895001a1da43518583096e22ac29580930c9e0a7c05f86cf0f6615b449c802681271d94504875701c60a8c3b980010efa228a024c76514121a8c1e689bf0fea012203ec4eb1411019e50489990f3e1d9444a81df0f5214d43fa85a503b2269202ec1170a41011e21e800d0ed21a8c00982310c560a645748575141222543f680470c9a1e0428287930a2220bc3b7404794121fb444a870700121da4351829f0e9a1b2c3668265089a1ebc0ae400d941a1a8c503800d140a162c3b680130f42282444a8047071e102c02e89cd0da626fc3c3873b018e16fc282850b0a5a1b8415f405d801a2814503804700be1cb2023ca09001a28142c58013141612dc3b2850500ba004c505843d001a28145038a0900fa024c25b87650a0a35f428b84931b1e26643cf80c91bc6225461b8bb10eda162c3d08c250d4e18f4435853d195e36bc06389c7019e0e541d283a700ce04ac023893905f210ec20b88070efa17446a782e108262e741fb83830eee1d64212874f14b60c14401842f10f613342a78069031607da02ec9cd018d011e5058a050b1612dc3b28505018e271c02e88790fea011a02eca0b0f3e26640958067140a162c25b87650a0a031c4e380c9112a1db43b78725100e103c1bc80d10c9e137414f874b00b9034650287770546158416d82630b2613fc19d886d012e0c542e340cf82460be417b877d08260fea063c1f913dd030e50589990f3e019c25b87650a0a032444a858b0eda07e41d0873b079a038c2ff84cb111a1b6445b8646816726fc2df879c8127004c5048a0b001a28142c584b7091901f6504800d140a00b44e487910e3d017e1c7876d005a0604318405d8dba1b6424e4047941612dc0648a050b161db43c082a3053e140436d86e1061e1272006c00d0c8a194402e8a07008e00342c1805f06ee02a4326864f0ca20254249801314162824071879f13321d943b787810ac21d5c131857902560cf4558851505ba14ac1ac8003119d017610988de809322542c5879d110e170c186400d8092272400689cd0e59012602486c90ed21b4c02480131412164435580e30d5a1e4c05f872480931da414f86e10ed21b4c390800d14120e3c024893905f20bdc02e80130f2602fc392405d878e0bb42f240498da601241fc400d8026) (q (ReplayFast.packedGroup 6 0x26c5038435072e165c09783d88093282450188ab0b161db40248a0d140e09ec5068a03001a050445588950b16084c50383770082160c3b6838f08ea0164503800d0282280c109876d0b1628341c784750d6e06bc0d8899d07161cd420b800111b224a42df854d0b9214a437f405993fa00f43be878700020bdc05481a711b226d4102862b0d661ac437e85c311250126506840b001a05045018213071e11d402488df00fa083420c877d02d61e1c21a841713961adc2cb8055016d00f650181410c3d00b60068a0b140600b40238a0d071e0802016ca0d140e0034505838f08ea01644e6803d140a162c145876d0ab6033c322849b0ea61d145d8827b0b6232bc6388c370692094c40e8a5b081235f4504826b140637946d78d4f03b2026c69e83510fca00b44f68279003e1f5c28d82af0576047c05c872903c209a4034888707a222d43ff81bc805b282c145803d140a2e7461b8bb1140600341c7847500b227342c5876d0ab6033c204827b1412026c1a887e511ea34f43228253195e31c41a481d91a9e18ac24d87530e8a16c440e8a5b0b7635f46f28daf190a1eec049887b017201a44168a8f04d20f4401682bb02061fb445a89b301c204ac37a409b8eda162413b403d94160e5c02c84a5081200345018219071e28241358475115600f41bb80f7133a0c9c09c88d50216033c1ec818d0a1a02043cd8243021210b41528045020203b404d896314320abc46b8357112a18043fd81a7065a0b0202cca0b032206cc503839700b10a2e5048203140d09f642c800b0ef909e65048203001a32bc0948b9c84ef273441e88b084d7084c50142698f722822132c9010b2d029e28080d28147028c05382c084c7321461b87fd11f22acc48e41c988120d42041c141010500b66f28a0b0dca2374016802a8207363c081882d03921bec3f78712820731c4325810284b327341034249940e098437b82c8848f162c4dc42418fda115c443423d80f22b920e6c1cd14c6075a00fc1af003d08ee35d85de829b19bc2ca40f98282084c47087da81bf0a8c4b080f880f7084c47788f11186204203bc07700f6060a05bc02709ed01963b4862b029a152c1e986fd0e3a143201bc0370c56073c05b80bd01be1a240808a7500c9037e279867b0cf21dc406f423190aa257c1ec4227846a0a9205cc4cd135a177a05bc0b9016d07e6040859c82331ca42ce40d792d2046406b41c59bc60f442c081bf9be2282c6f18517037d03be0be80ef07a22a3c31b82e50e16071410f8de282bb1da43e8815d03f20b6a112ccaf13a9088e1b28352843f06bc3f1421d86ee18ac22d84c0842f260441587010e7108565028bb3020e00fa09eca0704f604f2108c03b082601c43cc82a4841b084c09a84fa80b32834505819100b206c420d42098a56002c0ff4201809215fa0dfc6d711fe00aa058caa701610186145827705e500ae03081bf0af5004e009802a81270c1c049416d8c8a05b20fdc937141907e61e3854283ef1eac50640cf819e280a01ec03d140507962d18a0c83970e540e541178946045a019c2230065077e0a1807c83b3070421741338a62176a094cc3711ea04ca030c0610251072e1f583fc8027004c50140618992018445640ef80c203ba0e2c06109bd070e030877a837f018433841bd80c20f220dbc0610e5901660308058836b018412341a980c20aca0d3c06108c906460308502831f01842f4418b80c21d1a0c4c0610bad060603086f882ff01843e5417780c211820bac0610971048e030812282e3018418b414980c205220b7c7f7141d058e3be8570823f2a3c6a7882c8083102c01a811f0082096c3be412f864e17f2030c12f1416280c10981630ed201820b1c6510c8a237a097c4eb141102c650380b10a1e04ba02dc1af05a60b3402d4159843615ca05bc0b7039d04f61ec8498801b00345014131940a22d4225412f84f6108412b8585041a1202081c82d020504ae42782c3100a13d202dc51904260db402d412191e62394533411f8306276419f411d8f8e089208bc4110429008610981670a66064200fc019003e008402d40bf88f62022033c47b0eb607943f9404380ce010c43385dc815711c42358014811b00ec54d8c4b189206a443a82e912c616cc03c81ed011a0d54055404380ce186200ac37104d1004635b888a8017280c4e68011002a2724507852b154e271c4e18caf002e002c0d781488017004400a8a0f0a560fcc1f5800d18e2287414e84130efe281c21084250016145c6f885b1186e0d241098001190a2ba43b4862b136617640ae8d4f0cf6265c35b89610d621e9433583db141235f45d988f90fda16b431e8a5b1b5e07043dd842f13aa21ec2ef80bf07a20f0c36b8671025222b433b8a131bc608f4408804312fe020449640bf8b5a2a945478843105a103c69e400b9be2283c10c8011002a14ac00b84170b0e048c1b581bf062e32144da87690c560c2c0ae80530016053c05f866b0c72148205fcd4f141e005c008801501ee096c2d88c37069228145d9837708fa18f46d782c700da07043dd8295017e296c336811c80171da4185805302ba321450780170022005407b825b186e0d240058001022e0ebc4b088f90cd6296c5028bb3060a10bc1bb863d1b5e0b1c3dd8295023b275469e813c822f18ac2b683370a121da40e382db1032) (ReplayFast.packedGroup 6 0x36bc0368069008a19143b48caf04a6028c5ce881d14b606fc1e880a51b5e005c6f1806d00d200b402286490c8a028c0df83d1195e0034638809b186e0d24129881d14b62e742dd862b0ed2280c6c78107004a162c5d987eb025228246be8d4f10f601440be8d3d009224fc282889509d2057c19c4025808a2e7404d8a03020e00346578025176604a461b86450e6e1d4c3a28daf002e378c0368069037e0f44638834904a6207452d862b0ed228346c78a091afa353c43d817d007a0582052ca0517620aec24d87450ea6353c6c7802d001a28246be81e102fa21ec0948bc9050a19743328663051a029c2184025808a191439b876906ee280c455809b0c56283450485830cba14ac279843107d6014c2e2825f01b61df414380248147044c093858f013d026e5068203141101b6504806d008a2834101809b005a19242c58d4f0186162407182df0f39026e5d98031014901b60228a0d0406191431587691b1e01b45d98bb10fd200f435087c91af901b60228a0d040619143b4802d0136028c04d806d1a7a2834018827b0b6200346388045040630dc1a4881d0c8a1da46c780af1b1e0fac6a7869d0d42188c4f68caf14b502be3e885130f9235f2051ca050576028c6cf8da108a6157c289886f10d209cc08e882b03c102a60068c71186e0d2465781d8814b00346388c37069232bc0ec403d803600f2051cd8f0f9235f204dc06d1a7a283401885b1001a31c40228203186e0d2440e86450c561da40868d4f179232bc52d8b9d13da04a4416814c80db28340228203005a1924322862b0ed2225449f806d09d2057c19c87c10a0e0f1c3c2406d808a00b43228769002e363c02487c91af9012649f879f0c56114c289892b0c1e1f4434085f7073e25344a780e8808b005c6f18daf009201a45038c250626280c0068a0d1b1e31c410685b104f6028c455858300520b742958417190a161c6be80e5186e026c0528c250626003463883110c162834501820d0052321445585830a5609ec20b82dd0b0e039461b806d01360c141b585d51a7a0a5402240a5899a1f2428d8827115224743dd8669195e27546a784d0814735f450480a3141a2ec401885b1082600345018c251b1e31c426687c90a36209c52b86691152008461b809b0d4e353c26887270449028e0068c71184a0c4c1888a0d176200c440e85b10c16353c04d83050cd900860ca8020809336bc02483d1002e06fa03ac0d50a41012604d8a071406283403a8d3d041a03940518a0300ea00ec5068413005a34f4504879f0092003461280171b1e31c42c582bb1a9e0294328864f0c9a0c044f780e30faa14142de839f08a222bc4c9898d102a17746be8447028a36840be887b195e192a052c58b00ea34f450380a50f8634f43e0809e814b00b45018a0d0b16021450488951a9e0aec072841304f61e7c00682130c56005c6c786f70c2e22144f787f50ff203ec0a984dd0cd61f7446583eb129a17b465783cd09361adc11f86ef073e08dc0a1851300fa15740be8d7d033e21ec15288bb0d35028e50288ab0b060dac14a8044813700346388c2506260c446578a5b103a111a045c00d18e230941898311141a2ecc018881d195e296a03fc19f00f901165068a031156083416e825b06ee09ec31587690116283450188ab041a0b7412d80010b060dac295841706ee00ec209827b0432084c3b486510c9e22f4499818700fe258416084a507d6107c1338053008a234c0d1867481170b043e682c4810b1ac418d40759a9e35f46578c250626003463883110c16273c2ea8049005a145c6f880171bc636bc22381450fde070a028cc710c9618fa024ca0701ca30da020c0a5150e103200ac25503d607b41ec81e903de280c10c841f084a00544b683430196088a01bc45d0ace0e544624031840618f2014ca0301520af200bca071406003400b8a050eda162c018855b047a191410d89fd141a102c0a080470322128c2528a0908ea080c0148a0d002e28240188a050b161db42ad809b032100a61cb827b02c600ec0fe81c9010a16cc1528029006e0fac09e4031941a281c1cb800d1406011c10685e4802f28245038397002e28340068a03027e22ac23a8031141a281c50188ab03620b72018c50d010a058a00bca0706ee280c4558a0d002e00c400b8a07141a18ac3b48645040600f2018c213006100f650380450032280c09e810107d62272018ca071406050402040178092281c1bb8031001a280c4558475141a00b400b86b70362084c01e80ff011601640dc836b136a0ed41c2856c807b283450380170e4606c41bb8a0311560a94057804b1511005e5038a0d0c560ddc50188ab071e11d400b800d047a280a00bc2a504aa033c00b81390146014c02880750efa00f203ac769140e283424f83eb00e9028e05182c1018a102c1e040cf940e0ddc50188ab0ba202bc0258a88815f0dac11c82a080b302bc0b24049941a280c50380a9115600340d782130b0604dc4fe40318b161db4024855b141200c400b8a0d0322280c4558a07141a080c3b6858b071e18ac3be81e507d612aa018c00d08ea162c3b680490ab6280c02c850d141a064425184a51156281c21a803101ed02de3b38a068063280c503804b03fa21440184059805a0ed41d8800d027204fc5048a0d0b161db4024855b0322280c322821b1156)))) (q (q (ReplayFast.packedGroup 6 0x32bc0ec8027001a31c4189831104fe207452d8d7d10f603941258015186e22a43f34027817201a40df83d102fa367c6d0836301ba03f42fb4017941a003c00989cd140e00440058a03072a048c17c8016801f32bc642800d18e2004461283130622281c5068a03004e004c4e68a0706d2003a013cd3d041a039402e8c3711562ec413f86a71a9e076440e87bb02a2019a007cd7d1406004c4e68025141a281c008800b001e32bc642800d18e2309418983111b1e36bc61b8027074e01744558bb104fe1a9c6a7881d0f7607640a885b100da134443d83bf007a0712013ca091406004c4e68a0d002200b403a802701e901d6504802d0f3e1da40098a07004a2834315801100162734501827b117a104c00b88c507260bac17c88ab0ce605c45028501136a01d2036cc710f7608943258c991936220441085e280bb30dc6be8a03002627340128a0d140e0044005800f1bc632bc3b4862b190a00346388c2506260c441098d8f1b5e0b743be82a10ba228145d8802f05261a9c6a7881d0f7607640a882190826092c0c383eb084a236c0ce87c900d206fc1e8817d00ba21ea033cd7d1406004c4e68025141a281c008800b001e378c6428d8f001a31c46d789ed007a209403481bf07a21fbc088405d844a2444325400f801a003c02385e480170a0c00540118ed20042028cd3d0aad01260198c8480232834503827b1412004c0128a0d001632bc32289c71386280c00682131b5e273400881911bc6014403481bf07a231c40248c370692281c6c7802d1afa192403f87e900da05f46a785b100ba146c3be817b05d622ac27e8bb100ce18f469e80c680ff004c5068a0714062814455805880db1914506882706c6144c21882f10642014c09e406788f600b449f85890eae038c03384ba80bb004c4e68091004a28342098a070b62002c6578645138e270c5538daf001a00440c88de300a201a40df83d118e2012461b83491406363c01683f707ea18ec1f58395140a2ec418f87e90c7a144c40e817d14b6146c315864912e212cc33d80e31a9e197432c866113da139c2b28d3d0d66131c457840e80a332bc024805d141a281c13d8013139a280c5d888ab00a1017631e8d8f001a31c40248c370692207452d81c1085e353c3228013138e270c553802d141235f43e484cd1b3e3684334836303c221ec437886913aa10c4139874505b61eec0ad84e7190a1bac096405984f62734028c583041100f641284cc8023363c5018013004a28342dd8049186e00340d781b3140e1c8c6578aa70d6e1da45ce8c8518e2094c3dd8349103a24646be89c70c8a00443a289c3141207846a781d90f92014431581b11b5e16c401e806d136a121c245844300fe281c0128a0d0c5609d404b8769038e280c10c83770026273401681f701ee18cc204884705c20fac1c9805d00b101fe6f18069037e0f440be83cb10f61fac3f4891e80db004c5038a0d036206cc4e68a0300da0bdc16e406d8b06063a028c9cd001a36bc049887b02fa0f441e1827d037d01260728a06804f06c40d989cd086a002c00b4025802627342478a0d073605c417b82f907fe281a00bca0d041a217a009c013002e280c0138213004a283450384210c560e6c3b4827b082600ec49980490b520144502866b1036162c04283350bea1fd45044013802e280c0068027042600945068a0708420984315839b0ed2086413d8413007624cc0248a050b1602142cc86b714120144029881b0a020bfc3df8375066a038c16881fd0002221c0fd889b00e6074c00980cd022a02aa028c6730332059c0c34049804a28345038421073609ec01389331406083400b821304c218ac247876906ee160c22d841705960bf4072813b00fe19ea00bc027004a283450384210c560e6c3b48a03002e28141bb858304f624cc501821308420984247839b041a09ec2d4841713161e5409d807e802f00945018027042628345038421091e0e6c3b4858b002e01240128a0d140e10841cd865103c9012602484a509461cd435b820d04f607940b58a09082e1bdc12484850f2a231c09d819b00f9012613d84e4802f00945068a0708420e6c1438933141a00940138a07050e139425184a50b1624144a6802d009e280c006821308420984247839b0ed2005c36287350d6e1ac42838a09041a0794209816b082e069c23d8051047e01243cd81970b2e01cc0fe81d702861594138832512961a7c3ae40518b521cd435b8287001a084c016843102ae0bfc04f81fd00021e5c38a81fb02861eda024c5eb0c0609c4192822d0662251a013c025141a281c3158769002e00b432280271412080c028837906ee1bdc502804f0c920aec036894d120a026c50486450ed2012204dc15701c6221c447809b0f2e083c4c682168137191404f406d857600b432486450ed219ec25a81f50d0e038c29d898d124e083c30e879702b901463b48a07141a18ac3228027004a2824101827b04c2005c4c584c100a619cc024c02d009e241439c86570cb61592013ca03004e084c2874027940e162c50280251412163c2c88017140619141bb8a0d0ed209ec31582610406262c3448101001a22ac210848f073600b410e853f0722013c482816d00021e5c1de899d041e051c23d8027078900960128a06808b0e7c2f7839501e900960068c71013630dc1a480171bc6) (q (ReplayFast.packedGroup 6 0x124c506800d140a160c2958de30082039413d8c71176611f41888031103a32bc52d81c1001e10bc3f681af020e00b46d78039002202e403481bf07a20014612801908f6069c0c0801b05ee05a42fc808103f618b429283eb146d006e00681af12ae060200cca0d140a0104007802d004a006c00c879f087214741e34049940a010400787ed001a06bc016805b08f6009400e87f308e608c2021c00d035e11cc50685830a56010401d841304f61fb41098421029609740fd832904ca143c4818226807f07ec04e8264807332bc0068129173900ce0d788ab0a56060200cc00d141a003c502802d035e1fb400c801d0fe611cc42a895f00720a92012ca0d140a010400d800f0fda0034019841304f606bc50182190076084c00e859d06ca009416685970f3623ec28f804303ae25b420f8280804b28345028041035e00642c1827b0a320094048803f0291010e0a18812808300cc13d800d11362254126811707be280c16682d100b607f401d821308d60f5408c88c700f2088411582a48037006c501403984f60ddc249809510622a2412a83470376012c04884168037003c3f68a0d140a00cc209827b043200ec01c8019003600940fe81e90a32010400787ed005a1fcc3ea88310a2101061548963083e0a0201cca0d140a160c01c88ab0a5500e6506827b0a6e28345028583035e0522012c00d035e1fb4502801d08e609ec209801b00322a1c109803b043200cc01681d1039a10dc09a81ad05ba00943cd823511f60a9442a859e804b0944012803905490096502827b0b2e0aac11982210111007613d84130036084c01d8219006600b4040807911861d6c3cd84030b2e0aac42383d903e60b8a00dc00d035e00b423581ef00b6074404088c30eb628d200cc033082609ec3f6800d035e00b400c846b03de074404088c30eb6009200cc101034a0684169801d0036006410c87ed005a0554108896306e61fcc42a8388807f160c0068213007600cc209827b035e14ac03981ad0876016c42084fd03a60aa42cb81ef03d2258c05d841f08660e0a01ac00f15d200d200bca0d001a0e3c0238016807b003c016843901e100e62cf88550fe500d601686490b4100be56486e7104600aa014ca0d04f606ec2724027941a14ac007802d08722ba43c089b3140e1fb43b48017002a16441e3896101be048441d87f2802f2834005890e800b001400b8caf141a003c69e8a07002200346388a030026081c5d980b3173a017a00bcd4f13da005c28d4005940e09a40068a03115600142d88a8f195e283413d8c37001e00b431589b31a9e20b41488d3d0872009c2c585910b1e0f1c1bf875705da0b741a683a505ee161c53e4027805a1e7c44a800f13661da43158a030fda0034013855115d21acc2e48705035e084c0f881cd03a6050c23d839f0fe61f544188510804f003c016843914061fb450687810026005200fcd4f152d00165068a0704a630dc5018caf000a030455b4005801a22ac2c1852b043231c413d8005041a0b7420b85870312007c0068c71001e049453e8828803f2ecc353864b00da012404740178b62281a00ac8c1013d004e45580588023353c43d400f801e283450380110026280c10680288027281400b8a07141a18ac0078a09002627340db8493005a005423b89c3138e007c6cf8da1104e157c52b802f028604ec152802701fa180c13d8413004900be0098a03139a2834008800f002a048c4e189c71412007c1b1862b0426187c328816714b20fa41f785a711961a840298035093201540c140258f3600e200fc013139a00945068011140e003c0d7801502ea11c40bf8a09092600b423b8bb10eea005c6be81b7184a363c00f802f195e00f2017ca0d001a003c504802d0f3e225400989cd036e06bc5018aa71386271c02185630fe621e426d8611148a10ac0a189f8803f003c0098025141a281c008800b140600341098c25139a007c13d841318920234212849504960fdc0ed807302e6073200fcbb1139a06dc6be8d8f195e00f200ac00d18e20044612831306222ec413f881d004a283400989cd001e06dc6f18d7d141206bc503800b1406084c6c7802d1b5e24e417c877d002a283400882f9140610ec1068013141a281c00589cd0ba207fa00ac01f02ee0e9c29585d1005e270c4e3803f002627345038011001a003c0d78025141a002c501877d02ee0e9c2e88383138e270c295802f042635f450481b7184a363c016889500ba0094506800d001e28240168a03140e00440d78013139a06dc31580170eea002c3be8177074e1744295802f008226341098895138e270c00f8d7d184a363c0a1813b002a074404085250086009c657803c80832824016879f112a003410980f3100e073c0a189db093a1054020874b030e0fac21388da80bb14340e781d5030a076c0408411092a32bc2928abf008600f201fcd3d00c6086420980e50496187c3948187186e02a42128015033a1a9c3e481d100d2020405e81bf0a4a2e745e383d1008600fc2bb817d0c5e1aea01ecd4f001a31c4189831104fe20746f18daf14b607643e48069037e0f440be887b0c961a9c0728c36804f1e7c6cf845306c6037407e89d3056d005600680110276050c6a78013004a2834503800b184a09fc31589cd001e06dc6f18d7d141231c418983111b1e00b46d781f103c6) (ReplayFast.packedGroup 6 0x3427689d5141a002c6388a071a9e09ec0728051186e017c2ef814517621c9c02088a9005207240024017801e1fb465788b5141a221c39480411762005a00fcb9d1406084c007801901ae2824503800f116a1fb46428caf141a0034638827b003603943dd8c370d3627542dd87e101260f641268013110d00660128a070032007c5014025801e1fb4504401f80ae06cc0568a0d001600340728b9d176218f461b84130076084c6578c710252017c5e389590b7602d40388133012500665038caf003203ac0738a03141a281c13d8a890036003c45a8a0d001a31c45048059024a221c1d780410099006e07282528033280c5d88caf001e22d400c81bb0e52005c50440199762003c0068a09024a00641668aab195e2e741b481288033002c506800d195e104c01d827b05522e7405a8369178e04a200bca0d001609ec007800d0b562e740928aab01ca04a2005ca090016280a00ac47b034d002e0078019141a104c503827b00160e6c21085f312660052005c017001e00b41be88950fda002400586810d0e1a1434184450fe614944c986ef12f602643e785fb03ba0dea005c0250076084c5068413005a1e7c612801b028605040c386510016003c00c8017005a1e7c3b186910d1608fc37986c5004e005c1228caf001a31c40078a070032039461b834906260094624891d103a296c0ec8d7d003d009e3a5837b0fb20112005c00b138624ec2f0826f073d002e0128caf001a31c40078a070fda00640728c37069230941898c49123a207452d81d90036050400480171afa225401683ad0a4a002c136868d0d2a0dec0ee801e8017003c0048017075a2834209803b042600940c3801b0282050c01687ed00320df450388951436090422b809900161f543e787c3006e1df42fd806105d61cac069401f803e00346388caf0c96051200fc01f026100960078009002e00b41be88950fda1a3c34b86930d3211143f985251326115c04c87cf06f60774211401b801a084c00c8017001e00b41be8a07112a1fb4506807d0c3e1a3c34b86930d3211143f9847b132613f4120800b0ef9006600b8a0d001e00b42c8858f1406084c00c8769004e1da40078a070b16281450182130a1e2a9c00b8a0d04f622543f6839b084224cc0f280251406084c287858b140a2a9c00b800f005a0df45068a0704f60de441b813b033e01f449f801a804b1444283873d0cba009409d817302021612013c439006a18ac4d985a10eae25843c081c7049e17c451081de804b281c210841304f6157403e819f0b09006e00d897a8033280c2c58003140d005e0078a07004a22d45018003001e00346388019184a0c4c188860b140e283401288b5176600c440e8a0301160c142178a050b060f946258d7d195e192c00880b901ca009c0078019140e283401288b5002e280c502803b042621f420987ed07361084058813b00ee01f404386b8804f00140238026802f00346388019184a0c4c188800f140e283401288b5176600c440e8c4b1afa039461b86a70e4e18bc00b8011195e0a2200bc00f001a31c400c8c2506260c443058a07141a009445a8bb3006220740728c370d4e312c393862f060a10bc50284131afa09ec501803b0066194400a89cd002e1f4c00e4015912a1fb447387c1002900ce6128a0d04f60f9c4a0801c804b280c00787ed112a14443e087d5003228342098a0704f600b401d80250ca2020c326878106020f1c1758887037601644e189c70e6600dc50b845f0a821cac2b24025807600341098c710032309418983111896003c50387ed01ca30dc48e881d112a14443e087c30c1628346be827b004a162c1e38b9d140a022c10a8305085e00443b489610c4a02e433e867b00a60fac01981f905361262019c00f140e03946be8a0d04f600b43cf87ed0e4a04843048004804b0034109800f0fda225428887d5140e0394506841304f600b43cf88870376002c00b80370eda00e40078a070fda22544438017141a002c0dd85110f9e1f54072841304f600b43b6843109fe00cc1bd874b0c420c8433d8025049500e621887250a4a13fc23d8853088a1d2c31083210cf6092c0e58a6109f900de5038a0d00262812012c1cb05d61594302840e803328340078a0704f622543f6802d0406191400c800f140e0de445a80250006280a00cc5110f9e1f0c01a8a0300061db42c5820704b21fa400c803706f6111429280338026136a012c02d127e19145038a0d040609ec3cf8895006a1da431587c30986138c33d805309e21f7a00fc011003b02e4002401b805a1d4c2f04019801e09640078a0d112a1fb422081b7007900166d78de300d206fc00283d080072834502800d005a160c00787ed0082006423a80f9008e35f4040801d0006149447588e509b203dc41a814b07c5000e5068a05082609ec00787ed001a11d41c78017008e016c00184210352052c12e803e8007003c5068a05001a31c45d9847d062200c440e8caf14b6041c0728017005a06bc3f6804108ea03e40408525109e214c30880390022213400e88f311d62634041807b042627f42d681c1085e1f2461b827b1b5e37c400480ef003e006c42480d10006087c0e482f509d2199a00dccaf001a30941bf4019941a28140098a0d009228144558d7d141a2814020800f0fda160c00c814b032e010c05f80328033))) (q (ReplayFast.packedGroup 5 0x280c50480130002273421f8a068003000c0078553001e1fb4001858b116a221c44b87290016283445c801b0012004c3b68001141a000c45c80130eda19143f48015001e1fb42c588b5110e225c4478009005a1a043438683075a12bc37784c7003a0bea00ac43100a61822000c213007625fc08c80170f3601cc03186510f0e1df424d8001013a007c11f83ad13be123c00a401f801e091c3b6815712c1007600780090fda162c45a8887095e1c6c3f68849095e1e94476401989062ba44d989610eae1e9c1f1884b0e95004e50380030036003c45a8019001e1fb4001858b116a28343948013110d006600c803b0426003c3f68a0d002e036405680588033000c00c8a0d001609ec01d821308261db432287e9001e1fb401682a900e20bc409d8105088a053c2a4801d0cba07e42188525054e16e4020847b0ade120c3748064803b283400989088037003c35b81af090500666be800b140e16c46a780c3000a34f44168caf001a31c461b83490006162c00c8c250626003c092826314b619fc337803b141a104c00e8033003e011c2b4877c8033003c3f688b5141a01040098886800732bc001401780f2143c08c88868007008461285bb001630dc69e8005001a31c41a48bb30c7a207452d867f140e16c46a7882d0cde10042ea80191b5e35f4547826907a20f0c00d8ac7141200ec506841304f6005c5ce82190006321454e87f10e1e1f84105802311c604040bc8211094a246a011ca0704f61ef412b81be8043002c61b8d3d000a00346388349176618f440e8a5b0cfe281c2d88d4f105a19bc20085d5003236bc6be8a8f04d20f441e1801b158e28245ce810706fe043c4108003190a2a0c474401b9afa006a00fc03b001a084c50680470f05006e002800b1a7a353c4168a070b6216d4506827b001a08640168daf00d600bc6f884210a2e0e1c01586770dca378c23a832308f212944558609072e02dc02584c5133a07f4037850c803316545044005801a31c40028019184a006c2768caf13aa280c41f8b9c803700145d98019184a09fc0068a0d140a002c2098c71190a1eec657806d13aa280c353835b007630dc01081670c2a064c503827b0501006650380e5000a2ecc31e8c370182005e45f8a02800b002c69e8017003235f400d85d50009006e0058d3d0801006600785ad1411005e6578a5b140e003463880e5186e0d2440e801a800b162c00f8caf1406006400788b5173a001400f8a030032281c3228b9d0eda32bc00788b5141a00341098a090406154c06b8125002e004c5d885550252014c4448aab035621240118321027900161098a0901ae003c3f68c25088e) (q (ReplayFast.packedGroup 3 0x28142c5827b0fda22d4315871713660c64029881b05fe0ccc168818b024602ac4e681bb000e02844478897098e25843d384ef0f5e248a002c4830c561c5c2e5876b0aa626cc092831912c2014c37e87970666079c11781b5034e08a423d87148007281c0018d7d0026002c2d880051a7a353c4168a8f1bc60034007800118e22ec423e83110c1618f440e86550b5a36bc6578a5b0d7e08ec008806904d20f440df4013805a003c0008a05116a1fb42c580131406006c5038a0d010606dc00684750c82003c0008a05116a283400589cd03761ca40ac82ae802728143b583190031000e0728a06800300040728a068003) (ReplayFast.packedGroup 2 0x6282c0008a08800728245018003000a283404180070012028c47e800a80030004064400b80020d82004c0010235001e000847e800b00040b7400390b600065048003091e281c5068421000228142c5876d04f6003c45a802d003600140168003009e003c0048a0704c22834210839b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008004000088080001000000000000000049020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008004000088080001000000000000000049020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008004000088080001000000000000000049020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 84, 87, 90, 156, 175, 183, 187, 206, 219, 231, 234] 0x48008004000088080001000000000000000049020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
